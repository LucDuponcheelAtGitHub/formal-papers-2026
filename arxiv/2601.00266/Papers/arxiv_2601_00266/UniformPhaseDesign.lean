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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_00266.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2601_00266.MomentApprox
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Uniform-Phase `k`-Designs, Random-Phase Moments, and Late-Time No-Resonance Convergence

Random-phase and uniform-phase ensembles on `(S^1)^d`, exact `k`-th moment operators and distortion
factorizations, an unconditional Nakata–Turner–Murao `O(k^2 / D)` uniform-phase `k`-design bound,
the sharpened `arXiv:2601.00266v3` `O(k^2 ‖σ_diag‖_2^2)` Hilbert–Schmidt random-phase bound,
late-time convergence of the temporal ensemble under the `k`-th no-resonance condition, and the
Loewner-order dominance of random-phase `k`-th moments by the symmetric-group permutation sum.

## Main declarations
- **Phase-torus ensembles**: `phaseTorusMeasure`, `unifPhaseVec`, `randomPhaseVec`,
  `unifPhaseMoment`, `randomPhaseMoment`, `integral_circle_pow_mul_star`, `unifPhaseMoment_apply`,
  `randomPhaseMoment_apply`, `sqrtDensity_diagonalEnsemble`,
  `randomPhaseMoment_eq_conj_unifPhaseMoment`,
  `randomPhaseMoment_eq_card_pow_smul_conj_unifPhaseMoment`, `tensorPower_mem_unitaryGroup`,
  `traceNorm_conj_unitary`, `sqrtDensity_conj_unitary`, `unnormalizedScroogeMoment_conj_unitary`,
  `ensembleMoment_unitary_randomPhaseVec`.
- **Uniform-phase `k`-design bound**: `traceNorm_unifPhaseMoment_sub_haarStateMoment_le`,
  `traceDist_unifPhaseMoment_haarStateMoment_le`,
  `traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le`,
  `traceNorm_unitary_randomPhase_sub_unnormalizedScroogeMoment_le`,
  `traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le_hsNorm`,
  `traceNorm_unitary_randomPhase_sub_unnormalizedScroogeMoment_le_hsNorm`.
- **Late-time temporal ensemble**: `HasNoResonanceCondition`,
  `hasNoResonanceCondition_one_iff_injective`, `timeEvolvedVec`, `temporalMoment`,
  `tendsto_temporalMoment_eq_randomPhaseMoment`,
  `tendsto_traceNorm_temporalMoment_sub_randomPhaseMoment`,
  `tendsto_traceDist_temporalMoment_randomPhaseMoment`,
  `tendsto_traceNorm_unitary_temporalMoment_sub_randomPhaseMoment`.
- **Loewner dominance & bipartite bound**: `randomPhaseMoment_le_sum_replicaPerm`,
  `integral_randomPhase_quadForm_pow_le`, `integral_randomPhase_projOutcomeProb_pow_le`,
  `uniformPhaseDesign_fin_two_witness`.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. II.B.2 (lines 330–350),
Sec. III.A (Theorem 1, lines 441–454), App. C.1 (lines 1417–1505), and App. D.2
(lines 2045–2100). Source discrepancies: None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

private lemma traceNorm_sum_le' {n ι : Type*} [Fintype n] [DecidableEq n] (s : Finset ι)
    (g : ι → Matrix n n ℂ) : traceNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, traceNorm (g i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma prod_fiberwise_pow {d : Type*} [Fintype d] [DecidableEq d] {k : ℕ}
    (K : Fin k → d) (g : d → ℂ) :
    ∏ r : Fin k, g (K r) = ∏ a : d, (g a) ^ (Finset.univ.filter fun r : Fin k ↦ K r = a).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := K) (f := fun r ↦ g (K r)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun a _ ↦
    (Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]).trans
      (Finset.prod_const _)

private lemma prod_eq_of_card_filter_eq {d : Type*} [Finite d] [DecidableEq d] {k : ℕ}
    {I J : Fin k → d} (hbal : ∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin k ↦ J r = a).card) (g : d → ℂ) :
    ∏ r : Fin k, g (I r) = ∏ r : Fin k, g (J r) := by
  let _ := Fintype.ofFinite d; rw [prod_fiberwise_pow I g, prod_fiberwise_pow J g]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [hbal a]

private lemma pureStateProjector_mulVec {d : Type*} [Fintype d] (A : Matrix d d ℂ) (φ : d → ℂ) :
    pureStateProjector (A.mulVec φ) = A * pureStateProjector φ * Aᴴ := by
  ext i j; simp only [pureStateProjector_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tensorPower_pureStateProjector_mulVec {d : Type*} [Fintype d] (A : Matrix d d ℂ)
    (φ : d → ℂ) (k : ℕ) (I J : Fin k → d) :
    (tensorPower k (pureStateProjector (A.mulVec φ))) I J = ∑ K : Fin k → d, ∑ L : Fin k → d,
      (tensorPower k A) I K *
        ((tensorPower k (pureStateProjector φ)) K L * (tensorPower k A)ᴴ L J) := by
  rw [pureStateProjector_mulVec, ← tensorPower_mul, ← tensorPower_mul, ← tensorPower_conjTranspose]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 1. Random-phase and uniform-phase ensembles on the `D`-torus `(S^1)^d` -/

section PhaseTorus
variable {d : Type*}

/-- Product Haar probability measure on the phase torus `d → S^1`. -/
def phaseTorusMeasure (d : Type*) [Fintype d] : Measure (d → sphere (0 : ℂ) 1) :=
  Measure.pi fun _ : d ↦ uniformSphereMeasure ℂ
theorem phaseTorusMeasure_def (d : Type*) [Fintype d] :
    phaseTorusMeasure d = Measure.pi fun _ : d ↦ uniformSphereMeasure ℂ := by rfl
/-- The phase-torus product Haar measure is a probability measure. -/
instance instIsProbabilityMeasurePhaseTorusMeasure (d : Type*) [Fintype d] :
    IsProbabilityMeasure (phaseTorusMeasure d) := by rw [phaseTorusMeasure_def]; infer_instance

/-- Uniform-phase state vector `D^{-1/2} ∑_j z_j |j⟩` on `d`. -/
def unifPhaseVec [Fintype d] (z : d → sphere (0 : ℂ) 1) : d → ℂ :=
  fun j ↦ ((Real.sqrt (Fintype.card d))⁻¹ : ℂ) * (z j : ℂ)
theorem unifPhaseVec_def [Fintype d] (z : d → sphere (0 : ℂ) 1) :
    unifPhaseVec z = fun j ↦ ((Real.sqrt (Fintype.card d))⁻¹ : ℂ) * (z j : ℂ) := by rfl
@[simp, grind =] theorem unifPhaseVec_apply [Fintype d] (z : d → sphere (0 : ℂ) 1) (j : d) :
    unifPhaseVec z j = ((Real.sqrt (Fintype.card d))⁻¹ : ℂ) * (z j : ℂ) := by rfl
/-- Every uniform-phase vector has unit `ℓ²` norm on a nonempty finite index type `d`. -/
theorem norm_sq_unifPhaseVec [Fintype d] [Nonempty d] (z : d → sphere (0 : ℂ) 1) :
    ∑ j : d, ‖unifPhaseVec z j‖ ^ 2 = 1 := by
  simp_rw [unifPhaseVec_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mem_sphere_zero_iff_norm.mp (z _).2, mul_one, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- Random-phase state vector `∑_j |ψ₀(j)| z_j |j⟩` in the energy eigenbasis. -/
def randomPhaseVec (ψ₀ : d → ℂ) (z : d → sphere (0 : ℂ) 1) : d → ℂ :=
  fun j ↦ (‖ψ₀ j‖ : ℂ) * (z j : ℂ)
theorem randomPhaseVec_def (ψ₀ : d → ℂ) (z : d → sphere (0 : ℂ) 1) :
    randomPhaseVec ψ₀ z = fun j ↦ (‖ψ₀ j‖ : ℂ) * (z j : ℂ) := by rfl
@[simp, grind =] theorem randomPhaseVec_apply (ψ₀ : d → ℂ) (z : d → sphere (0 : ℂ) 1) (j : d) :
    randomPhaseVec ψ₀ z j = (‖ψ₀ j‖ : ℂ) * (z j : ℂ) := by rfl
/-- Random-phase vectors preserve the squared `ℓ²` norm of `ψ₀`. -/
theorem norm_sq_randomPhaseVec [Fintype d] (ψ₀ : d → ℂ) (z : d → sphere (0 : ℂ) 1) :
    ∑ j : d, ‖randomPhaseVec ψ₀ z j‖ ^ 2 = ∑ j : d, ‖ψ₀ j‖ ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [randomPhaseVec_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mem_sphere_zero_iff_norm.mp (z j).2, mul_one]

/-- `k`-th moment operator of the uniform-phase ensemble on `d`. -/
def unifPhaseMoment (d : Type*) [Fintype d] (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ensembleMoment (phaseTorusMeasure d) unifPhaseVec k
theorem unifPhaseMoment_def (d : Type*) [Fintype d] (k : ℕ) :
    unifPhaseMoment d k = ensembleMoment (phaseTorusMeasure d) unifPhaseVec k := by rfl
/-- The uniform-phase `k`-th moment operator is Hermitian. -/
theorem isHermitian_unifPhaseMoment [Fintype d] (k : ℕ) : (unifPhaseMoment d k).IsHermitian :=
  isHermitian_ensembleMoment (phaseTorusMeasure d) unifPhaseVec k

/-- `k`-th moment operator of the random-phase ensemble generated by amplitudes `ψ₀`. -/
def randomPhaseMoment [Fintype d] (ψ₀ : d → ℂ) (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ensembleMoment (phaseTorusMeasure d) (randomPhaseVec ψ₀) k
theorem randomPhaseMoment_def [Fintype d] (ψ₀ : d → ℂ) (k : ℕ) :
    randomPhaseMoment ψ₀ k = ensembleMoment (phaseTorusMeasure d) (randomPhaseVec ψ₀) k := by rfl
/-- The random-phase `k`-th moment operator is Hermitian. -/
theorem isHermitian_randomPhaseMoment [Fintype d] (ψ₀ : d → ℂ) (k : ℕ) :
    (randomPhaseMoment ψ₀ k).IsHermitian :=
  isHermitian_ensembleMoment (phaseTorusMeasure d) (randomPhaseVec ψ₀) k

private lemma continuous_tensorPower_randomPhaseVec (ψ₀ : d → ℂ) (k : ℕ)
    (I J : Fin k → d) : Continuous (fun z : d → sphere (0 : ℂ) 1 ↦
      (tensorPower k (pureStateProjector (randomPhaseVec ψ₀ z))) I J) := by
  simp_rw [tensorPower_apply, pureStateProjector_apply, randomPhaseVec_apply]
  exact continuous_finsetProd _ fun r _ ↦
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply (I r)))).mul
      (continuous_star.comp (continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply (J r)))))

/-- Orthogonality of characters on the unit circle under `uniformSphereMeasure ℂ`. -/
theorem integral_circle_pow_mul_star (m n : ℕ) :
    ∫ ζ : sphere (0 : ℂ) 1, (ζ : ℂ) ^ m * (star (ζ : ℂ)) ^ n ∂uniformSphereMeasure ℂ =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp_rw [show ∀ u : sphere (0 : ℂ) 1, (u : ℂ) ^ m * (star (u : ℂ)) ^ m = 1 from fun u ↦ by
      rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp u.2]; simp]; simp
  · simp only [hmn, ↓reduceIte]
    let θ : ℝ := Real.pi / ((m : ℝ) - (n : ℝ))
    let ζ : sphere (0 : ℂ) 1 := ⟨Complex.exp ((θ : ℂ) * Complex.I), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]⟩
    have hrot : (ζ : ℂ) ^ m * (star (ζ : ℂ)) ^ n = -1 := by
      have hdC : ((m : ℂ) - (n : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
      rw [show star (ζ : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) by
            simp [ζ, ← Complex.exp_conj, Complex.conj_ofReal],
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        show (m : ℂ) * ((θ : ℂ) * Complex.I) + (n : ℂ) * (-(θ : ℂ) * Complex.I) =
            (Real.pi : ℂ) * Complex.I by
          simp only [θ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast]
          field_simp [hdC]; ring, Complex.exp_pi_mul_I]
    have hinv := integral_mul_left_eq_self (μ := uniformSphereMeasure ℂ)
      (fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ) ^ m * (star (u : ℂ)) ^ n) ζ
    rw [show (fun u : sphere (0 : ℂ) 1 ↦ ((ζ * u : sphere (0 : ℂ) 1) : ℂ) ^ m *
          (star ((ζ * u : sphere (0 : ℂ) 1) : ℂ)) ^ n) =
        fun u : sphere (0 : ℂ) 1 ↦ (-1 : ℂ) * ((u : ℂ) ^ m * (star (u : ℂ)) ^ n) from
      funext fun u ↦ by
        change ((ζ : ℂ) * (u : ℂ)) ^ m * (star ((ζ : ℂ) * (u : ℂ))) ^ n = _
        rw [mul_pow, star_mul', mul_pow, ← hrot]; ring, integral_const_mul] at hinv
    exact (mul_eq_zero.mp (by linear_combination -hinv : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

private lemma ensembleMoment_realWeightedPhase_apply [Fintype d] [DecidableEq d] (w : d → ℝ)
    (k : ℕ) (I J : Fin k → d) :
    ensembleMoment (phaseTorusMeasure d) (fun z j ↦ (w j : ℂ) * (z j : ℂ)) k I J =
      if (∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
          (Finset.univ.filter fun r : Fin k ↦ J r = a).card) then
        ∏ r : Fin k, ((w (I r) : ℂ) ^ 2) else 0 := by
  let m : d → ℕ := fun a ↦ (Finset.univ.filter fun r : Fin k ↦ I r = a).card
  let n : d → ℕ := fun a ↦ (Finset.univ.filter fun r : Fin k ↦ J r = a).card
  rw [ensembleMoment_apply, show (fun z : d → sphere (0 : ℂ) 1 ↦
      (tensorPower k (pureStateProjector (fun j ↦ (w j : ℂ) * (z j : ℂ)))) I J) =
      fun z ↦ (∏ r : Fin k, (w (I r) : ℂ) * (w (J r) : ℂ)) *
        ∏ a : d, (z a : ℂ) ^ (m a) * (star (z a : ℂ)) ^ (n a) by
    ext z; dsimp only [m, n]; rw [tensorPower_apply]
    have hre : (∏ r : Fin k, pureStateProjector (fun j ↦ (w j : ℂ) * (z j : ℂ)) (I r) (J r)) =
        (∏ r : Fin k, (w (I r) : ℂ) * (w (J r) : ℂ)) *
          ((∏ r : Fin k, (z (I r) : ℂ)) * ∏ r : Fin k, star (z (J r) : ℂ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by
        simp only [pureStateProjector_apply, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    rw [hre, prod_fiberwise_pow I (fun a ↦ (z a : ℂ)),
      prod_fiberwise_pow J (fun a ↦ star (z a : ℂ)), ← Finset.prod_mul_distrib],
    integral_const_mul, phaseTorusMeasure_def, integral_fintype_prod_eq_prod
      (f := fun a (ζ : sphere (0 : ℂ) 1) ↦ (ζ : ℂ) ^ (m a) * (star (ζ : ℂ)) ^ (n a))]
  simp_rw [integral_circle_pow_mul_star]
  by_cases hbal : ∀ a : d, m a = n a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbal h,
      show (∏ a : d, if m a = n a then (1 : ℂ) else 0) = 1 from
        Finset.prod_eq_one fun a _ ↦ by simp [hbal a],
      mul_one, Finset.prod_mul_distrib, ← prod_eq_of_card_filter_eq hbal (fun a ↦ (w a : ℂ)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbal]; push Not at hbal; obtain ⟨a, ha⟩ := hbal
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), mul_zero]

/-- Exact entrywise formula for the uniform-phase `k`-th moment operator. -/
theorem unifPhaseMoment_apply [Fintype d] [DecidableEq d] (k : ℕ) (I J : Fin k → d) :
    unifPhaseMoment d k I J =
      if (∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
          (Finset.univ.filter fun r : Fin k ↦ J r = a).card) then
        ((Fintype.card d : ℂ) ^ k)⁻¹ else 0 := by
  rw [unifPhaseMoment_def, show unifPhaseVec (d := d) =
      fun z j ↦ (((Real.sqrt (Fintype.card d))⁻¹ : ℝ) : ℂ) * (z j : ℂ) by
    funext z j; simp [unifPhaseVec_apply]]
  simpa only [Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using
    ensembleMoment_realWeightedPhase_apply (fun _ : d ↦ (Real.sqrt (Fintype.card d))⁻¹) k I J

/-- Exact entrywise formula for the random-phase `k`-th moment operator. -/
theorem randomPhaseMoment_apply [Fintype d] [DecidableEq d] (ψ₀ : d → ℂ) (k : ℕ)
    (I J : Fin k → d) :
    randomPhaseMoment ψ₀ k I J =
      if (∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
          (Finset.univ.filter fun r : Fin k ↦ J r = a).card) then
        ∏ r : Fin k, (‖ψ₀ (I r)‖ ^ 2 : ℂ) else 0 :=
  ensembleMoment_realWeightedPhase_apply (fun j ↦ ‖ψ₀ j‖) k I J

private lemma sqrtDensity_diagonal_of_nonneg [Fintype d] [DecidableEq d] {r : d → ℝ}
    (hr : ∀ j, 0 ≤ r j) :
    sqrtDensity (Matrix.diagonal fun j ↦ (r j : ℂ)) =
      Matrix.diagonal fun j ↦ (Real.sqrt (r j) : ℂ) := by
  rw [sqrtDensity_def, CFC.sqrt_eq_iff _ _
    (Matrix.PosSemidef.diagonal fun j ↦ Complex.nonneg_iff.mpr ⟨hr j, rfl⟩).nonneg
    (Matrix.PosSemidef.diagonal fun j ↦ Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩).nonneg,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext j; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr j)]

/-- Square root of the diagonal ensemble density matrix. -/
theorem sqrtDensity_diagonalEnsemble [Fintype d] [DecidableEq d] (ψ₀ : d → ℂ) :
    sqrtDensity (diagonalEnsemble ψ₀) = Matrix.diagonal fun j ↦ (‖ψ₀ j‖ : ℂ) := by
  rw [diagonalEnsemble_def, show (fun j : d ↦ (‖ψ₀ j‖ ^ 2 : ℂ)) =
      fun j ↦ ((‖ψ₀ j‖ ^ 2 : ℝ) : ℂ) by ext j; push_cast; rfl,
    sqrtDensity_diagonal_of_nonneg fun _ ↦ sq_nonneg _]
  congr 1; ext j; rw [Real.sqrt_sq (norm_nonneg _)]

private lemma tensorPower_diagonal [DecidableEq d] (k : ℕ) (f : d → ℂ) :
    tensorPower k (Matrix.diagonal f) =
      Matrix.diagonal fun I : Fin k → d ↦ ∏ r : Fin k, f (I r) := by
  ext I J; rw [tensorPower_apply, Matrix.diagonal_apply]
  by_cases hIJ : I = J
  · subst hIJ; simp
  · simp only [hIJ, ↓reduceIte]
    obtain ⟨r, hr⟩ : ∃ r : Fin k, I r ≠ J r := by by_contra h; push Not at h; exact hIJ (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (Matrix.diagonal_apply_ne f hr)

/-- Scalar-pulled distortion factorization
`D^k (√σ_diag)^{⊗ k} ρ_{unif}^{(k)} (√σ_diag)^{⊗ k}`. -/
theorem randomPhaseMoment_eq_card_pow_smul_conj_unifPhaseMoment [Fintype d] [DecidableEq d]
    [Nonempty d] (ψ₀ : d → ℂ) (k : ℕ) :
    randomPhaseMoment ψ₀ k = ((Fintype.card d : ℂ) ^ k) •
      (tensorPower k (sqrtDensity (diagonalEnsemble ψ₀)) * unifPhaseMoment d k *
        tensorPower k (sqrtDensity (diagonalEnsemble ψ₀))) := by
  rw [sqrtDensity_diagonalEnsemble, tensorPower_diagonal]; ext I J
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    randomPhaseMoment_apply, unifPhaseMoment_apply]
  split_ifs with hbal
  · have hD : ((Fintype.card d : ℂ) ^ k) ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    rw [← prod_eq_of_card_filter_eq hbal (fun a ↦ (‖ψ₀ a‖ : ℂ)),
      show (∏ r : Fin k, (‖ψ₀ (I r)‖ ^ 2 : ℂ)) = (∏ r : Fin k, (‖ψ₀ (I r)‖ : ℂ)) ^ 2 by
        rw [sq, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [sq]]
    linear_combination (-(∏ r : Fin k, (‖ψ₀ (I r)‖ : ℂ)) ^ 2) * mul_inv_cancel₀ hD
  · simp

/-- Distortion factorization relating `randomPhaseMoment` to `unifPhaseMoment` via
`√(D σ_diag)^{⊗ k}`. -/
theorem randomPhaseMoment_eq_conj_unifPhaseMoment [Fintype d] [DecidableEq d] [Nonempty d]
    (ψ₀ : d → ℂ) (k : ℕ) :
    randomPhaseMoment ψ₀ k =
      tensorPower k (sqrtDensity ((Fintype.card d : ℂ) • diagonalEnsemble ψ₀)) *
        unifPhaseMoment d k *
        tensorPower k (sqrtDensity ((Fintype.card d : ℂ) • diagonalEnsemble ψ₀)) := by
  have hsqrt : sqrtDensity ((Fintype.card d : ℂ) • diagonalEnsemble ψ₀) =
      (Real.sqrt (Fintype.card d) : ℂ) • sqrtDensity (diagonalEnsemble ψ₀) := by
    rw [sqrtDensity_diagonalEnsemble, diagonalEnsemble_def, ← Matrix.diagonal_smul,
      show ((Fintype.card d : ℂ) • fun j : d ↦ (‖ψ₀ j‖ ^ 2 : ℂ)) =
        fun j ↦ (((Fintype.card d : ℝ) * ‖ψ₀ j‖ ^ 2 : ℝ) : ℂ) by ext j; simp,
      sqrtDensity_diagonal_of_nonneg fun _ ↦ by positivity, ← Matrix.diagonal_smul]
    congr 1; ext j
    simp [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _), Complex.ofReal_mul]
  rw [hsqrt, tensorPower_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast, ← randomPhaseMoment_eq_card_pow_smul_conj_unifPhaseMoment]

/-- The `k`-fold tensor power of a unitary matrix is unitary. -/
theorem tensorPower_mem_unitaryGroup [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (k : ℕ) : tensorPower k U.1 ∈ Matrix.unitaryGroup (Fin k → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPower_conjTranspose,
    tensorPower_mul, show U.1 * U.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, tensorPower_one]

/-- Trace norm is invariant under unitary conjugation `U A Uᴴ`. -/
theorem traceNorm_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    traceNorm (U.1 * A * U.1ᴴ) = traceNorm A := by
  rw [traceNorm_def, traceNorm_def,
    show U.1ᴴ = ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) from rfl,
    Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]

/-- Unitary conjugation commutes with `sqrtDensity` on positive semidefinite matrices. -/
theorem sqrtDensity_conj_unitary [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    sqrtDensity (U.1 * ρ * U.1ᴴ) = U.1 * sqrtDensity ρ * U.1ᴴ := by
  rw [sqrtDensity_def, CFC.sqrt_eq_iff _ _ (hρ.mul_mul_conjTranspose_same U.1).nonneg
    ((posSemidef_sqrtDensity ρ).mul_mul_conjTranspose_same U.1).nonneg,
    show U.1 * sqrtDensity ρ * U.1ᴴ * (U.1 * sqrtDensity ρ * U.1ᴴ) =
      U.1 * sqrtDensity ρ * (U.1ᴴ * U.1) * sqrtDensity ρ * U.1ᴴ by simp only [Matrix.mul_assoc],
    show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one,
    Matrix.mul_assoc U.1 (sqrtDensity ρ), sqrtDensity_mul_self hρ, Matrix.mul_assoc]

/-- Unitary conjugation of `unnormalizedScroogeMoment`. -/
theorem unnormalizedScroogeMoment_conj_unitary [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    unnormalizedScroogeMoment (U.1 * ρ * U.1ᴴ) k =
      tensorPower k U.1 * unnormalizedScroogeMoment ρ k * tensorPower k U.1ᴴ := by
  have hmid : tensorPower k U.1ᴴ * Matrix.haarStateMoment d k * tensorPower k U.1 =
      Matrix.haarStateMoment d k := by
    rw [Matrix.mul_assoc, show Matrix.haarStateMoment d k * tensorPower k U.1 =
        tensorPower k U.1 * Matrix.haarStateMoment d k by
      rw [Matrix.haarStateMoment_def, Matrix.smul_mul, Matrix.mul_smul, tensorPower_def,
        Matrix.commute_symSubspaceProj_piKronecker], ← Matrix.mul_assoc, tensorPower_mul,
      show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2, tensorPower_one, Matrix.one_mul]
  rw [unnormalizedScroogeMoment_def, unnormalizedScroogeMoment_def, sqrtDensity_conj_unitary U hρ,
    Matrix.mul_smul, Matrix.smul_mul]; congr 1
  calc tensorPower k (U.1 * sqrtDensity ρ * U.1ᴴ) * Matrix.haarStateMoment d k *
        tensorPower k (U.1 * sqrtDensity ρ * U.1ᴴ)
      = tensorPower k U.1 * tensorPower k (sqrtDensity ρ) *
          (tensorPower k U.1ᴴ * Matrix.haarStateMoment d k * tensorPower k U.1) *
          tensorPower k (sqrtDensity ρ) * tensorPower k U.1ᴴ := by
        simp only [← tensorPower_mul, Matrix.mul_assoc]
    _ = _ := by rw [hmid]; simp only [Matrix.mul_assoc]

/-- Rotating the random-phase ensemble into a general energy eigenbasis `U` conjugates its `k`-th
moment operator by `U^{⊗ k}`. -/
theorem ensembleMoment_unitary_randomPhaseVec [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ψ₀ : d → ℂ) (k : ℕ) :
    ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k =
      tensorPower k U.1 * randomPhaseMoment ψ₀ k * tensorPower k U.1ᴴ := by
  set V := tensorPower k U.1
  have hint (K L : Fin k → d) : Integrable (fun z : d → sphere (0 : ℂ) 1 ↦
      (tensorPower k (pureStateProjector (randomPhaseVec ψ₀ z))) K L) (phaseTorusMeasure d) :=
    (continuous_tensorPower_randomPhaseVec ψ₀ k K L).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext I J; rw [ensembleMoment_apply]; simp_rw [tensorPower_pureStateProjector_mulVec U.1 _ k I J]
  rw [integral_finsetSum _ fun K _ ↦ integrable_finsetSum _ fun L _ ↦
      ((hint K L).mul_const (Vᴴ L J)).const_mul (V I K), ← tensorPower_conjTranspose]
  simp only [V, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [integral_finsetSum _ fun L _ ↦ ((hint K L).mul_const (Vᴴ L J)).const_mul (V I K)]
  exact Finset.sum_congr rfl fun L _ ↦ by
    rw [integral_const_mul, integral_mul_const, randomPhaseMoment_def, ensembleMoment_apply]; ring
end PhaseTorus

/-! ### 2. Multiset-class decomposition and Nakata–Turner–Murao `O(k² / D)` bound -/

section MultisetHelpers
private def tupleSym {d : Type*} {k : ℕ} (I : Fin k → d) : Sym d k :=
  ⟨Finset.univ.val.map I, by simp⟩
private lemma count_tupleSym {d : Type*} [DecidableEq d] {k : ℕ} (I : Fin k → d) (a : d) :
    (tupleSym I).1.count a = (Finset.univ.filter fun r : Fin k ↦ I r = a).card := by
  change Multiset.count a (Finset.univ.val.map I) =
    (Finset.univ.filter fun r : Fin k ↦ I r = a).card
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def, eq_comm]; rfl
private lemma tupleSym_eq_iff_card_filter {d : Type*} [DecidableEq d] {k : ℕ} (I J : Fin k → d) :
    tupleSym I = tupleSym J ↔ ∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin k ↦ J r = a).card := by
  rw [← Sym.coe_inj, Multiset.ext]
  exact forall_congr' fun a ↦ by
    rw [← Sym.val_eq_coe, ← Sym.val_eq_coe, count_tupleSym, count_tupleSym]
end MultisetHelpers

section MultisetDecomposition
variable {d : Type*} [Fintype d] [DecidableEq d]

private def fiberClass {k : ℕ} (m : Sym d k) : Finset (Fin k → d) :=
  Finset.univ.filter fun I ↦ tupleSym I = m
private def stabCard {k : ℕ} (m : Sym d k) : ℕ := ∏ a : d, (m.1.count a).factorial
private def classUnitVec {k : ℕ} (m : Sym d k) : (Fin k → d) → ℂ :=
  fun I ↦ if tupleSym I = m then ((Real.sqrt (fiberClass m).card)⁻¹ : ℂ) else 0

private lemma card_perm_comp_eq_stabCard {k : ℕ} (I J : Fin k → d) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun r ↦ I (π r)) = J).card =
      if tupleSym I = tupleSym J then stabCard (tupleSym I) else 0 := by
  simp_rw [tupleSym_eq_iff_card_filter]
  by_cases hbal : ∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin k ↦ J r = a).card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbal h]
    have hsymm (f : ∀ a : d, {r : Fin k // J r = a} ≃ {r : Fin k // I r = a}) {a b : d}
        (hab : a = b) (x : {s // I s = a}) : ((f a).symm x).1 = ((f b).symm ⟨x.1, hab ▸ x.2⟩).1 :=
      by subst hab; rfl
    have hfwd (f : ∀ a : d, {r : Fin k // J r = a} ≃ {r : Fin k // I r = a}) {a b : d}
        (hab : a = b) (x : {r // J r = a}) : (f a x).1 = (f b ⟨x.1, hab ▸ x.2⟩).1 :=
      by subst hab; rfl
    let eFib : {π : Equiv.Perm (Fin k) // (fun r ↦ I (π r)) = J} ≃
        (∀ a : d, {r : Fin k // J r = a} ≃ {r : Fin k // I r = a}) :=
      { toFun := fun ⟨π, hπ⟩ a ↦
          { toFun := fun ⟨r, hr⟩ ↦ ⟨π r, hr ▸ congrFun hπ r⟩
            invFun := fun ⟨s, hs⟩ ↦ ⟨π⁻¹ s, by simpa [hs] using (congrFun hπ (π⁻¹ s)).symm⟩
            left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (π.symm_apply_apply r)
            right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (π.apply_symm_apply s) }
        invFun := fun f ↦
          ⟨⟨fun r ↦ (f (J r) ⟨r, rfl⟩).1, fun s ↦ ((f (I s)).symm ⟨s, rfl⟩).1,
            fun r ↦ by dsimp only; rw [hsymm f (f (J r) ⟨r, rfl⟩).2]
                       exact congrArg Subtype.val ((f (J r)).symm_apply_apply ⟨r, rfl⟩),
            fun s ↦ by dsimp only; rw [hfwd f ((f (I s)).symm ⟨s, rfl⟩).2]
                       exact congrArg Subtype.val ((f (I s)).apply_symm_apply ⟨s, rfl⟩)⟩,
            funext fun r ↦ (f (J r) ⟨r, rfl⟩).2⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext r; rfl
        right_inv := fun f ↦ funext fun a ↦ Equiv.ext fun ⟨r, hr⟩ ↦ by cases hr; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_pi, stabCard]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcI : Fintype.card {r : Fin k // I r = a} = (tupleSym I).1.count a := by
      rw [Fintype.card_subtype, count_tupleSym]
    have heq : Fintype.card {r : Fin k // J r = a} = Fintype.card {r : Fin k // I r = a} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, hbal a]
    rw [← hcI, Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq heq) (Equiv.refl _)),
      Fintype.card_perm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbal]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun π _ hπ ↦ hbal fun a ↦ ?_)
    refine Finset.card_bij (fun r _ ↦ π⁻¹ r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ π⁻¹.injective h)
      (fun s hs ↦ ⟨π s, by simp [congrFun hπ s, (Finset.mem_filter.mp hs).2], π.symm_apply_apply s⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa [hr] using (congrFun hπ (π⁻¹ r)).symm

private lemma tupleSym_eq_iff_exists_perm {α : Type*} [Finite α] {k : ℕ} (I J : Fin k → α) :
    tupleSym I = tupleSym J ↔ ∃ π : Equiv.Perm (Fin k), (fun r ↦ I (π r)) = J := by
  let _ := Fintype.ofFinite α; let _ := Classical.decEq α
  have hpos : 0 < stabCard (tupleSym I) := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine ⟨fun h ↦ ?_, fun ⟨π, hπ⟩ ↦ ?_⟩
  · have hc := card_perm_comp_eq_stabCard I J
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne] at hc
    obtain ⟨π, hπ⟩ := Finset.card_pos.mp (hc.symm ▸ hpos); exact ⟨π, (Finset.mem_filter.mp hπ).2⟩
  · by_contra hne; have hc := card_perm_comp_eq_stabCard I J
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hc
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩)
      (by rw [Finset.card_eq_zero.mp hc]; exact Finset.notMem_empty _)

private lemma fiberClass_nonempty {k : ℕ} (m : Sym d k) : (fiberClass m).Nonempty := by
  have hlen : m.1.toList.length = k := by rw [Multiset.length_toList, m.2]
  let I : Fin k → d := fun r ↦ m.1.toList.get ⟨r.1, by omega⟩
  refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, Sym.ext ?_⟩⟩
  have hlist : List.ofFn I = m.1.toList := List.ext_get (by simp) fun i _ _ ↦ by simp [I]
  change (Finset.univ : Finset (Fin k)).val.map I = m.1
  rw [← Multiset.coe_toList m.1, ← hlist, List.ofFn_eq_map,
    show (Finset.univ : Finset (Fin k)).val = (List.finRange k : Multiset (Fin k)) from rfl,
    Multiset.map_coe]

private lemma card_fiberClass_mul_stabCard {k : ℕ} (m : Sym d k) :
    (fiberClass m).card * stabCard m = k.factorial := by
  obtain ⟨I, hI⟩ := fiberClass_nonempty m; have hm : tupleSym I = m := (Finset.mem_filter.mp hI).2
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin k) ↦
      fun r ↦ I (π r)) (s := Finset.univ) (t := fiberClass m) fun π _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hm ▸ (tupleSym_eq_iff_exists_perm _ I).mpr ⟨π⁻¹, funext fun r ↦ by simp⟩⟩
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  rw [hpart, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun J hJ ↦ by
    have hIJ : tupleSym I = tupleSym J := hm.trans (Finset.mem_filter.mp hJ).2.symm
    rw [card_perm_comp_eq_stabCard I J, ite_eq_left_iff.mpr fun h ↦ absurd hIJ h, hm]

private lemma sum_classProjector_apply {k : ℕ} (c : Sym d k → ℂ) (I J : Fin k → d) :
    (∑ m : Sym d k, c m • pureStateProjector (classUnitVec m)) I J =
      if tupleSym I = tupleSym J then
        c (tupleSym I) * ((fiberClass (tupleSym I)).card : ℂ)⁻¹ else 0 := by
  have hproj (m : Sym d k) : pureStateProjector (classUnitVec m) I J =
      if tupleSym I = m ∧ tupleSym J = m then ((fiberClass m).card : ℂ)⁻¹ else 0 := by
    rw [pureStateProjector_apply]; dsimp only [classUnitVec]
    by_cases h1 : tupleSym I = m
    · by_cases h2 : tupleSym J = m
      · simp only [h1, h2, ↓reduceIte, and_self, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
          Complex.ofReal_natCast]
      · simp [h1, h2]
    · simp [h1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hproj]
  rw [Finset.sum_eq_single (tupleSym I) (fun m _ hm ↦ by simp [Ne.symm hm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hIJ : tupleSym I = tupleSym J <;> simp [hIJ, Ne.symm]

private lemma traceNorm_pureStateProjector_classUnitVec {k : ℕ} (m : Sym d k) :
    traceNorm (pureStateProjector (classUnitVec m)) = 1 := by
  rw [traceNorm_pureStateProjector, show ∑ I : Fin k → d, ‖classUnitVec m I‖ ^ 2 =
      ∑ I ∈ fiberClass m, ((fiberClass m).card : ℝ)⁻¹ by
    change _ = ∑ I ∈ Finset.univ.filter (fun I ↦ tupleSym I = m), ((fiberClass m).card : ℝ)⁻¹
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [classUnitVec]; split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (fiberClass_nonempty m).card_pos.ne')

private lemma unifPhaseMoment_eq_sum_classProjector (k : ℕ) :
    unifPhaseMoment d k = ∑ m : Sym d k,
      ((((fiberClass m).card : ℝ) / (Fintype.card d : ℝ) ^ k : ℝ) : ℂ) •
        pureStateProjector (classUnitVec m) := by
  ext I J; rw [sum_classProjector_apply, unifPhaseMoment_apply]
  simp_rw [← tupleSym_eq_iff_card_filter]; split_ifs
  · push_cast; rw [div_eq_mul_inv, mul_comm _ (((Fintype.card d : ℂ) ^ k)⁻¹), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (fiberClass_nonempty _).card_pos.ne'), mul_one]
  · rfl

private lemma haarStateMoment_eq_sum_classProjector (k : ℕ) :
    Matrix.haarStateMoment d k = ∑ m : Sym d k,
      (((Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ : ℝ) : ℂ) •
        pureStateProjector (classUnitVec m) := by
  ext I J; rw [sum_classProjector_apply, Matrix.haarStateMoment_apply,
    show (∑ π : Equiv.Perm (Fin k), if (fun r ↦ I (π r)) = J then (1 : ℂ) else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun r ↦ I (π r)) = J).card : ℂ) by
      simp [Finset.sum_boole], card_perm_comp_eq_stabCard I J]
  split_ifs
  · push_cast; congr 1
    have hN : ((fiberClass (tupleSym I)).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fiberClass_nonempty _).card_pos.ne'
    have hord : ((fiberClass (tupleSym I)).card : ℂ) * (stabCard (tupleSym I) : ℂ) =
        (k.factorial : ℂ) := by exact_mod_cast card_fiberClass_mul_stabCard (tupleSym I)
    rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    exact mul_left_cancel₀ hN
      (by rw [← mul_assoc, mul_right_comm, mul_inv_cancel₀ hN, one_mul, hord])
  · simp

private lemma one_sub_choose_div_symSubspaceDim_le {D : ℕ} (hD : 0 < D) (k : ℕ) :
    1 - (Nat.choose D k : ℝ) / (Matrix.symSubspaceDim D k : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsum_j : 2 * ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring
  by_cases hkD : k ≤ D
  · have hprod_le : ∀ (s : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) →
        0 ≤ ∏ i ∈ s, a i ∧ ∏ i ∈ s, a i ≤ 1 ∧ 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
      intro s a; induction s using Finset.induction with
      | empty => intro _; simp
      | insert x s hx ih =>
        intro ha; rw [Finset.prod_insert hx, Finset.sum_insert hx]
        have hax := ha x (Finset.mem_insert_self x s)
        have hih := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
        exact ⟨mul_nonneg hax.1 hih.1, by nlinarith, by nlinarith⟩
    have hratio : (Nat.choose D k : ℝ) / (Matrix.symSubspaceDim D k : ℝ) =
        ∏ j ∈ Finset.range k, (((D : ℝ) - (j : ℝ)) / ((D : ℝ) + (j : ℝ))) := by
      rw [← mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), ← Nat.cast_mul,
        ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Matrix.factorial_mul_symSubspaceDim, Nat.cast_prod,
        Nat.cast_prod, Finset.prod_div_distrib]
      exact congrArg₂ (· / ·)
        (Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub (le_trans (Finset.mem_range.mp hj).le hkD))
        (Finset.prod_congr rfl fun _ _ ↦ Nat.cast_add _ _)
    rw [hratio]
    refine (hprod_le (Finset.range k) _ fun j hj ↦ ?_).2.2.trans ?_
    · have hjle : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans (Finset.mem_range.mp hj).le hkD
      have hden : (0 : ℝ) < (D : ℝ) + (j : ℝ) := by positivity
      exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
    · calc ∑ j ∈ Finset.range k, (1 - ((D : ℝ) - (j : ℝ)) / ((D : ℝ) + (j : ℝ)))
          ≤ ∑ j ∈ Finset.range k, (2 * (j : ℝ) / (D : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
            have hden : (0 : ℝ) < (D : ℝ) + (j : ℝ) := by positivity
            rw [show 1 - ((D : ℝ) - (j : ℝ)) / ((D : ℝ) + (j : ℝ)) =
                2 * (j : ℝ) / ((D : ℝ) + (j : ℝ)) by field_simp [hden.ne']; ring]
            exact div_le_div_of_nonneg_left (by positivity) hDpos (by linarith)
        _ = (k : ℝ) * ((k : ℝ) - 1) / (D : ℝ) := by rw [← Finset.sum_div, ← Finset.mul_sum, hsum_j]
  · push Not at hkD
    rw [Nat.choose_eq_zero_of_lt hkD, Nat.cast_zero, zero_div, sub_zero, le_div_iff₀ hDpos, one_mul]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hk : (D : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkD
    nlinarith

/-- **Nakata–Turner–Murao uniform-phase `k`-design trace-norm bound.**
For every nonempty finite type `d` and every `k : ℕ`,
`‖ρ_{unif}^{(k)} - ρ_{Haar}^{(k)}‖_1 ≤ 2 k (k - 1) / |d|`. -/
theorem traceNorm_unifPhaseMoment_sub_haarStateMoment_le [Nonempty d] (k : ℕ) :
    traceNorm (unifPhaseMoment d k - Matrix.haarStateMoment d k) ≤
      2 * ((k : ℝ) * ((k : ℝ) - 1)) / (Fintype.card d : ℝ) := by
  classical
  let D : ℕ := Fintype.card d; let Dk : ℕ := Matrix.symSubspaceDim D k
  have hDpos : 0 < D := Fintype.card_pos; have hDkpos : 0 < Dk := Matrix.symSubspaceDim_pos hDpos k
  let p : Sym d k → ℝ := fun m ↦ ((fiberClass m).card : ℝ) / (D : ℝ) ^ k
  let q : Sym d k → ℝ := fun _ ↦ (Dk : ℝ)⁻¹
  have htr : traceNorm (unifPhaseMoment d k - Matrix.haarStateMoment d k) ≤
      ∑ m : Sym d k, |p m - q m| := by
    rw [unifPhaseMoment_eq_sum_classProjector, haarStateMoment_eq_sum_classProjector,
      ← Finset.sum_sub_distrib]
    refine (traceNorm_sum_le' Finset.univ _).trans <| Finset.sum_le_sum fun m _ ↦ ?_
    rw [← sub_smul, traceNorm_smul, traceNorm_pureStateProjector_classUnitVec, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hp_sum : ∑ m : Sym d k, p m = 1 := by
    have hpart : ∑ m : Sym d k, (fiberClass m).card = D ^ k := by
      simpa [D, fiberClass, Fintype.card_fun, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (f := tupleSym (d := d) (k := k))
          (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    simp only [p, ← Finset.sum_div, ← Nat.cast_sum, hpart, Nat.cast_pow]
    exact div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr hDpos.ne'))
  have hcardSym : Fintype.card (Sym d k) = Dk := by
    rw [Sym.card_sym_eq_choose]; exact (Matrix.symSubspaceDim_def D k).symm
  have hq_sum : ∑ m : Sym d k, q m = 1 := by
    simp only [q, Finset.sum_const, Finset.card_univ, hcardSym, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hDkpos.ne')
  let sLt := Finset.univ.filter fun m : Sym d k ↦ p m < q m
  have htv : ∑ m : Sym d k, |p m - q m| = 2 * ∑ m ∈ sLt, (q m - p m) := by
    have hpt (m : Sym d k) :
        |p m - q m| - (p m - q m) = if p m < q m then 2 * (q m - p m) else 0 := by
      split_ifs with h
      · rw [abs_of_neg (sub_neg.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]; ring
    have hsum := Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ hpt m
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self, sub_zero,
      ← Finset.sum_filter, ← Finset.mul_sum] at hsum
    exact hsum
  let sNodup : Finset (Sym d k) := Finset.univ.filter fun m : Sym d k ↦ m.1.Nodup
  have hcardNodup : sNodup.card = Nat.choose D k := by
    rw [show Nat.choose D k = (Finset.powersetCard k (Finset.univ : Finset d)).card by
      rw [Finset.card_powersetCard, Finset.card_univ]]
    exact Finset.card_bij (fun m hm ↦ ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
      (fun m _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, m.2⟩)
      (fun _ _ _ _ h ↦ Sym.ext (congrArg Finset.val h))
      (fun s hs ↦ ⟨⟨s.val, (Finset.mem_powersetCard.mp hs).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.nodup⟩, Finset.ext fun _ ↦ Iff.rfl⟩)
  have hsub : sLt ⊆ Finset.univ \ sNodup := fun m hm ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun hnodup ↦ by
      have hstab : stabCard m = 1 := Finset.prod_eq_one fun a _ ↦ by
        have hc := Multiset.nodup_iff_count_le_one.mp (Finset.mem_filter.mp hnodup).2 a
        interval_cases m.1.count a <;> simp
      have hN : (fiberClass m).card = k.factorial := by
        simpa [hstab] using card_fiberClass_mul_stabCard m
      have hge : q m ≤ p m := by
        simp only [p, q, hN, inv_eq_one_div]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hDkpos) (pow_pos (Nat.cast_pos.mpr hDpos) k), one_mul]
        exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim D k
      exact not_lt_of_ge hge (Finset.mem_filter.mp hm).2⟩
  rw [mul_div_assoc]
  refine (htr.trans_eq htv).trans <| mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc ∑ m ∈ sLt, (q m - p m)
      ≤ ∑ m ∈ sLt, q m := Finset.sum_le_sum fun m _ ↦ sub_le_self _ (by positivity)
    _ ≤ ∑ m ∈ Finset.univ \ sNodup, q m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 1 - (Nat.choose D k : ℝ) / (Dk : ℝ) := by
        have hle : sNodup.card ≤ Dk := by rw [← hcardSym]; exact Finset.card_le_univ _
        rw [show ∑ m ∈ Finset.univ \ sNodup, q m = ((Finset.univ \ sNodup).card : ℝ) * (Dk : ℝ)⁻¹ by
            simp only [q, Finset.sum_const, nsmul_eq_mul],
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardSym,
          Nat.cast_sub hle, hcardNodup, sub_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hDkpos.ne'), div_eq_mul_inv]
    _ ≤ (k : ℝ) * ((k : ℝ) - 1) / (D : ℝ) := one_sub_choose_div_symSubspaceDim_le hDpos k

/-- **Nakata–Turner–Murao uniform-phase `k`-design trace-distance bound.** -/
theorem traceDist_unifPhaseMoment_haarStateMoment_le [Nonempty d] (k : ℕ) :
    traceDist (unifPhaseMoment d k) (Matrix.haarStateMoment d k) ≤
      ((k : ℝ) * ((k : ℝ) - 1)) / (Fintype.card d : ℝ) := by
  rw [traceDist_def]
  have h := traceNorm_unifPhaseMoment_sub_haarStateMoment_le (d := d) k
  rw [mul_div_assoc] at h; linarith

/-- Trace-norm bound between the random-phase `k`-th moment and the unnormalized Scrooge `k`-th
moment of `diagonalEnsemble ψ₀`. -/
theorem traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le [Nonempty d] (ψ₀ : d → ℂ)
    (k : ℕ) :
    traceNorm (randomPhaseMoment ψ₀ k - unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k) ≤
      ((Fintype.card d : ℝ) * opNorm (diagonalEnsemble ψ₀)) ^ k *
        (2 * ((k : ℝ) * ((k : ℝ) - 1)) / (Fintype.card d : ℝ)) := by
  set S := tensorPower k (sqrtDensity (diagonalEnsemble ψ₀)); set R := opNorm (diagonalEnsemble ψ₀)
  have hopS : opNorm S ^ 2 ≤ R ^ k := by
    have hR : R = ‖fun j : d ↦ (‖ψ₀ j‖ ^ 2 : ℂ)‖ := by
      dsimp only [R]; rw [opNorm_def, diagonalEnsemble_def, Matrix.l2_opNorm_diagonal]
    have hbound : opNorm S ≤ Real.sqrt R ^ k := by
      rw [opNorm_def, show S = Matrix.diagonal fun I : Fin k → d ↦ ∏ r, (‖ψ₀ (I r)‖ : ℂ) by
          simp only [S, sqrtDensity_diagonalEnsemble, tensorPower_diagonal],
        Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun I ↦ ?_
      rw [norm_prod]
      calc ∏ r : Fin k, ‖(‖ψ₀ (I r)‖ : ℂ)‖
          ≤ ∏ _r : Fin k, Real.sqrt R := by
            gcongr with r _
            rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              ← Real.sqrt_sq (norm_nonneg _), hR]
            exact Real.sqrt_le_sqrt <| (show ‖ψ₀ (I r)‖ ^ 2 = ‖(‖ψ₀ (I r)‖ ^ 2 : ℂ)‖ by
              rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]).le.trans
              (norm_le_pi_norm (fun j : d ↦ (‖ψ₀ j‖ ^ 2 : ℂ)) (I r))
        _ = Real.sqrt R ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc opNorm S ^ 2 ≤ (Real.sqrt R ^ k) ^ 2 := pow_le_pow_left₀ (opNorm_nonneg _) hbound 2
      _ = (Real.sqrt R ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ = R ^ k := by rw [Real.sq_sqrt (opNorm_nonneg _)]
  have hsub : randomPhaseMoment ψ₀ k - unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k =
      ((Fintype.card d : ℂ) ^ k) •
        (S * (unifPhaseMoment d k - Matrix.haarStateMoment d k) * S) := by
    rw [randomPhaseMoment_eq_card_pow_smul_conj_unifPhaseMoment, unnormalizedScroogeMoment_def,
      ← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, traceNorm_smul, norm_pow, Complex.norm_natCast]
  calc (Fintype.card d : ℝ) ^ k *
        traceNorm (S * (unifPhaseMoment d k - Matrix.haarStateMoment d k) * S)
      ≤ (Fintype.card d : ℝ) ^ k * opNorm S ^ 2 *
          traceNorm (unifPhaseMoment d k - Matrix.haarStateMoment d k) := by
        have h := mul_le_mul_of_nonneg_left (traceNorm_mul_mul_le S
          (unifPhaseMoment d k - Matrix.haarStateMoment d k) S)
          (by positivity : (0 : ℝ) ≤ (Fintype.card d : ℝ) ^ k); linarith
    _ ≤ (Fintype.card d : ℝ) ^ k * R ^ k *
          (2 * ((k : ℝ) * ((k : ℝ) - 1)) / (Fintype.card d : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hopS (by positivity))
          (traceNorm_unifPhaseMoment_sub_haarStateMoment_le k) (traceNorm_nonneg _)
          (mul_nonneg (by positivity) (pow_nonneg (opNorm_nonneg _) k))
    _ = _ := by rw [mul_pow]

/-- Energy-eigenbasis-rotated trace-norm bound between the random-phase `k`-th moment and the
unnormalized Scrooge `k`-th moment of `U * diagonalEnsemble ψ₀ * Uᴴ`. -/
theorem traceNorm_unitary_randomPhase_sub_unnormalizedScroogeMoment_le [Nonempty d]
    (U : Matrix.unitaryGroup d ℂ) (ψ₀ : d → ℂ) (k : ℕ) :
    traceNorm (ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k -
        unnormalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
      ((Fintype.card d : ℝ) * opNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ)) ^ k *
        (2 * ((k : ℝ) * ((k : ℝ) - 1)) / (Fintype.card d : ℝ)) := by
  let V : Matrix.unitaryGroup (Fin k → d) ℂ := ⟨tensorPower k U.1, tensorPower_mem_unitaryGroup U k⟩
  have hop : opNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) = opNorm (diagonalEnsemble ψ₀) := by
    rw [opNorm_def, opNorm_def, show U.1ᴴ = ((U⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) from
      rfl, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [ensembleMoment_unitary_randomPhaseVec,
    unnormalizedScroogeMoment_conj_unitary U (posSemidef_diagonalEnsemble ψ₀),
    show tensorPower k U.1 * randomPhaseMoment ψ₀ k * tensorPower k U.1ᴴ -
        tensorPower k U.1 * unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k * tensorPower k U.1ᴴ =
        V.1 * (randomPhaseMoment ψ₀ k - unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k) * V.1ᴴ by
      simp only [V, Matrix.mul_sub, Matrix.sub_mul, tensorPower_conjTranspose],
    traceNorm_conj_unitary V, hop]
  exact traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le ψ₀ k
end MultisetDecomposition

/-! ### 3. Late-time temporal ensemble and `k`-th no-resonance condition -/

section TemporalEnsemble
variable {d : Type*}

/-- The `k`-th no-resonance condition on energy eigenvalues `E : d → ℝ`: two `k`-tuples of levels
have equal sum if and only if they agree up to permutation. -/
def HasNoResonanceCondition (E : d → ℝ) (k : ℕ) : Prop :=
  ∀ I J : Fin k → d, (∑ r : Fin k, E (I r) = ∑ r : Fin k, E (J r)) ↔
    ∃ π : Equiv.Perm (Fin k), (fun r ↦ I (π r)) = J
theorem hasNoResonanceCondition_def (E : d → ℝ) (k : ℕ) :
    HasNoResonanceCondition E k ↔ ∀ I J : Fin k → d,
      (∑ r : Fin k, E (I r) = ∑ r : Fin k, E (J r)) ↔
        ∃ π : Equiv.Perm (Fin k), (fun r ↦ I (π r)) = J := by rfl

/-- For `k = 1`, the no-resonance condition is equivalent to injectivity (non-degeneracy) of `E`. -/
theorem hasNoResonanceCondition_one_iff_injective (E : d → ℝ) :
    HasNoResonanceCondition E 1 ↔ Function.Injective E := by
  rw [hasNoResonanceCondition_def]
  refine ⟨fun h i j hij ↦ ?_, fun hinj I J ↦ ⟨fun hsum ↦ ?_, fun ⟨π, hπ⟩ ↦ ?_⟩⟩
  · obtain ⟨π, hπ⟩ := (h (fun _ ↦ i) (fun _ ↦ j)).mp (by simpa using hij); exact congrFun hπ 0
  · exact ⟨1, funext fun r ↦ by rw [Fin.eq_zero r]; exact hinj (by simpa using hsum)⟩
  · rw [← hπ]; exact (Equiv.sum_comp π (fun r ↦ E (I r))).symm

/-- Time-evolved state vector `e^{-i E t} |ψ₀⟩` in the energy eigenbasis. -/
def timeEvolvedVec (E : d → ℝ) (ψ₀ : d → ℂ) (t : ℝ) : d → ℂ :=
  fun j ↦ Complex.exp (-(Complex.I * (E j : ℂ) * (t : ℂ))) * ψ₀ j
theorem timeEvolvedVec_def (E : d → ℝ) (ψ₀ : d → ℂ) (t : ℝ) :
    timeEvolvedVec E ψ₀ t =
      fun j ↦ Complex.exp (-(Complex.I * (E j : ℂ) * (t : ℂ))) * ψ₀ j := by rfl
@[simp, grind =] theorem timeEvolvedVec_apply (E : d → ℝ) (ψ₀ : d → ℂ) (t : ℝ) (j : d) :
    timeEvolvedVec E ψ₀ t j = Complex.exp (-(Complex.I * (E j : ℂ) * (t : ℂ))) * ψ₀ j := by rfl
/-- Unitary time evolution preserves the squared `ℓ²` norm of `ψ₀`. -/
theorem norm_sq_timeEvolvedVec [Fintype d] (E : d → ℝ) (ψ₀ : d → ℂ) (t : ℝ) :
    ∑ j : d, ‖timeEvolvedVec E ψ₀ t j‖ ^ 2 = ∑ j : d, ‖ψ₀ j‖ ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [timeEvolvedVec_apply, norm_mul, show -(Complex.I * (E j : ℂ) * (t : ℂ)) =
      ((-(E j * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Finite-time temporal ensemble `k`-th moment operator `T⁻¹ ∫_0^T (|ψ(t)⟩⟨ψ(t)|)^{⊗ k} dt`. -/
def temporalMoment (E : d → ℝ) (ψ₀ : d → ℂ) (k : ℕ) (T : ℝ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun I J ↦ ((T : ℂ)⁻¹) *
    ∫ t in (0 : ℝ)..T, (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) I J
theorem temporalMoment_def (E : d → ℝ) (ψ₀ : d → ℂ) (k : ℕ) (T : ℝ) :
    temporalMoment E ψ₀ k T = Matrix.of fun I J ↦ ((T : ℂ)⁻¹) *
      ∫ t in (0 : ℝ)..T, (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) I J := by rfl
@[simp, grind =] theorem temporalMoment_apply (E : d → ℝ) (ψ₀ : d → ℂ) (k : ℕ) (T : ℝ)
    (I J : Fin k → d) : temporalMoment E ψ₀ k T I J = ((T : ℂ)⁻¹) *
      ∫ t in (0 : ℝ)..T, (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) I J := by rfl

/-- The finite-time temporal `k`-th moment operator is Hermitian. -/
theorem isHermitian_temporalMoment (E : d → ℝ) (ψ₀ : d → ℂ) (k : ℕ) (T : ℝ) :
    (temporalMoment E ψ₀ k T).IsHermitian := by
  ext I J
  change (starRingEnd ℂ) (((T : ℂ)⁻¹) *
    ∫ t in (0 : ℝ)..T, (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) J I) = _
  rw [map_mul, map_inv₀, Complex.conj_ofReal]; congr 1
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← integral_conj]; congr 2; funext t
  exact congrFun (congrFun (isHermitian_tensorPower k (isHermitian_pureStateProjector _)).eq I) J

private lemma tensorPower_timeEvolvedVec_apply (E : d → ℝ) (ψ₀ : d → ℂ) (k : ℕ) (t : ℝ)
    (I J : Fin k → d) :
    (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) I J =
      (∏ r : Fin k, ψ₀ (I r) * star (ψ₀ (J r))) *
        Complex.exp ((Complex.I * ((∑ r : Fin k, E (J r) - ∑ r : Fin k, E (I r) : ℝ) : ℂ)) *
          (t : ℂ)) := by
  have hterm (r : Fin k) : (timeEvolvedVec E ψ₀ t (I r)) * star (timeEvolvedVec E ψ₀ t (J r)) =
      (ψ₀ (I r) * star (ψ₀ (J r))) *
        Complex.exp ((Complex.I * ((E (J r) - E (I r) : ℝ) : ℂ)) * (t : ℂ)) := by
    rw [timeEvolvedVec_apply, timeEvolvedVec_apply, star_mul, Complex.star_def, ← Complex.exp_conj,
      map_neg, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    calc _ = (ψ₀ (I r) * (starRingEnd ℂ) (ψ₀ (J r))) *
              (Complex.exp (-(Complex.I * (E (I r) : ℂ) * (t : ℂ))) *
                Complex.exp (-(-Complex.I * (E (J r) : ℂ) * (t : ℂ)))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  simp only [tensorPower_apply, pureStateProjector_apply, hterm, Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Finset.sum_sub_distrib]

/-- Entrywise convergence of the finite-time temporal `k`-th moment operator to the random-phase
`k`-th moment operator under the `k`-th no-resonance condition. -/
theorem tendsto_temporalMoment_eq_randomPhaseMoment [Fintype d] {E : d → ℝ} {k : ℕ}
    (hNR : HasNoResonanceCondition E k) (ψ₀ : d → ℂ) (I J : Fin k → d) :
    Tendsto (fun T : ℝ ↦ temporalMoment E ψ₀ k T I J) atTop (𝓝 (randomPhaseMoment ψ₀ k I J)) := by
  classical
  let ω : ℝ := ∑ r : Fin k, E (J r) - ∑ r : Fin k, E (I r)
  let c : ℂ := ∏ r : Fin k, ψ₀ (I r) * star (ψ₀ (J r))
  have hfun (T : ℝ) : temporalMoment E ψ₀ k T I J =
      ((T : ℂ)⁻¹) * (c * ∫ t in (0 : ℝ)..T, Complex.exp ((Complex.I * (ω : ℂ)) * (t : ℂ))) := by
    rw [temporalMoment_apply]
    simp_rw [tensorPower_timeEvolvedVec_apply, intervalIntegral.integral_const_mul]; rfl
  by_cases hω : ω = 0
  · obtain ⟨π, hπ⟩ := (hNR I J).mp (by linarith : ∑ r : Fin k, E (I r) = ∑ r : Fin k, E (J r))
    have hbal := (tupleSym_eq_iff_card_filter I J).mp
      ((tupleSym_eq_iff_exists_perm I J).mpr ⟨π, hπ⟩)
    have hce : c = randomPhaseMoment ψ₀ k I J := by
      rw [randomPhaseMoment_apply, ite_eq_left_iff.mpr fun h ↦ absurd hbal h]
      simp only [c, Finset.prod_mul_distrib, ← hπ]
      rw [Equiv.prod_comp π (fun r ↦ star (ψ₀ (I r))), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by
        simpa [Complex.star_def] using Complex.mul_conj' (ψ₀ (I r))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hfun T]; simp only [hω, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [← hce, mul_comm c (T : ℂ), ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne'), one_mul]
  · have hnot : ¬ ∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
        (Finset.univ.filter fun r : Fin k ↦ J r = a).card := fun hbal ↦
      hω (sub_eq_zero.mpr ((hNR I J).mpr ((tupleSym_eq_iff_exists_perm I J).mp
        ((tupleSym_eq_iff_card_filter I J).mpr hbal))).symm)
    rw [randomPhaseMoment_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hα : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (‖c‖ * 2 / |ω|))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hfun T, integral_exp_mul_complex hα, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, norm_div,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by
        rw [show Complex.I * (ω : ℂ) * (T : ℂ) = ((ω * T : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    calc T⁻¹ * (‖c‖ * (‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ / |ω|))
        ≤ T⁻¹ * (‖c‖ * (2 / |ω|)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (abs_nonneg ω))
            (norm_nonneg c)) (inv_nonneg.mpr hT.le)
      _ = (‖c‖ * 2 / |ω|) * T⁻¹ := by ring

/-- Trace-norm convergence of the finite-time temporal `k`-th moment operator to the random-phase
`k`-th moment operator under the `k`-th no-resonance condition. -/
theorem tendsto_traceNorm_temporalMoment_sub_randomPhaseMoment [Fintype d] [DecidableEq d]
    {E : d → ℝ} {k : ℕ} (hNR : HasNoResonanceCondition E k) (ψ₀ : d → ℂ) :
    Tendsto (fun T : ℝ ↦ traceNorm (temporalMoment E ψ₀ k T - randomPhaseMoment ψ₀ k)) atTop
      (𝓝 0) := by
  have hle (T : ℝ) : traceNorm (temporalMoment E ψ₀ k T - randomPhaseMoment ψ₀ k) ≤
      ∑ I : Fin k → d, ∑ J : Fin k → d,
        ‖temporalMoment E ψ₀ k T I J - randomPhaseMoment ψ₀ k I J‖ *
          traceNorm (Matrix.single I J (1 : ℂ)) := by
    rw [show temporalMoment E ψ₀ k T - randomPhaseMoment ψ₀ k = ∑ I : Fin k → d, ∑ J : Fin k → d,
        (temporalMoment E ψ₀ k T I J - randomPhaseMoment ψ₀ k I J) •
          Matrix.single I J (1 : ℂ) by ext; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]]
    exact (traceNorm_sum_le' Finset.univ _).trans <| Finset.sum_le_sum fun I _ ↦
      (traceNorm_sum_le' Finset.univ _).trans <| Finset.sum_le_sum fun J _ ↦
        le_of_eq (traceNorm_smul _ _)
  have hsum : Tendsto (fun T : ℝ ↦ ∑ I : Fin k → d, ∑ J : Fin k → d,
      ‖temporalMoment E ψ₀ k T I J - randomPhaseMoment ψ₀ k I J‖ *
        traceNorm (Matrix.single I J (1 : ℂ))) atTop (𝓝 0) := by
    have hIJ (I J : Fin k → d) : Tendsto (fun T : ℝ ↦
        ‖temporalMoment E ψ₀ k T I J - randomPhaseMoment ψ₀ k I J‖ *
          traceNorm (Matrix.single I J (1 : ℂ))) atTop (𝓝 0) := by
      have h0 := (tendsto_temporalMoment_eq_randomPhaseMoment hNR ψ₀ I J).sub
        (tendsto_const_nhds (x := randomPhaseMoment ψ₀ k I J))
      rw [sub_self] at h0
      simpa only [norm_zero, zero_mul] using
        h0.norm.mul_const (traceNorm (Matrix.single I J (1 : ℂ)))
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun I _ ↦ tendsto_finsetSum Finset.univ fun J _ ↦ hIJ I J
  exact squeeze_zero (fun _ ↦ traceNorm_nonneg _) hle hsum

/-- Trace-distance convergence of the finite-time temporal `k`-th moment operator to the
random-phase `k`-th moment operator under the `k`-th no-resonance condition. -/
theorem tendsto_traceDist_temporalMoment_randomPhaseMoment [Fintype d] [DecidableEq d]
    {E : d → ℝ} {k : ℕ} (hNR : HasNoResonanceCondition E k) (ψ₀ : d → ℂ) :
    Tendsto (fun T : ℝ ↦ traceDist (temporalMoment E ψ₀ k T) (randomPhaseMoment ψ₀ k)) atTop
      (𝓝 0) := by
  simp_rw [traceDist_def]
  simpa using (tendsto_traceNorm_temporalMoment_sub_randomPhaseMoment hNR ψ₀).const_mul (1 / 2 : ℝ)

/-- Trace-norm convergence of the energy-eigenbasis-rotated temporal `k`-th moment operator to the
rotated random-phase `k`-th moment operator under the `k`-th no-resonance condition. -/
theorem tendsto_traceNorm_unitary_temporalMoment_sub_randomPhaseMoment [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) {E : d → ℝ} {k : ℕ} (hNR : HasNoResonanceCondition E k)
    (ψ₀ : d → ℂ) :
    Tendsto (fun T : ℝ ↦
      traceNorm ((Matrix.of fun I J ↦ ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
          (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) I J) -
        ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k))
      atTop (𝓝 0) := by
  let V : Matrix.unitaryGroup (Fin k → d) ℂ := ⟨tensorPower k U.1, tensorPower_mem_unitaryGroup U k⟩
  have hrot (T : ℝ) : (Matrix.of fun I J ↦ ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
      (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) I J) =
      tensorPower k U.1 * temporalMoment E ψ₀ k T * (tensorPower k U.1)ᴴ := by
    have hint (K L : Fin k → d) : IntervalIntegrable (fun t : ℝ ↦
        (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) K L) volume 0 T :=
      (show Continuous fun t : ℝ ↦
          (tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) K L by
        simp_rw [tensorPower_timeEvolvedVec_apply]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
    ext I J; simp only [Matrix.of_apply]
    simp_rw [tensorPower_pureStateProjector_mulVec U.1 _ k I J]
    have hsum_int (K : Fin k → d) : IntervalIntegrable (fun t : ℝ ↦ ∑ L : Fin k → d,
        tensorPower k U.1 I K *
          ((tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) K L *
            (tensorPower k U.1)ᴴ L J)) volume 0 T := by
      rw [show (fun t : ℝ ↦ ∑ L : Fin k → d, tensorPower k U.1 I K *
          ((tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) K L *
            (tensorPower k U.1)ᴴ L J)) = ∑ L : Fin k → d, fun t : ℝ ↦ tensorPower k U.1 I K *
          ((tensorPower k (pureStateProjector (timeEvolvedVec E ψ₀ t))) K L *
            (tensorPower k U.1)ᴴ L J) by ext t; simp [Finset.sum_apply]]
      exact IntervalIntegrable.sum Finset.univ fun L _ ↦
        ((hint K L).mul_const ((tensorPower k U.1)ᴴ L J)).const_mul (tensorPower k U.1 I K)
    rw [intervalIntegral.integral_finsetSum fun K _ ↦ hsum_int K, Finset.mul_sum]
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun L _ ↦
        ((hint K L).mul_const ((tensorPower k U.1)ᴴ L J)).const_mul (tensorPower k U.1 I K),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        temporalMoment_apply]; ring
  simp_rw [show ∀ T : ℝ, traceNorm ((Matrix.of fun I J ↦ ((T : ℂ)⁻¹) * ∫ t in (0 : ℝ)..T,
        (tensorPower k (pureStateProjector (U.1.mulVec (timeEvolvedVec E ψ₀ t)))) I J) -
      ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k) =
      traceNorm (temporalMoment E ψ₀ k T - randomPhaseMoment ψ₀ k) from fun T ↦ by
    rw [hrot T, ensembleMoment_unitary_randomPhaseVec,
      show tensorPower k U.1 * temporalMoment E ψ₀ k T * (tensorPower k U.1)ᴴ -
          tensorPower k U.1 * randomPhaseMoment ψ₀ k * tensorPower k U.1ᴴ =
          V.1 * (temporalMoment E ψ₀ k T - randomPhaseMoment ψ₀ k) * V.1ᴴ by
        simp only [V, Matrix.mul_sub, Matrix.sub_mul, tensorPower_conjTranspose],
      traceNorm_conj_unitary V]]
  exact tendsto_traceNorm_temporalMoment_sub_randomPhaseMoment hNR ψ₀
end TemporalEnsemble

/-! ### 4. Random-phase Loewner dominance and bipartite moment upper bound -/

section RandomPhaseLoewnerBound
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Loewner dominance of the random-phase `k`-th moment by the symmetric-group permutation sum.**
For every `ψ₀ : d → ℂ` and `k : ℕ`,
`randomPhaseMoment ψ₀ k ≼ ∑ π ∈ S_k, (√σ_diag)^{⊗ k} π (√σ_diag)^{⊗ k}`. -/
theorem randomPhaseMoment_le_sum_replicaPerm (ψ₀ : d → ℂ) (k : ℕ) :
    ((∑ π : Equiv.Perm (Fin k),
        tensorPower k (sqrtDensity (diagonalEnsemble ψ₀)) * Matrix.replicaPerm (d := d) π *
          tensorPower k (sqrtDensity (diagonalEnsemble ψ₀))) -
      randomPhaseMoment ψ₀ k).PosSemidef := by
  let w : Sym d k → ℝ := fun m ↦ ∏ a : d, (‖ψ₀ a‖ ^ 2) ^ (m.1.count a)
  have hw (I : Fin k → d) : ∏ r : Fin k, (‖ψ₀ (I r)‖ ^ 2 : ℂ) = (w (tupleSym I) : ℂ) := by
    rw [prod_fiberwise_pow I (fun a ↦ (‖ψ₀ a‖ ^ 2 : ℂ))]
    simp only [w, Complex.ofReal_prod, Complex.ofReal_pow, count_tupleSym]
  rw [show (∑ π : Equiv.Perm (Fin k),
        tensorPower k (sqrtDensity (diagonalEnsemble ψ₀)) * Matrix.replicaPerm (d := d) π *
          tensorPower k (sqrtDensity (diagonalEnsemble ψ₀))) - randomPhaseMoment ψ₀ k =
      ∑ m : Sym d k, ((((fiberClass m).card : ℝ) * (((stabCard m : ℝ) - 1) * w m) : ℝ) : ℂ) •
        pureStateProjector (classUnitVec m) by
    rw [sqrtDensity_diagonalEnsemble, tensorPower_diagonal]; ext I J
    rw [sum_classProjector_apply, Matrix.sub_apply, Matrix.sum_apply, randomPhaseMoment_apply]
    simp_rw [← tupleSym_eq_iff_card_filter]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.replicaPerm_apply]
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      show (∑ π : Equiv.Perm (Fin k), if (fun r ↦ I (π r)) = J then (1 : ℂ) else 0) =
        ((Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun r ↦ I (π r)) = J).card : ℂ) by
        simp [Finset.sum_boole], card_perm_comp_eq_stabCard I J]
    have hpos : ((fiberClass (tupleSym I)).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fiberClass_nonempty _).card_pos.ne'
    split_ifs with hIJ
    · rw [hw I, ← prod_eq_of_card_filter_eq ((tupleSym_eq_iff_card_filter I J).mp hIJ)
          (fun a ↦ (‖ψ₀ a‖ : ℂ)),
        show (∏ r : Fin k, (‖ψ₀ (I r)‖ : ℂ)) * (stabCard (tupleSym I) : ℂ) *
            (∏ r : Fin k, (‖ψ₀ (I r)‖ : ℂ)) = (stabCard (tupleSym I) : ℂ) * (w (tupleSym I) : ℂ) by
          rw [mul_comm _ (stabCard (tupleSym I) : ℂ), mul_assoc, ← Finset.prod_mul_distrib,
            show ∏ r : Fin k, (‖ψ₀ (I r)‖ : ℂ) * (‖ψ₀ (I r)‖ : ℂ) =
              ∏ r : Fin k, (‖ψ₀ (I r)‖ ^ 2 : ℂ) from Finset.prod_congr rfl fun _ _ ↦ by rw [sq],
            hw I]]
      push_cast
      linear_combination -(((stabCard (tupleSym I) : ℂ) - 1) * (w (tupleSym I) : ℂ)) *
        mul_inv_cancel₀ hpos
    · simp]
  refine Matrix.posSemidef_sum Finset.univ fun m _ ↦
    (posSemidef_pureStateProjector (classUnitVec m)).smul (Complex.nonneg_iff.mpr ⟨?_, rfl⟩)
  have hstab : (1 : ℝ) ≤ (stabCard m : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun a _ ↦ Nat.factorial_pos (m.1.count a) : 0 < stabCard m)
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hstab) (Finset.prod_nonneg fun _ _ ↦ by positivity))

/-- Sharpened `arXiv:2601.00266v3` trace-norm bound (`main_v8.tex`, Sec. III.A / App. C.1)
between the random-phase `k`-th moment and `unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k`
without any `(D ‖σ_diag‖_∞)^k` or `‖σ_diag‖_∞` dependence: under `4 k² ‖σ_diag‖₂ ≤ 1`,
`‖ρ_RP^{(k)} - ρ̃_Scrooge^{(k)}(σ_diag)‖₁ ≤ (9 / 8) k² ‖σ_diag‖₂²`. -/
theorem traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le_hsNorm {ψ₀ : d → ℂ}
    (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (diagonalEnsemble ψ₀) ≤ 1) :
    traceNorm (randomPhaseMoment ψ₀ k - unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k) ≤
      (9 / 8 : ℝ) * (k : ℝ) ^ 2 * hsNorm (diagonalEnsemble ψ₀) ^ 2 := by
  set σ : Matrix d d ℂ := diagonalEnsemble ψ₀
  have hσ : σ.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_diagonalEnsemble ψ₀, by
      rw [trace_diagonalEnsemble]
      exact (Matrix.isDensityMatrix_iff.mp (isDensityMatrix_pureStateProjector hψ₀)).2⟩
  have : Nonempty d := hσ.nonempty
  set S : Matrix (Fin k → d) (Fin k → d) ℂ := tensorPower k (sqrtDensity σ)
  set G : Matrix (Fin k → d) (Fin k → d) ℂ :=
    ∑ π : Equiv.Perm (Fin k), S * Matrix.replicaPerm (d := d) π * S
  have htr_RP : (randomPhaseMoment ψ₀ k).trace = 1 := by
    have hdiag (I : Fin k → d) :
        randomPhaseMoment ψ₀ k I I = ∏ r : Fin k, (‖ψ₀ (I r)‖ ^ 2 : ℂ) := by
      rw [randomPhaseMoment_apply, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ ↦ rfl) h]
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [hdiag]
    rw [← Fintype.prod_sum fun (_ : Fin k) (j : d) ↦ (‖ψ₀ j‖ ^ 2 : ℂ),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ j : d, (‖ψ₀ j‖ ^ 2 : ℂ) = 1 := by
      rw [← Matrix.trace_diagonal, ← diagonalEnsemble_def]
      exact hσ.trace
    rw [h1, one_pow]
  have hG_sub_RP : traceNorm (randomPhaseMoment ψ₀ k - G) = G.trace.re - 1 := by
    rw [traceNorm_sub_comm, traceNorm_of_posSemidef (randomPhaseMoment_le_sum_replicaPerm ψ₀ k),
      Matrix.trace_sub, Complex.sub_re, htr_RP, Complex.one_re]
  have hG_tr : G.trace.re = ∑ π : Equiv.Perm (Fin k),
      ((Matrix.replicaPerm (d := d) π * tensorPower k σ).trace).re := by
    simp only [G, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun π _ ↦ congrArg Complex.re ?_
    rw [show S * Matrix.replicaPerm (d := d) π * S =
        Matrix.replicaPerm (d := d) π * tensorPower k σ by
      simp only [S]
      rw [tensorPower_def, ← Matrix.commute_replicaPerm_kroneckerPower π _, ← tensorPower_def,
        Matrix.mul_assoc, tensorPower_mul, sqrtDensity_mul_self (posSemidef_diagonalEnsemble ψ₀)]]
  let D : ℕ := Fintype.card d
  let Dk : ℕ := Matrix.symSubspaceDim D k
  have hDpos : 0 < D := Fintype.card_pos
  have hDkpos : 0 < Dk := Matrix.symSubspaceDim_pos hDpos k
  have hkfac_pos : 0 < k.factorial := Nat.factorial_pos k
  let c : ℝ := (D : ℝ) ^ k / (k.factorial * Dk : ℝ)
  have hc_pos : 0 < c := div_pos (pow_pos (Nat.cast_pos.mpr hDpos) k)
    (mul_pos (Nat.cast_pos.mpr hkfac_pos) (Nat.cast_pos.mpr hDkpos))
  have hc_le : c ≤ 1 :=
    (div_le_one (mul_pos (Nat.cast_pos.mpr hkfac_pos) (Nat.cast_pos.mpr hDkpos))).mpr
      (by exact_mod_cast Matrix.pow_le_factorial_mul_symSubspaceDim D k)
  have hunnorm : unnormalizedScroogeMoment σ k = (c : ℂ) • G := by
    rw [unnormalizedScroogeMoment_def, Matrix.haarStateMoment_def, Matrix.symSubspaceProj_def]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_smul]
    rw [show (∑ x : Equiv.Perm (Fin k),
        tensorPower k (sqrtDensity σ) * Matrix.replicaPerm (d := d) x *
          tensorPower k (sqrtDensity σ)) = G from rfl]
    congr 1
    simp only [c, D, Dk]
    push_cast
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hG_eq : G = ((c⁻¹ : ℝ) : ℂ) • unnormalizedScroogeMoment σ k := by
    rw [hunnorm, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
      Complex.ofReal_one, one_smul]
  have hG_psd : G.PosSemidef := by
    rw [hG_eq]
    exact (posSemidef_unnormalizedScroogeMoment σ k).smul
      (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hc_pos.le, rfl⟩)
  have hG_sub_unnorm :
      traceNorm (G - unnormalizedScroogeMoment σ k) = (1 - c) * G.trace.re := by
    rw [hunnorm, show G - (c : ℂ) • G = ((1 - c : ℝ) : ℂ) • G by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul],
      traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc_le),
      traceNorm_of_posSemidef hG_psd]
  set ch : ℝ := (Nat.choose k 2 : ℝ)
  set r : ℝ := hsNorm σ
  have hr_nn : 0 ≤ r := hsNorm_nonneg σ
  have hch_real : 2 * ch ≤ (k : ℝ) ^ 2 := by
    have hch_nat : 2 * Nat.choose k 2 ≤ k ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.mul_div_le (k * (k - 1)) 2).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    exact (by exact_mod_cast hch_nat : (2 : ℝ) * (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2)
  have hchr8 : 8 * (ch * r) ≤ 1 := calc
    8 * (ch * r) = (2 * ch) * (4 * r) := by ring
    _ ≤ (k : ℝ) ^ 2 * (4 * r) := mul_le_mul_of_nonneg_right hch_real (by positivity)
    _ = 4 * (k : ℝ) ^ 2 * r := by ring
    _ ≤ 1 := hsmall
  have hchr : ch * r ≤ 1 / 8 := by linarith
  have hchr2 : ch * r ^ 2 ≤ 1 / 32 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hch0 : ch = 0 := by simp [ch]
      rw [hch0, zero_mul]
      norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hr4 : 4 * r ≤ 1 := calc
        4 * r = 4 * 1 * r := by ring
        _ ≤ 4 * (k : ℝ) ^ 2 * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hksq (by norm_num)) hr_nn
        _ ≤ 1 := hsmall
      calc ch * r ^ 2 = (ch * r) * r := by ring
        _ ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) :=
            mul_le_mul hchr (by linarith) hr_nn (by norm_num)
        _ = 1 / 32 := by norm_num
  have hsum_le : G.trace.re ≤ 1 + ch * r ^ 2 / (1 - ch * r) := by
    rw [hG_tr]
    exact sum_re_trace_replicaPerm_mul_tensorPower_le hσ k (by linarith)
  have hquot : ch * r ^ 2 / (1 - ch * r) ≤ (8 / 7 : ℝ) * (ch * r ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    calc ch * r ^ 2 = (8 / 7 : ℝ) * (ch * r ^ 2) * (7 / 8 : ℝ) := by ring
      _ ≤ (8 / 7 : ℝ) * (ch * r ^ 2) * (1 - ch * r) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRP_G_ub : traceNorm (randomPhaseMoment ψ₀ k - G) ≤ (8 / 7 : ℝ) * (ch * r ^ 2) := by
    linarith
  have hG_tr_ub : G.trace.re ≤ 29 / 28 := by linarith
  have hinvD : (D : ℝ)⁻¹ ≤ r ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (Nat.cast_pos.mpr hDpos), mul_comm]
    exact one_le_card_mul_hsNorm_sq hσ
  have h1_sub_c : 1 - c ≤ ch * r ^ 2 := by
    have h2 : 1 - c ≤ ch / (D : ℝ) := by
      linarith [pow_div_factorial_mul_symSubspaceDim_ge hDpos k]
    rw [div_eq_mul_inv] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hinvD (Nat.cast_nonneg _))
  have hG_sub_unnorm_le :
      traceNorm (G - unnormalizedScroogeMoment σ k) ≤ (29 / 28 : ℝ) * (ch * r ^ 2) := by
    rw [hG_sub_unnorm]
    have hG_tr_nn : 0 ≤ G.trace.re := (Complex.nonneg_iff.mp hG_psd.trace_nonneg).1
    calc (1 - c) * G.trace.re
        ≤ (ch * r ^ 2) * (29 / 28 : ℝ) :=
          mul_le_mul h1_sub_c hG_tr_ub hG_tr_nn (by positivity)
      _ = (29 / 28 : ℝ) * (ch * r ^ 2) := mul_comm _ _
  calc traceNorm (randomPhaseMoment ψ₀ k - unnormalizedScroogeMoment σ k)
      ≤ traceNorm (randomPhaseMoment ψ₀ k - G) +
          traceNorm (G - unnormalizedScroogeMoment σ k) := traceNorm_sub_le _ G _
    _ ≤ (8 / 7 : ℝ) * (ch * r ^ 2) + (29 / 28 : ℝ) * (ch * r ^ 2) :=
        add_le_add hRP_G_ub hG_sub_unnorm_le
    _ = (61 / 28 : ℝ) * (ch * r ^ 2) := by ring
    _ ≤ (61 / 28 : ℝ) * (((k : ℝ) ^ 2 / 2) * r ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r))
          (by norm_num)
    _ = (61 / 56 : ℝ) * ((k : ℝ) ^ 2 * r ^ 2) := by ring
    _ ≤ (9 / 8 : ℝ) * ((k : ℝ) ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (9 / 8 : ℝ) * (k : ℝ) ^ 2 * r ^ 2 := by ring

/-- Energy-eigenbasis-rotated `O(k² ‖σ_diag‖₂²)` trace-norm bound (`arXiv:2601.00266v3`,
`main_v8.tex`, Sec. III.A / App. C.1) between the random-phase `k`-th moment and
`unnormalizedScroogeMoment (U * diagonalEnsemble ψ₀ * Uᴴ) k` under `4 k² ‖σ_diag‖₂ ≤ 1`. -/
theorem traceNorm_unitary_randomPhase_sub_unnormalizedScroogeMoment_le_hsNorm
    (U : Matrix.unitaryGroup d ℂ) {ψ₀ : d → ℂ} (hψ₀ : ∑ j : d, ‖ψ₀ j‖ ^ 2 = 1) {k : ℕ}
    (hsmall : 4 * (k : ℝ) ^ 2 * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) ≤ 1) :
    traceNorm (ensembleMoment (phaseTorusMeasure d) (fun z ↦ U.1.mulVec (randomPhaseVec ψ₀ z)) k -
        unnormalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) ≤
      (9 / 8 : ℝ) * (k : ℝ) ^ 2 * hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) ^ 2 := by
  let V : Matrix.unitaryGroup (Fin k → d) ℂ := ⟨tensorPower k U.1, tensorPower_mem_unitaryGroup U k⟩
  have hhs : hsNorm (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) = hsNorm (diagonalEnsemble ψ₀) := by
    rw [hsNorm_def, hsNorm_def,
      show U.1ᴴ = ((U⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) from rfl,
      Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]
  rw [ensembleMoment_unitary_randomPhaseVec,
    unnormalizedScroogeMoment_conj_unitary U (posSemidef_diagonalEnsemble ψ₀),
    show tensorPower k U.1 * randomPhaseMoment ψ₀ k * tensorPower k U.1ᴴ -
        tensorPower k U.1 * unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k * tensorPower k U.1ᴴ =
        V.1 * (randomPhaseMoment ψ₀ k - unnormalizedScroogeMoment (diagonalEnsemble ψ₀) k) * V.1ᴴ by
      simp only [V, Matrix.mul_sub, Matrix.sub_mul, tensorPower_conjTranspose],
    traceNorm_conj_unitary V, hhs]
  exact traceNorm_randomPhaseMoment_sub_unnormalizedScroogeMoment_le_hsNorm hψ₀
    (by simpa only [hhs] using hsmall)

private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace.re := by
  classical
  rw [show (P * Q).trace = (sqrtDensity P * Q * (sqrtDensity P)ᴴ).trace by
    rw [conjTranspose_sqrtDensity, Matrix.trace_mul_cycle, sqrtDensity_mul_self hP]]
  exact (Complex.nonneg_iff.mp (hQ.mul_mul_conjTranspose_same (sqrtDensity P)).trace_nonneg).1

/-- Moment upper bound for any positive semidefinite observable `A` averaged over the random-phase
ensemble. -/
theorem integral_randomPhase_quadForm_pow_le {A : Matrix d d ℂ} (hA : A.PosSemidef)
    (ψ₀ : d → ℂ) (k : ℕ) :
    ∫ z, (scroogeOverlap A (randomPhaseVec ψ₀ z)) ^ k ∂phaseTorusMeasure d ≤
      ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := d) π * tensorPower k (diagonalEnsemble ψ₀ * A)).trace).re := by
  have hint (K L : Fin k → d) : Integrable (fun z : d → sphere (0 : ℂ) 1 ↦
      (tensorPower k (pureStateProjector (randomPhaseVec ψ₀ z))) K L) (phaseTorusMeasure d) :=
    (continuous_tensorPower_randomPhaseVec ψ₀ k K L).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt (z : d → sphere (0 : ℂ) 1) :
      (((scroogeOverlap A (randomPhaseVec ψ₀ z)) ^ k : ℝ) : ℂ) =
        (tensorPower k A * tensorPower k (pureStateProjector (randomPhaseVec ψ₀ z))).trace := by
    have hdot : dotProduct (star (randomPhaseVec ψ₀ z)) (A.mulVec (randomPhaseVec ψ₀ z)) =
        (A * pureStateProjector (randomPhaseVec ψ₀ z)).trace := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, pureStateProjector_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : (scroogeOverlap A (randomPhaseVec ψ₀ z) : ℂ) =
        (A * pureStateProjector (randomPhaseVec ψ₀ z)).trace := by
      rw [scroogeOverlap_eq_re_trace_mul]
      exact Complex.ext rfl (by
        simpa [hdot] using
          (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (randomPhaseVec ψ₀ z))).2)
    rw [Complex.ofReal_pow, h1, ← trace_tensorPower, ← tensorPower_mul]
  have hint_eq : ∫ z, (scroogeOverlap A (randomPhaseVec ψ₀ z)) ^ k ∂phaseTorusMeasure d =
      (tensorPower k A * randomPhaseMoment ψ₀ k).trace.re := by
    have hint_tr : Integrable (fun z : d → sphere (0 : ℂ) 1 ↦
        (tensorPower k A * tensorPower k (pureStateProjector (randomPhaseVec ψ₀ z))).trace)
        (phaseTorusMeasure d) := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
        (hint J I).const_mul (tensorPower k A I J)
    rw [show ∫ z, (scroogeOverlap A (randomPhaseVec ψ₀ z)) ^ k ∂phaseTorusMeasure d =
        (∫ z, (tensorPower k A * tensorPower k (pureStateProjector (randomPhaseVec ψ₀ z))).trace
          ∂phaseTorusMeasure d).re by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_tr]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Complex.reCLM_apply, ← hpt z, Complex.ofReal_re])]
    congr 1; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦
      (hint J I).const_mul (tensorPower k A I J)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum _ fun J _ ↦ (hint J I).const_mul (tensorPower k A I J)]
    exact Finset.sum_congr rfl fun J _ ↦ by
      rw [integral_const_mul, randomPhaseMoment_def, ensembleMoment_apply]
  rw [hint_eq]
  have hnonneg := re_trace_mul_nonneg_of_posSemidef (posSemidef_tensorPower k hA)
    (randomPhaseMoment_le_sum_replicaPerm ψ₀ k)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hnonneg
  refine hnonneg.trans_eq ?_
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun π _ ↦ congrArg Complex.re ?_
  rw [show tensorPower k (sqrtDensity (diagonalEnsemble ψ₀)) * Matrix.replicaPerm (d := d) π *
      tensorPower k (sqrtDensity (diagonalEnsemble ψ₀)) =
      Matrix.replicaPerm (d := d) π * tensorPower k (diagonalEnsemble ψ₀) by
    rw [tensorPower_def, ← Matrix.commute_replicaPerm_kroneckerPower π _, ← tensorPower_def,
      Matrix.mul_assoc, tensorPower_mul, sqrtDensity_mul_self (posSemidef_diagonalEnsemble ψ₀)],
    Matrix.trace_mul_comm, Matrix.mul_assoc, tensorPower_mul]

/-- Bipartite projected-outcome `k`-th moment upper bound for the random-phase ensemble in any
energy eigenbasis `U : Matrix.unitaryGroup (dA × dB) ℂ`. -/
theorem integral_randomPhase_projOutcomeProb_pow_le {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ)
    (zB : dB) (k : ℕ) :
    ∫ z, projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ z)) zB ^ k ∂phaseTorusMeasure (dA × dB) ≤
      ∑ π : Equiv.Perm (Fin k),
        ((Matrix.replicaPerm (d := dA) π *
          tensorPower k (condMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) zB)).trace).re := by
  let P : Matrix (dA × dB) (dA × dB) ℂ :=
    Matrix.diagonal fun p : dA × dB ↦ if p.2 = zB then (1 : ℂ) else 0
  have hP : P.PosSemidef := Matrix.PosSemidef.diagonal fun p ↦ by
    by_cases h : p.2 = zB <;> simp [h]
  let A : Matrix (dA × dB) (dA × dB) ℂ := U.1ᴴ * P * U.1
  have hA : A.PosSemidef := by
    simpa only [A, Matrix.conjTranspose_conjTranspose] using hP.mul_mul_conjTranspose_same U.1ᴴ
  have hov (z : dA × dB → sphere (0 : ℂ) 1) :
      projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ z)) zB =
        scroogeOverlap A (randomPhaseVec ψ₀ z) := by
    rw [scroogeOverlap_eq_re_trace_mul, projOutcomeProb_def,
      show (A * pureStateProjector (randomPhaseVec ψ₀ z)).trace =
        (P * pureStateProjector (U.1.mulVec (randomPhaseVec ψ₀ z))).trace by
        rw [pureStateProjector_mulVec, show A * pureStateProjector (randomPhaseVec ψ₀ z) =
          U.1ᴴ * (P * (U.1 * pureStateProjector (randomPhaseVec ψ₀ z))) by
          simp only [A, Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
      Matrix.trace]
    simp only [P, Matrix.diag_apply, Matrix.diagonal_mul, pureStateProjector_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun iA _ ↦ ?_
    rw [Finset.sum_eq_single zB (fun b _ hb ↦ by simp [hb])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, one_mul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [hov]
  refine (integral_randomPhase_quadForm_pow_le hA ψ₀ k).trans_eq <|
    Finset.sum_congr rfl fun π _ ↦ congrArg Complex.re ?_
  set σ := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  have hconj : (Matrix.replicaPerm (d := dA × dB) π *
      tensorPower k (diagonalEnsemble ψ₀ * A)).trace =
      (Matrix.replicaPerm (d := dA × dB) π * tensorPower k (σ * P)).trace := by
    calc _ = (tensorPower k U.1 * (Matrix.replicaPerm (d := dA × dB) π *
              tensorPower k (diagonalEnsemble ψ₀ * A)) * tensorPower k U.1ᴴ).trace := by
            rw [Matrix.trace_mul_cycle, tensorPower_mul,
              show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2, tensorPower_one,
              Matrix.one_mul]
      _ = (Matrix.replicaPerm (d := dA × dB) π *
            tensorPower k (U.1 * (diagonalEnsemble ψ₀ * A) * U.1ᴴ)).trace := by
            rw [← tensorPower_mul k _ U.1ᴴ, ← tensorPower_mul k U.1, ← Matrix.mul_assoc,
              show tensorPower k U.1 * Matrix.replicaPerm (d := dA × dB) π =
                Matrix.replicaPerm (d := dA × dB) π * tensorPower k U.1 by
                rw [tensorPower_def, Matrix.commute_replicaPerm_kroneckerPower]]
            simp only [Matrix.mul_assoc]
      _ = _ := by
            congr 2; simp only [A, σ, Matrix.mul_assoc,
              show U.1 * U.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.mul_one]
  rw [hconj, tensorPower_def, tensorPower_def, Matrix.trace_replicaPerm_mul_piKronecker,
    Matrix.trace_replicaPerm_mul_piKronecker]
  let f : (Fin k → dA) → (Fin k → dA × dB) := fun IA r ↦ (IA r, zB)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun I _ hI ↦ by
      obtain ⟨r, hr⟩ : ∃ r : Fin k, (I r).2 ≠ zB := by
        by_contra hall; push Not at hall
        exact hI (Finset.mem_image.mpr ⟨fun r ↦ (I r).1, Finset.mem_univ _,
          funext fun r ↦ Prod.ext rfl (hall r).symm⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [P, Matrix.mul_diagonal, hr]),
    Finset.sum_image (fun _ _ _ _ h ↦ funext fun r ↦ congrArg Prod.fst (congrFun h r))]
  exact Finset.sum_congr rfl fun IA _ ↦ Finset.prod_congr rfl fun r _ ↦ by
    simp [f, P, Matrix.mul_diagonal, condMixedBlock_apply]

/-- Concrete two-level (`d = Fin 2`, `k = 2`) intended-domain non-vacuity witness for
`HasNoResonanceCondition`, `unifPhaseMoment`, and the uniform-phase `2`-design bound. -/
theorem uniformPhaseDesign_fin_two_witness :
    HasNoResonanceCondition (fun i : Fin 2 ↦ (i : ℝ)) 2 ∧
      unifPhaseMoment (Fin 2) 2 (fun r ↦ r) (fun r ↦ r) = (4 : ℂ)⁻¹ ∧
      traceDist (unifPhaseMoment (Fin 2) 2) (Matrix.haarStateMoment (Fin 2) 2) ≤ 1 := by
  refine ⟨fun I J ↦ ⟨fun hsum ↦ ?_, fun ⟨π, hπ⟩ ↦ ?_⟩, ?_, ?_⟩
  · have hval : (I 0 : ℕ) + (I 1 : ℕ) = (J 0 : ℕ) + (J 1 : ℕ) := by
      exact_mod_cast (by simpa [Fin.sum_univ_two] using hsum :
        ((I 0 : ℕ) : ℝ) + ((I 1 : ℕ) : ℝ) = ((J 0 : ℕ) : ℝ) + ((J 1 : ℕ) : ℝ))
    have hI0 := (I 0).2; have hI1 := (I 1).2; have hJ0 := (J 0).2; have hJ1 := (J 1).2
    by_cases h0 : I 0 = J 0
    · refine ⟨1, funext fun r ↦ ?_⟩; fin_cases r
      · exact h0
      · exact Fin.ext (by have := congrArg Fin.val h0; change (I 1 : ℕ) = (J 1 : ℕ); omega)
    · have hne : (I 0 : ℕ) ≠ (J 0 : ℕ) := fun h ↦ h0 (Fin.ext h)
      refine ⟨Equiv.swap 0 1, funext fun r ↦ ?_⟩; fin_cases r
      · exact Fin.ext (by change (I 1 : ℕ) = (J 0 : ℕ); omega)
      · exact Fin.ext (by change (I 0 : ℕ) = (J 1 : ℕ); omega)
  · rw [← hπ]; exact (Equiv.sum_comp π (fun r ↦ ((I r : ℕ) : ℝ))).symm
  · rw [unifPhaseMoment_apply]; simp [Fintype.card_fin]; norm_num
  · have h := traceDist_unifPhaseMoment_haarStateMoment_le (d := Fin 2) 2
    rw [Fintype.card_fin] at h; norm_num at h; exact h
end RandomPhaseLoewnerBound

end Papers.arxiv_2601_00266

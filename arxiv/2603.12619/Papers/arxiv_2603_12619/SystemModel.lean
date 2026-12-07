module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet M. Elbir, Abdulkadir Celik, Asmaa
   Abdallah, Ahmed M. Eltawil, "Boosting Spectral Efficiency via Spatial Path Index Modulation
   in RIS-Aided mMIMO", arXiv:2603.12619 (v1), https://arxiv.org/abs/2603.12619v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianLogDetExt
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# RIS-Aided SPIM Massive MIMO System Model

Formalization of Section II (*System Model*) and the received-signal covariance formulation
(Eq. 7) of Ahmet M. Elbir, Abdulkadir Celik, Asmaa Abdallah, and Ahmed M. Eltawil, *"Boosting
Spectral Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO"* (`arXiv:2603.12619v1`).

## Main declarations

- **SPIM pattern combinatorics**: `Papers.arxiv_2603_12619.spimBits`,
  `Papers.arxiv_2603_12619.spimPatternCount`,
  `Papers.arxiv_2603_12619.spimBits_eq_nat_log`,
  `Papers.arxiv_2603_12619.spimPatternCount_le_choose`,
  `Papers.arxiv_2603_12619.spimPatternCount_pos`,
  `Papers.arxiv_2603_12619.spimBits_self`,
  `Papers.arxiv_2603_12619.spimPatternCount_self`.
- **Analog and hybrid beamforming constraints**:
  `Papers.arxiv_2603_12619.HasConstantModulus`,
  `Papers.arxiv_2603_12619.HasHybridPower`,
  `Papers.arxiv_2603_12619.norm_sq_eq_card_cols_of_hasConstantModulus`,
  `Papers.arxiv_2603_12619.re_trace_conjTranspose_mul_eq_of_hasHybridPower`.
- **Transmit signal and stochastic covariance**:
  `Papers.arxiv_2603_12619.transmitSignal`,
  `Papers.arxiv_2603_12619.integral_transmitSignal_mul_conj_properComplexGaussian`,
  `Papers.arxiv_2603_12619.integral_sum_normSq_transmitSignal_eq_of_hasHybridPower`.
- **RIS discrete phase alphabet, unitary phase matrix, cascaded channel, and received signal**:
  `Papers.arxiv_2603_12619.risDiscretePhaseSet`,
  `Papers.arxiv_2603_12619.risPhaseVector`, `Papers.arxiv_2603_12619.risPhaseMatrix`,
  `Papers.arxiv_2603_12619.risPhaseMatrixComplex`,
  `Papers.arxiv_2603_12619.cascadedChannel`, `Papers.arxiv_2603_12619.receivedSignal`,
  `Papers.arxiv_2603_12619.receivedCov`, `Papers.arxiv_2603_12619.posDef_receivedCov`,
  `Papers.arxiv_2603_12619.isHermitian_receivedCov`,
  `Papers.arxiv_2603_12619.re_det_pos_receivedCov`,
  `Papers.arxiv_2603_12619.integral_receivedSignal_mul_conj_properComplexGaussian`.

## Source correspondence

Corresponds to `p141_SPIM_IRS_v3_TWC_revision.tex`
(`arXiv:2603.12619v1`):
- Section II, L284–296: `spimBits`, `spimPatternCount`, `spimBits_self`, `spimPatternCount_self`.
- Section II, L303: `HasConstantModulus`, `HasHybridPower`.
- Section II, Eq. (1) (`L305`): `transmitSignal`.
- Section II, L308–313, Eq. (2): `risDiscretePhaseSet`,
  `risPhaseVector`, `risPhaseMatrix`, `cascadedChannel`.
- Section II, Eq. (3): `receivedSignal`.
- Section III-A, Eq. (7): `receivedCov`.

## Formalization Notes

None in Section II; the missing `N̄` exponent in Eq. (14) and later
sections are formalized and proved in `SingleUserSE.lean`, `ChannelAndBeamforming.lean`,
`MultiUserSPIM.lean`, and `ErrataWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2603_12619

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### 1. Spatial path index modulation combinatorics -/

/-- Number of spatial path index bits carried when selecting `L_S` paths out of `L` total paths:
`⌊log₂ (L.choose L_S)⌋₊`. -/
@[expose]
noncomputable def spimBits (L L_S : ℕ) : ℕ :=
  Nat.floor (Real.logb 2 (Nat.choose L L_S))

/-- Total number of SPIM spatial patterns `S = 2 ^ ⌊log₂ (L.choose L_S)⌋₊`. -/
@[expose]
noncomputable def spimPatternCount (L L_S : ℕ) : ℕ :=
  2 ^ spimBits L L_S

/-- Definitional expansion of `spimBits`. -/
theorem spimBits_def (L L_S : ℕ) :
    spimBits L L_S = Nat.floor (Real.logb 2 (Nat.choose L L_S)) :=
  rfl

/-- Definitional expansion of `spimPatternCount`. -/
theorem spimPatternCount_def (L L_S : ℕ) :
    spimPatternCount L L_S = 2 ^ spimBits L L_S :=
  rfl

/-- `spimBits L L_S` coincides with the natural-number base-`2` logarithm
`Nat.log 2 (L.choose L_S)`. -/
theorem spimBits_eq_nat_log (L L_S : ℕ) :
    spimBits L L_S = Nat.log 2 (Nat.choose L L_S) :=
  Real.natFloor_logb_natCast 2 (Nat.choose L L_S)

/-- Every spatial pattern count `spimPatternCount L L_S` is strictly positive. -/
theorem spimPatternCount_pos (L L_S : ℕ) : 0 < spimPatternCount L L_S := by
  rw [spimPatternCount_def]
  positivity

/-- When `L_S ≤ L`, the truncated power-of-two pattern count never exceeds `L.choose L_S`. -/
theorem spimPatternCount_le_choose {L L_S : ℕ} (h : L_S ≤ L) :
    spimPatternCount L L_S ≤ Nat.choose L L_S := by
  rw [spimPatternCount_def, spimBits_eq_nat_log]
  exact Nat.pow_log_le_self 2 (Nat.choose_pos h).ne'

/-- When `L_S = L`, zero index bits are conveyed (`spimBits L L = 0`). -/
@[simp]
theorem spimBits_self (L : ℕ) : spimBits L L = 0 := by
  rw [spimBits_eq_nat_log, Nat.choose_self, Nat.log_one_right]

/-- When `L_S = L`, SPIM reduces to a single transmission pattern (`spimPatternCount L L = 1`). -/
@[simp]
theorem spimPatternCount_self (L : ℕ) : spimPatternCount L L = 1 := by
  rw [spimPatternCount_def, spimBits_self, pow_zero]

/-- Concrete evaluation for `L = 8, L_S = 1`: `S = 8` patterns (`3` bits). -/
theorem spimPatternCount_eight_one : spimPatternCount 8 1 = 8 := by
  rw [spimPatternCount_def, spimBits_eq_nat_log]
  decide

/-- Concrete evaluation for `L = 8, L_S = 2`: `S = 16` patterns (`4` bits). -/
theorem spimPatternCount_eight_two : spimPatternCount 8 2 = 16 := by
  rw [spimPatternCount_def, spimBits_eq_nat_log]
  decide

/-! ### 2. Analog and hybrid beamformer constraints -/

/-- Constant-modulus constraint for an analog beamformer `A : Matrix (Fin N) (Fin N_RF) ℂ`:
`|A n r| = (√N)⁻¹` for every antenna `n` and RF chain `r`. -/
@[expose]
def HasConstantModulus {N N_RF : ℕ} (A : Matrix (Fin N) (Fin N_RF) ℂ) : Prop :=
  ∀ (n : Fin N) (r : Fin N_RF), ‖A n r‖ = (Real.sqrt N)⁻¹

/-- Definitional characterization of `HasConstantModulus`. -/
@[grind =]
theorem hasConstantModulus_iff {N N_RF : ℕ} (A : Matrix (Fin N) (Fin N_RF) ℂ) :
    HasConstantModulus A ↔ ∀ (n : Fin N) (r : Fin N_RF), ‖A n r‖ = (Real.sqrt N)⁻¹ :=
  Iff.rfl

/-- Total Frobenius power constraint for a hybrid beamformer
`F = A_i * B_i : Matrix (Fin N) (Fin N_S) ℂ`: `‖F‖_F² = N_S`. -/
@[expose]
def HasHybridPower {N N_S : ℕ} (F : Matrix (Fin N) (Fin N_S) ℂ) : Prop :=
  ‖F‖ ^ 2 = (N_S : ℝ)

/-- Definitional characterization of `HasHybridPower`. -/
@[simp, grind =]
theorem hasHybridPower_iff {N N_S : ℕ} (F : Matrix (Fin N) (Fin N_S) ℂ) :
    HasHybridPower F ↔ ‖F‖ ^ 2 = (N_S : ℝ) :=
  Iff.rfl

/-- Any `N × N_RF` analog beamformer satisfying the constant-modulus constraint
`|A_{n,r}| = (√N)⁻¹` with `N > 0` has squared Frobenius norm `‖A‖_F² = N_RF`. -/
theorem norm_sq_eq_card_cols_of_hasConstantModulus {N N_RF : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N_RF) ℂ} (hA : HasConstantModulus A) :
    ‖A‖ ^ 2 = (N_RF : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hterm : ∀ (n : Fin N) (r : Fin N_RF), Complex.normSq (A n r) = (N : ℝ)⁻¹ := by
    intro n r
    rw [Complex.normSq_eq_norm_sq, hA n r, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne]

/-- Under the hybrid power constraint `‖A * B‖_F² = N_S`, the Gram trace
`(Bᴴ * Aᴴ * A * B).trace.re` equals `N_S`. -/
theorem re_trace_conjTranspose_mul_eq_of_hasHybridPower {N N_RF N_S : ℕ}
    {A : Matrix (Fin N) (Fin N_RF) ℂ} {B : Matrix (Fin N_RF) (Fin N_S) ℂ}
    (hP : HasHybridPower (A * B)) :
    ((A * B)ᴴ * (A * B)).trace.re = (N_S : ℝ) := by
  rw [← RCLike.re_eq_complex_re, Matrix.re_trace_conjTranspose_mul_eq_norm_sq,
    (hasHybridPower_iff _).mp hP]

/-! ### 3. Transmit signal and stochastic covariance under `CN(0, I)` -/

/-- Transmitted hybrid precoded signal `x_i = (A * B) *ᵥ s` for a symbol vector
`s : Fin N_S → ℂ`. -/
@[expose]
def transmitSignal {N N_RF N_S : ℕ} (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Matrix (Fin N_RF) (Fin N_S) ℂ) (s : Fin N_S → ℂ) : Fin N → ℂ :=
  (A * B) *ᵥ s

/-- Definitional expansion of `transmitSignal`. -/
theorem transmitSignal_def {N N_RF N_S : ℕ} (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Matrix (Fin N_RF) (Fin N_S) ℂ) (s : Fin N_S → ℂ) :
    transmitSignal A B s = (A * B) *ᵥ s :=
  rfl

/-- Associative evaluation `transmitSignal A B s = A *ᵥ (B *ᵥ s)`. -/
theorem transmitSignal_eq_mulVec {N N_RF N_S : ℕ} (A : Matrix (Fin N) (Fin N_RF) ℂ)
    (B : Matrix (Fin N_RF) (Fin N_S) ℂ) (s : Fin N_S → ℂ) :
    transmitSignal A B s = A *ᵥ (B *ᵥ s) := by
  rw [transmitSignal_def, Matrix.mulVec_mulVec]

/-- When `s ~ CN(0, c • I_{N_S})` (`0 ≤ c`) under
`TauCeti.Probability.properComplexGaussianMeasure`, the transmitted signal `x = (A * B) *ᵥ s`
has exact second-moment covariance matrix `c • ((A * B) * (A * B)ᴴ)`. Setting `c = 1` gives
`E[x xᴴ] = A B Bᴴ Aᴴ`, and setting `c = N_S⁻¹` gives the normalized per-stream signal covariance
`(1 / N_S) A B Bᴴ Aᴴ`. -/
theorem integral_transmitSignal_mul_conj_properComplexGaussian {N N_RF N_S : ℕ}
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (B : Matrix (Fin N_RF) (Fin N_S) ℂ)
    {c : ℝ} (hc : 0 ≤ c) (k₁ k₂ : Fin N) :
    (∫ s : Fin N_S → ℂ, transmitSignal A B s k₁ * star (transmitSignal A B s k₂)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N_S → ℂ)
          ((c : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ)))) =
      ((c : ℂ) • ((A * B) * (A * B)ᴴ)) k₁ k₂ := by
  let F : Matrix (Fin N) (Fin N_S) ℂ := A * B
  let C : Matrix (Fin N_S) (Fin N_S) ℂ := (c : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
  let μ : Measure (Fin N_S → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C
  have hC_psd : C.PosSemidef := by
    have heq : C = c • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) := by
      dsimp only [C]
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul hc
  have hint : ∀ (j₁ j₂ : Fin N_S),
      Integrable (fun s : Fin N_S → ℂ ↦ s j₁ * star (s j₂)) μ := fun j₁ j₂ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 C j₁ j₂
  have hcov : ∀ (j₁ j₂ : Fin N_S),
      (∫ s : Fin N_S → ℂ, s j₁ * star (s j₂) ∂μ) = C j₁ j₂ := fun j₁ j₂ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC_psd j₁ j₂
  have hlin : (fun s : Fin N_S → ℂ ↦
      transmitSignal A B s k₁ * star (transmitSignal A B s k₂)) =
      fun s : Fin N_S → ℂ ↦
        ∑ j₁ : Fin N_S, ∑ j₂ : Fin N_S,
          (F k₁ j₁ * star (F k₂ j₂)) * (s j₁ * star (s j₂)) := by
    ext s
    simp only [transmitSignal_def, F, Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    ring
  rw [hlin, integral_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ (hint j₁ j₂).const_mul _]
  have hsum : (∑ j₁ : Fin N_S, ∫ s : Fin N_S → ℂ,
      ∑ j₂ : Fin N_S, (F k₁ j₁ * star (F k₂ j₂)) * (s j₁ * star (s j₂)) ∂μ) =
      ∑ j₁ : Fin N_S, ∑ j₂ : Fin N_S,
        (F k₁ j₁ * star (F k₂ j₂)) * C j₁ j₂ := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ (hint j₁ j₂).const_mul _]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [integral_const_mul, hcov j₁ j₂]
  rw [hsum]
  simp only [C, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (∑ j₁ : Fin N_S, F k₁ j₁ * star (F k₂ j₁) * (c : ℂ)) =
    (c : ℂ) * ∑ j₁ : Fin N_S, F k₁ j₁ * star (F k₂ j₁)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  ring

/-- Total average transmit power under `s ~ CN(0, I_{N_S})` equals `N_S` when
`HasHybridPower (A * B)`. -/
theorem integral_sum_normSq_transmitSignal_eq_of_hasHybridPower {N N_RF N_S : ℕ}
    {A : Matrix (Fin N) (Fin N_RF) ℂ} {B : Matrix (Fin N_RF) (Fin N_S) ℂ}
    (hP : HasHybridPower (A * B)) :
    (∫ s : Fin N_S → ℂ, ∑ k : Fin N, Complex.normSq (transmitSignal A B s k)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N_S → ℂ)
          (1 : Matrix (Fin N_S) (Fin N_S) ℂ))) = (N_S : ℝ) := by
  let μ : Measure (Fin N_S → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N_S → ℂ)
      (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
  let F : Matrix (Fin N) (Fin N_S) ℂ := A * B
  have h1 : (1 : Matrix (Fin N_S) (Fin N_S) ℂ) = ((1 : ℝ) : ℂ) • 1 := by simp
  have hint_prod : ∀ (j₁ j₂ : Fin N_S),
      Integrable (fun s : Fin N_S → ℂ ↦ s j₁ * star (s j₂)) μ := fun j₁ j₂ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 1 j₁ j₂
  have hint_comp : ∀ k : Fin N,
      Integrable (fun s : Fin N_S → ℂ ↦ Complex.normSq (transmitSignal A B s k)) μ := by
    intro k
    have hEq : (fun s : Fin N_S → ℂ ↦ (Complex.normSq (transmitSignal A B s k) : ℂ)) =
        fun s : Fin N_S → ℂ ↦ transmitSignal A B s k * star (transmitSignal A B s k) := by
      ext s
      exact Complex.normSq_eq_conj_mul_self.trans (mul_comm _ _)
    have hint_c : Integrable (fun s : Fin N_S → ℂ ↦
        ∑ j₁ : Fin N_S, ∑ j₂ : Fin N_S,
          (F k j₁ * star (F k j₂)) * (s j₁ * star (s j₂))) μ :=
      integrable_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ (hint_prod j₁ j₂).const_mul _
    have hint_mul : Integrable (fun s : Fin N_S → ℂ ↦
        transmitSignal A B s k * star (transmitSignal A B s k)) μ := by
      refine hint_c.congr (ae_of_all _ fun s ↦ ?_)
      simp only [transmitSignal_def, F, Matrix.mulVec, dotProduct, star_sum, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      ring
    have hre : (fun s : Fin N_S → ℂ ↦ Complex.normSq (transmitSignal A B s k)) =
        fun s : Fin N_S → ℂ ↦ (transmitSignal A B s k * star (transmitSignal A B s k)).re := by
      ext s
      have := congrArg Complex.re (congrFun hEq s)
      simpa using this
    rw [hre]
    exact hint_mul.re
  rw [integral_finsetSum _ fun k _ ↦ hint_comp k]
  have hdiag : ∀ k : Fin N,
      (∫ s : Fin N_S → ℂ, Complex.normSq (transmitSignal A B s k) ∂μ) =
        ((F * Fᴴ) k k).re := by
    intro k
    have hEq : (fun s : Fin N_S → ℂ ↦ Complex.normSq (transmitSignal A B s k)) =
        fun s : Fin N_S → ℂ ↦
          RCLike.re (transmitSignal A B s k * star (transmitSignal A B s k)) := by
      ext s
      have h := congrArg Complex.re
        (Complex.normSq_eq_conj_mul_self (z := transmitSignal A B s k))
      simpa [mul_comm] using h
    have hint_c : Integrable (fun s : Fin N_S → ℂ ↦
        ∑ j₁ : Fin N_S, ∑ j₂ : Fin N_S,
          (F k j₁ * star (F k j₂)) * (s j₁ * star (s j₂))) μ :=
      integrable_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ (hint_prod j₁ j₂).const_mul _
    have hint_mul : Integrable (fun s : Fin N_S → ℂ ↦
        transmitSignal A B s k * star (transmitSignal A B s k)) μ := by
      refine hint_c.congr (ae_of_all _ fun s ↦ ?_)
      simp only [transmitSignal_def, F, Matrix.mulVec, dotProduct, star_sum, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      ring
    have hcov := integral_transmitSignal_mul_conj_properComplexGaussian A B (c := 1)
      zero_le_one k k
    have hcov' :
        (∫ s : Fin N_S → ℂ, transmitSignal A B s k * star (transmitSignal A B s k) ∂μ) =
          (F * Fᴴ) k k := by
      simpa only [Complex.ofReal_one, one_smul, μ, F] using hcov
    have hEq' : (fun s : Fin N_S → ℂ ↦ Complex.normSq (transmitSignal A B s k)) =
        fun s : Fin N_S → ℂ ↦
          Complex.reCLM (transmitSignal A B s k * star (transmitSignal A B s k)) := by
      ext s
      have h := congrArg Complex.re
        (Complex.normSq_eq_conj_mul_self (z := transmitSignal A B s k))
      simpa [mul_comm, Complex.reCLM_apply] using h
    rw [hEq', Complex.reCLM.integral_comp_comm hint_mul, Complex.reCLM_apply, hcov']
  simp_rw [hdiag]
  change (∑ k : Fin N, ((F * Fᴴ) k k).re) = (N_S : ℝ)
  rw [← Complex.re_sum]
  change (F * Fᴴ).trace.re = (N_S : ℝ)
  rw [← RCLike.re_eq_complex_re, Matrix.re_trace_mul_conjTranspose_eq_norm_sq,
    (hasHybridPower_iff _).mp hP]

/-! ### 4. RIS discrete phases, cascaded channel, received signal, and covariance -/

/-- Set of discrete `Δ`-bit RIS phase shifts `{2π b / 2^Δ | b = 0, ..., 2^Δ - 1}`. -/
@[expose]
def risDiscretePhaseSet (Δ : ℕ) : Set ℝ :=
  { ψ : ℝ | ∃ b : Fin (2 ^ Δ), ψ = 2 * Real.pi * (b : ℝ) / (2 ^ Δ : ℝ) }

/-- The discrete RIS phase set is nonempty for every resolution `Δ : ℕ`. -/
theorem risDiscretePhaseSet_nonempty (Δ : ℕ) : (risDiscretePhaseSet Δ).Nonempty :=
  ⟨0, ⟨⟨0, by positivity⟩, by simp⟩⟩

/-- Complex RIS reflection coefficient vector `ψ_vec m = exp (i * ψ m)` from real phase angles
`ψ`. -/
@[expose]
noncomputable def risPhaseVector {M : ℕ} (ψ : Fin M → ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (Complex.I * (ψ m : ℂ))

/-- Entrywise evaluation of `risPhaseVector`. -/
@[simp, grind =]
theorem risPhaseVector_apply {M : ℕ} (ψ : Fin M → ℝ) (m : Fin M) :
    risPhaseVector ψ m = Complex.exp (Complex.I * (ψ m : ℂ)) :=
  rfl

/-- Every entry of `risPhaseVector ψ` lies on the unit circle. -/
theorem norm_risPhaseVector {M : ℕ} (ψ : Fin M → ℝ) (m : Fin M) :
    ‖risPhaseVector ψ m‖ = 1 := by
  rw [risPhaseVector_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (ψ m)

/-- Diagonal RIS phase-shift matrix `Ψ = diag(v) : Matrix (Fin M) (Fin M) ℂ` from any complex
reflection vector `v : Fin M → ℂ`. -/
@[expose]
def risPhaseMatrixComplex {M : ℕ} (v : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal v

/-- Definitional expansion of `risPhaseMatrixComplex`. -/
theorem risPhaseMatrixComplex_def {M : ℕ} (v : Fin M → ℂ) :
    risPhaseMatrixComplex v = Matrix.diagonal v :=
  rfl

/-- Diagonal RIS phase-shift matrix `Ψ = diag(exp (i * ψ)) : Matrix (Fin M) (Fin M) ℂ` from real
phase shifts `ψ : Fin M → ℝ`. -/
@[expose]
noncomputable def risPhaseMatrix {M : ℕ} (ψ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  risPhaseMatrixComplex (risPhaseVector ψ)

/-- Definitional expansion of `risPhaseMatrix`. -/
theorem risPhaseMatrix_def {M : ℕ} (ψ : Fin M → ℝ) :
    risPhaseMatrix ψ = Matrix.diagonal (risPhaseVector ψ) :=
  rfl

/-- Unitarity (`Ψᴴ * Ψ = 1`) for any diagonal phase matrix with unit-modulus entries. -/
theorem risPhaseMatrixComplex_conjTranspose_mul_self {M : ℕ} {v : Fin M → ℂ}
    (hv : ∀ m, ‖v m‖ = 1) :
    (risPhaseMatrixComplex v)ᴴ * risPhaseMatrixComplex v = 1 := by
  rw [risPhaseMatrixComplex_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext m
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', hv m, Complex.ofReal_one, one_pow]

/-- Unitarity (`Ψ * Ψᴴ = 1`) for any diagonal phase matrix with unit-modulus entries. -/
theorem risPhaseMatrixComplex_mul_conjTranspose {M : ℕ} {v : Fin M → ℂ}
    (hv : ∀ m, ‖v m‖ = 1) :
    risPhaseMatrixComplex v * (risPhaseMatrixComplex v)ᴴ = 1 := by
  rw [risPhaseMatrixComplex_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext m
  rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj', hv m, Complex.ofReal_one, one_pow]

/-- Membership of `risPhaseMatrixComplex v` in `Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem risPhaseMatrixComplex_mem_unitaryGroup {M : ℕ} {v : Fin M → ℂ}
    (hv : ∀ m, ‖v m‖ = 1) :
    risPhaseMatrixComplex v ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact risPhaseMatrixComplex_mul_conjTranspose hv

/-- Membership of `risPhaseMatrix ψ` in `Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem risPhaseMatrix_mem_unitaryGroup {M : ℕ} (ψ : Fin M → ℝ) :
    risPhaseMatrix ψ ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  risPhaseMatrixComplex_mem_unitaryGroup (norm_risPhaseVector ψ)

/-- `Ψᴴ * Ψ = 1` for `risPhaseMatrix ψ`. -/
@[simp]
theorem risPhaseMatrix_conjTranspose_mul_self {M : ℕ} (ψ : Fin M → ℝ) :
    (risPhaseMatrix ψ)ᴴ * risPhaseMatrix ψ = 1 :=
  risPhaseMatrixComplex_conjTranspose_mul_self (norm_risPhaseVector ψ)

/-- `Ψ * Ψᴴ = 1` for `risPhaseMatrix ψ`. -/
@[simp]
theorem risPhaseMatrix_mul_conjTranspose {M : ℕ} (ψ : Fin M → ℝ) :
    risPhaseMatrix ψ * (risPhaseMatrix ψ)ᴴ = 1 :=
  risPhaseMatrixComplex_mul_conjTranspose (norm_risPhaseVector ψ)

/-- Cascaded BS–RIS–user downlink channel `H = H_RU * Ψ * H_BR`. -/
@[expose]
def cascadedChannel {M N NBar : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (Ψ : Matrix (Fin M) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin NBar) (Fin N) ℂ :=
  H_RU * Ψ * H_BR

/-- Definitional expansion of `cascadedChannel`. -/
theorem cascadedChannel_def {M N NBar : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (Ψ : Matrix (Fin M) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ) :
    cascadedChannel H_RU Ψ H_BR = H_RU * Ψ * H_BR :=
  rfl

/-- Received signal vector `y_i = H * A_i * B_i * s + n` at the user. -/
@[expose]
def receivedSignal {NBar N N_RF N_S : ℕ} (H : Matrix (Fin NBar) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (B : Matrix (Fin N_RF) (Fin N_S) ℂ)
    (s : Fin N_S → ℂ) (n : Fin NBar → ℂ) : Fin NBar → ℂ :=
  H *ᵥ transmitSignal A B s + n

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def {NBar N N_RF N_S : ℕ} (H : Matrix (Fin NBar) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (B : Matrix (Fin N_RF) (Fin N_S) ℂ)
    (s : Fin N_S → ℂ) (n : Fin NBar → ℂ) :
    receivedSignal H A B s n = H *ᵥ transmitSignal A B s + n :=
  rfl

/-- Matrix-product expansion `receivedSignal H A B s n = (H * (A * B)) *ᵥ s + n`. -/
theorem receivedSignal_eq_mulVec_add {NBar N N_RF N_S : ℕ} (H : Matrix (Fin NBar) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (B : Matrix (Fin N_RF) (Fin N_S) ℂ)
    (s : Fin N_S → ℂ) (n : Fin NBar → ℂ) :
    receivedSignal H A B s n = (H * (A * B)) *ᵥ s + n := by
  rw [receivedSignal_def, transmitSignal_def, Matrix.mulVec_mulVec]

/-- Received signal covariance matrix `M_i = σ_n² I_{N̄} + (1 / N_S) H F_i F_iᴴ Hᴴ`. -/
@[expose]
noncomputable def receivedCov {NBar N N_S : ℕ} (σSq : ℝ) (H : Matrix (Fin NBar) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N_S) ℂ) : Matrix (Fin NBar) (Fin NBar) ℂ :=
  (σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ) +
    (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F * Fᴴ * Hᴴ)

/-- Definitional expansion of `receivedCov`. -/
theorem receivedCov_def {NBar N N_S : ℕ} (σSq : ℝ) (H : Matrix (Fin NBar) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N_S) ℂ) :
    receivedCov σSq H F = (σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ) +
      (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F * Fᴴ * Hᴴ) :=
  rfl

/-- For `σ_n² > 0`, `receivedCov σSq H F` is positive definite. -/
theorem posDef_receivedCov {NBar N N_S : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (H : Matrix (Fin NBar) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N_S) ℂ) :
    (receivedCov σSq H F).PosDef := by
  rw [receivedCov_def]
  let X : Matrix (Fin NBar) (Fin N_S) ℂ := ((Real.sqrt (N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F)
  have hXX : X * Xᴴ = (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (H * F * Fᴴ * Hᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hXX]
  exact Matrix.posDef_real_smul_one_add_mul_conjTranspose hσ X

/-- For `σ_n² > 0`, `receivedCov σSq H F` is Hermitian. -/
theorem isHermitian_receivedCov {NBar N N_S : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (H : Matrix (Fin NBar) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N_S) ℂ) :
    (receivedCov σSq H F).IsHermitian :=
  (posDef_receivedCov hσ H F).isHermitian

/-- For `σ_n² > 0`, `(receivedCov σSq H F).det.re > 0`. -/
theorem re_det_pos_receivedCov {NBar N N_S : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (H : Matrix (Fin NBar) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N_S) ℂ) :
    0 < (receivedCov σSq H F).det.re :=
  Matrix.re_det_pos_of_posDef (posDef_receivedCov hσ H F)

/-- Exact second-moment covariance identity: when `s ~ CN(0, (1 / N_S) I_{N_S})` and
`n ~ CN(0, σ_n² I_{N̄})` are independent (`μ_s.prod μ_n`), the covariance `E[y yᴴ]` of
`y = H (A * B) s + n` equals `receivedCov σSq H (A * B)`. -/
theorem integral_receivedSignal_mul_conj_properComplexGaussian {NBar N N_RF N_S : ℕ}
    {σSq : ℝ} (hσ : 0 ≤ σSq) (H : Matrix (Fin NBar) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N_RF) ℂ) (B : Matrix (Fin N_RF) (Fin N_S) ℂ)
    (k₁ k₂ : Fin NBar) :
    let μs : Measure (Fin N_S → ℂ) :=
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N_S → ℂ)
        ((((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ))
    let μn : Measure (Fin NBar → ℂ) :=
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin NBar → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ))
    (∫ p : (Fin N_S → ℂ) × (Fin NBar → ℂ),
        receivedSignal H A B p.1 p.2 k₁ * star (receivedSignal H A B p.1 p.2 k₂)
          ∂(μs.prod μn)) =
      receivedCov σSq H (A * B) k₁ k₂ := by
  intro μs μn
  let F : Matrix (Fin N) (Fin N_S) ℂ := A * B
  let G : Matrix (Fin NBar) (Fin N_S) ℂ := H * F
  let Cs : Matrix (Fin N_S) (Fin N_S) ℂ :=
    (((N_S : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
  let Cn : Matrix (Fin NBar) (Fin NBar) ℂ :=
    (σSq : ℂ) • (1 : Matrix (Fin NBar) (Fin NBar) ℂ)
  have hCs_psd : Cs.PosSemidef := by
    have heq : Cs = (N_S : ℝ)⁻¹ • (1 : Matrix (Fin N_S) (Fin N_S) ℂ) := by
      dsimp only [Cs]
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul (by positivity)
  have hCn_psd : Cn.PosSemidef := by
    have heq : Cn = σSq • (1 : Matrix (Fin NBar) (Fin NBar) ℂ) := by
      dsimp only [Cn]
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul hσ
  have hints_s : ∀ j, Integrable (fun s : Fin N_S → ℂ ↦ s j) μs := fun j ↦
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 Cs j 1
      (by simp)).integrable le_rfl
  have hints_n : ∀ i, Integrable (fun n : Fin NBar → ℂ ↦ n i) μn := fun i ↦
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 Cn i 1
      (by simp)).integrable le_rfl
  have hint_s_prod : ∀ (j₁ j₂ : Fin N_S),
      Integrable (fun s : Fin N_S → ℂ ↦ s j₁ * star (s j₂)) μs := fun j₁ j₂ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 Cs j₁ j₂
  have hint_Gs : ∀ k, Integrable (fun s : Fin N_S → ℂ ↦ (G *ᵥ s) k) μs := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum _ fun j _ ↦ (hints_s j).const_mul (G k j)
  have hint_Gs_prod : ∀ (k₁ k₂ : Fin NBar),
      Integrable (fun s : Fin N_S → ℂ ↦ (G *ᵥ s) k₁ * star ((G *ᵥ s) k₂)) μs := by
    intro k₁ k₂
    have hEq : (fun s : Fin N_S → ℂ ↦ (G *ᵥ s) k₁ * star ((G *ᵥ s) k₂)) =
        fun s : Fin N_S → ℂ ↦
          ∑ j₁ : Fin N_S, ∑ j₂ : Fin N_S,
            (G k₁ j₁ * star (G k₂ j₂)) * (s j₁ * star (s j₂)) := by
      ext s
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      ring
    rw [hEq]
    exact integrable_finsetSum _ fun j₁ _ ↦
      integrable_finsetSum _ fun j₂ _ ↦ (hint_s_prod j₁ j₂).const_mul _
  have hint_n_prod : ∀ (k₁ k₂ : Fin NBar),
      Integrable (fun n : Fin NBar → ℂ ↦ n k₁ * star (n k₂)) μn := fun k₁ k₂ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 Cn k₁ k₂
  have hmean_n : ∀ i, (∫ n : Fin NBar → ℂ, n i ∂μn) = 0 := by
    intro i
    have h := (MeasureTheory.eval_integral (f := fun n : Fin NBar → ℂ ↦ n)
      hints_n i).symm
    rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure] at h
    exact h
  have hmean_Gs : ∀ k, (∫ s : Fin N_S → ℂ, (G *ᵥ s) k ∂μs) = 0 := by
    intro k
    have hmean_s : ∀ j, (∫ s : Fin N_S → ℂ, s j ∂μs) = 0 := by
      intro j
      have h := (MeasureTheory.eval_integral (f := fun s : Fin N_S → ℂ ↦ s)
        hints_s j).symm
      rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure] at h
      exact h
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun j _ ↦ (hints_s j).const_mul (G k j)]
    simp_rw [integral_const_mul, hmean_s, mul_zero, Finset.sum_const_zero]
  have hint_conj_n : ∀ k, Integrable (fun n : Fin NBar → ℂ ↦ star (n k)) μn := fun k ↦
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hints_n k)).congr
      (ae_of_all _ fun n ↦ by simp [RCLike.star_def])
  have hint_conj_Gs : ∀ k, Integrable (fun s : Fin N_S → ℂ ↦ star ((G *ᵥ s) k)) μs := fun k ↦
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint_Gs k)).congr
      (ae_of_all _ fun s ↦ by simp [RCLike.star_def])
  have h1 : Integrable (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      (G *ᵥ p.1) k₁ * star ((G *ᵥ p.1) k₂)) (μs.prod μn) :=
    (hint_Gs_prod k₁ k₂).comp_fst μn
  have h2 : Integrable (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      (G *ᵥ p.1) k₁ * star (p.2 k₂)) (μs.prod μn) :=
    (hint_Gs k₁).mul_prod (hint_conj_n k₂)
  have h3 : Integrable (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      p.2 k₁ * star ((G *ᵥ p.1) k₂)) (μs.prod μn) := by
    have hEq : (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
        p.2 k₁ * star ((G *ᵥ p.1) k₂)) =
        fun p ↦ star ((G *ᵥ p.1) k₂) * p.2 k₁ := by
      ext p; ring
    rw [hEq]
    exact (hint_conj_Gs k₂).mul_prod (hints_n k₁)
  have h4 : Integrable (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      p.2 k₁ * star (p.2 k₂)) (μs.prod μn) :=
    (hint_n_prod k₁ k₂).comp_snd μs
  have h12 : Integrable (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      (G *ᵥ p.1) k₁ * star ((G *ᵥ p.1) k₂) + (G *ᵥ p.1) k₁ * star (p.2 k₂)) (μs.prod μn) :=
    h1.add h2
  have h34 : Integrable (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      p.2 k₁ * star ((G *ᵥ p.1) k₂) + p.2 k₁ * star (p.2 k₂)) (μs.prod μn) :=
    h3.add h4
  have hexpand : (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
      receivedSignal H A B p.1 p.2 k₁ * star (receivedSignal H A B p.1 p.2 k₂)) =
      fun p ↦ ((G *ᵥ p.1) k₁ * star ((G *ᵥ p.1) k₂) + (G *ᵥ p.1) k₁ * star (p.2 k₂)) +
        (p.2 k₁ * star ((G *ᵥ p.1) k₂) + p.2 k₁ * star (p.2 k₂)) := by
    ext p
    simp only [receivedSignal_eq_mulVec_add, G, F, Pi.add_apply, star_add]
    ring
  rw [hexpand, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4]
  have hI1 : (∫ p : (Fin N_S → ℂ) × (Fin NBar → ℂ),
      (G *ᵥ p.1) k₁ * star ((G *ᵥ p.1) k₂) ∂μs.prod μn) =
      (((N_S : ℝ)⁻¹ : ℂ) • (H * F * Fᴴ * Hᴴ)) k₁ k₂ := by
    rw [MeasureTheory.integral_prod _ h1]
    dsimp only
    simp_rw [integral_const, probReal_univ, one_smul]
    have htr := integral_transmitSignal_mul_conj_properComplexGaussian (H * A) B
      (c := (N_S : ℝ)⁻¹) (by positivity) k₁ k₂
    have hHA : (H * A) * B = G := by simp [G, F, Matrix.mul_assoc]
    have hEq_sig : ∀ s : Fin N_S → ℂ,
        transmitSignal (H * A) B s = G *ᵥ s := fun s ↦ by
      rw [transmitSignal_def, hHA]
    simp_rw [hEq_sig] at htr
    rw [htr, hHA]
    simp only [G, F, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hI2 : (∫ p : (Fin N_S → ℂ) × (Fin NBar → ℂ),
      (G *ᵥ p.1) k₁ * star (p.2 k₂) ∂μs.prod μn) = 0 := by
    rw [MeasureTheory.integral_prod_mul (μ := μs) (ν := μn)
      (fun s ↦ (G *ᵥ s) k₁) (fun n ↦ star (n k₂)), hmean_Gs k₁, zero_mul]
  have hI3 : (∫ p : (Fin N_S → ℂ) × (Fin NBar → ℂ),
      p.2 k₁ * star ((G *ᵥ p.1) k₂) ∂μs.prod μn) = 0 := by
    have hEq : (fun p : (Fin N_S → ℂ) × (Fin NBar → ℂ) ↦
        p.2 k₁ * star ((G *ᵥ p.1) k₂)) =
        fun p ↦ star ((G *ᵥ p.1) k₂) * p.2 k₁ := by
      ext p; ring
    rw [hEq, MeasureTheory.integral_prod_mul (μ := μs) (ν := μn)
      (fun s ↦ star ((G *ᵥ s) k₂)) (fun n ↦ n k₁), hmean_n k₁, mul_zero]
  have hI4 : (∫ p : (Fin N_S → ℂ) × (Fin NBar → ℂ),
      p.2 k₁ * star (p.2 k₂) ∂μs.prod μn) = Cn k₁ k₂ := by
    rw [MeasureTheory.integral_prod_symm _ h4]
    dsimp only
    simp_rw [integral_const, probReal_univ, one_smul]
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hCn_psd k₁ k₂
  rw [hI1, hI2, hI3, hI4, add_zero, zero_add, add_comm]
  simp only [receivedCov_def, Cn, F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

end Papers.arxiv_2603_12619

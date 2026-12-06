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
public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Local Hamiltonians at Finite Temperatures and Thermal Scrooge Effective Dimension

Spectral moments of local Pauli-expanded Hamiltonians (including multi-qubit Pauli strings from
`Matrix.quditPauli`), Gaussian spectral density normalization, partition function, generalized
purities, self-consistency regime, Schatten `p`-norms, effective dimension `D_{A,eff}`, critical
inverse temperature `β_c`, exponential suppression below `β_c`, and exact consistency with
`Matrix.gibbsDensity`.

## Main declarations

- **Spectral moments & Pauli Hamiltonians**: `spectralMean`, `spectralVariance`,
  `spectralMean_eq_avg_eigenvalues`, `spectralVariance_eq_avg_eigenvalues`,
  `spectralVariance_nonneg`, `isHermitian_pauliSum`, `spectralMean_pauliSum`,
  `spectralVariance_pauliSum`, `spectralVariance_pauliSum_le_card`, `qubitPauliString`,
  `isHermitian_qubitPauliString`, `trace_qubitPauliString`, `trace_qubitPauliString_mul`,
  `qubitPauliHamiltonian_spectral_moments`.
- **Gaussian spectrum & purities**: `gaussianSpectralDensity`, `integral_gaussianSpectralDensity`,
  `gaussianPartitionFn`, `mul_integral_gaussianSpectralDensity_mul_exp`, `gaussianGenPurity`,
  `gaussianPartitionFn_div_rpow`, `gaussianPartitionFn_div_pow`, `gaussianGenPurity_le_one_iff`,
  `gaussianGenPurity_qubits_le_one_iff`.
- **Schatten norms, `D_{A,eff}` & `β_c`**: `gaussianSchattenNorm`, `gaussianSchattenNorm_eq`,
  `gaussianSchattenNorm_two`, `gaussianSchattenNorm_four`, `gaussianSchattenNorm_four_div_two`,
  `gaussianSchattenNorm_four_div_two_qubits`, `gaussianEffDim4`, `gaussianEffDim4_eq`,
  `gaussianEffDim4_zero`, `criticalInvTemp`, `sq_criticalInvTemp_mul_sq`,
  `le_criticalInvTemp_of_sq_le`, `le_criticalInvTemp_of_linear_variance`,
  `sq_criticalInvTemp_mul_sq_le_self_consistency`, `gaussianGenPurity_criticalInvTemp_four_le_one`,
  `gaussianSchattenNorm_four_div_two_lt_one`, `gaussianSchattenNorm_four_div_two_le_exp`.
- **Gibbs-state consistency & witness**: `re_trace_gibbsDensity_pow`, `gibbsDensity_inv_zero`,
  `schattenNorm_inv_card_smul_one`, `schattenNorm_gibbsDensity_inv_zero`,
  `schattenNorm_two_gibbsDensity_inv_zero`, `schattenNorm_four_gibbsDensity_inv_zero`,
  `effDim4_gibbsDensity_inv_zero`, `effDim4_gibbsDensity_inv_zero_eq_gaussian`,
  `exists_twoQubit_pauliHamiltonian_gibbs_witness`.

## Source correspondence

`main_v8.tex` (`arXiv:2601.00266v3`):
- Section III.C.1 (lines 563–580, Eq. (21)):
  `qubitPauliHamiltonian_spectral_moments`, `gaussianSchattenNorm_eq`, `gaussianEffDim4_eq`,
  `le_criticalInvTemp_of_linear_variance`.
- Appendix E.1 (lines 2333–2404): l.2337–2344 (`gaussianEffDim4`,
  `re_trace_gibbsDensity_pow`, `gibbsDensity_inv_zero`, `effDim4_gibbsDensity_inv_zero`);
  l.2348–2366 (`gaussianSpectralDensity`, `integral_gaussianSpectralDensity`,
  `spectralMean`, `spectralVariance`, `gaussianPartitionFn`,
  `mul_integral_gaussianSpectralDensity_mul_exp`); l.2371–2373 (`gaussianGenPurity`,
  `gaussianPartitionFn_div_rpow`, `gaussianPartitionFn_div_pow`, `gaussianGenPurity_le_one_iff`);
  l.2377–2386 (`isHermitian_pauliSum`, `spectralMean_pauliSum`, `spectralVariance_pauliSum`,
  `spectralVariance_pauliSum_le_card`, `qubitPauliString`); l.2389–2403
  (`gaussianSchattenNorm_two`, `gaussianSchattenNorm_four`, `gaussianSchattenNorm_four_div_two`,
  `criticalInvTemp`, `le_criticalInvTemp_of_sq_le`, `le_criticalInvTemp_of_linear_variance`,
  `sq_criticalInvTemp_mul_sq_le_self_consistency`, `gaussianSchattenNorm_four_div_two_lt_one`,
  `gaussianSchattenNorm_four_div_two_le_exp`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### Section 1: Spectral Moments of a Local Pauli-Expanded Hamiltonian -/

section SpectralMoments
variable {d : Type*} [Fintype d]

/-- The spectral mean `μ = Re(Tr H) / card d` of a square complex matrix `H`. -/
def spectralMean (H : Matrix d d ℂ) : ℝ := H.trace.re / (Fintype.card d : ℝ)
theorem spectralMean_def (H : Matrix d d ℂ) :
    spectralMean H = H.trace.re / (Fintype.card d : ℝ) := by rfl

/-- The spectral variance `Δ² = Re(Tr H²) / card d - μ²` of a square complex matrix `H`. -/
def spectralVariance (H : Matrix d d ℂ) : ℝ :=
  (H * H).trace.re / (Fintype.card d : ℝ) - spectralMean H ^ 2
theorem spectralVariance_def (H : Matrix d d ℂ) :
    spectralVariance H = (H * H).trace.re / (Fintype.card d : ℝ) - spectralMean H ^ 2 := by rfl

/-- For a Hermitian matrix `H`, `spectralMean H` equals the uniform average of its eigenvalues. -/
theorem spectralMean_eq_avg_eigenvalues [DecidableEq d] {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    spectralMean H = (∑ i : d, hH.eigenvalues i) / (Fintype.card d : ℝ) := by
  rw [spectralMean_def, ← RCLike.re_to_complex, hH.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]

/-- For a Hermitian matrix `H`, `spectralVariance H` is the average squared eigenvalue minus `μ²`.
-/
theorem spectralVariance_eq_avg_eigenvalues [DecidableEq d] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) :
    spectralVariance H =
      (∑ i : d, hH.eigenvalues i ^ 2) / (Fintype.card d : ℝ) - spectralMean H ^ 2 := by
  rw [spectralVariance_def, ← sq, ← RCLike.re_to_complex,
    hH.trace_pow_eq_sum_eigenvalues_pow 2, map_sum]
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The spectral variance of any Hermitian matrix is nonnegative (by Cauchy–Schwarz). -/
theorem spectralVariance_nonneg {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    0 ≤ spectralVariance H := by
  classical
  rcases isEmpty_or_nonempty d with hEmpty | hNe
  · simp [spectralVariance_def, spectralMean_def]
  · have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
    rw [spectralVariance_eq_avg_eigenvalues hH, spectralMean_eq_avg_eigenvalues hH, sub_nonneg,
      div_pow, div_le_div_iff₀ (sq_pos_of_pos hD) hD]
    have hcs : (∑ i : d, hH.eigenvalues i) ^ 2 ≤
        (Fintype.card d : ℝ) * ∑ i : d, hH.eigenvalues i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset d)
        (fun _ ↦ (1 : ℝ)) hH.eigenvalues
    nlinarith

end SpectralMoments

section PauliExpansion

/-- Any real linear combination of Hermitian operators is Hermitian. -/
theorem isHermitian_pauliSum {ι d : Type*} [Fintype ι] {P : ι → Matrix d d ℂ}
    (hHerm : ∀ m, (P m).IsHermitian) (c : ι → ℝ) :
    (∑ m : ι, (c m : ℂ) • P m).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hHerm m).eq]

variable {ι d : Type*} [Fintype ι] [Fintype d]

/-- Any real linear combination of traceless operators has vanishing spectral mean. -/
theorem spectralMean_pauliSum {P : ι → Matrix d d ℂ} (hTr : ∀ m, (P m).trace = 0) (c : ι → ℝ) :
    spectralMean (∑ m : ι, (c m : ℂ) • P m) = 0 := by
  rw [spectralMean_def, Matrix.trace_sum]; simp [Matrix.trace_smul, hTr]

/-- For traceless operators with `Tr(P_m P_n) = δ_{m, n} card d` on a nonempty Hilbert space,
the spectral variance of `∑ m, c_m P_m` equals `∑ m, c_m ^ 2`. -/
theorem spectralVariance_pauliSum [DecidableEq ι] [Nonempty d] {P : ι → Matrix d d ℂ}
    (hTr : ∀ m, (P m).trace = 0)
    (hOrtho : ∀ m n, (P m * P n).trace = if m = n then (Fintype.card d : ℂ) else 0)
    (c : ι → ℝ) :
    spectralVariance (∑ m : ι, (c m : ℂ) • P m) = ∑ m : ι, c m ^ 2 := by
  have hD : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spectralVariance_def, spectralMean_pauliSum hTr c, zero_pow two_ne_zero, sub_zero]
  have htr : ((∑ m : ι, (c m : ℂ) • P m) * ∑ n : ι, (c n : ℂ) • P n).trace =
      ((∑ m : ι, c m ^ 2 : ℝ) : ℂ) * (Fintype.card d : ℂ) := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hinner (m : ι) :
        (((c m : ℂ) • P m) * ∑ n : ι, (c n : ℂ) • P n).trace =
          ((c m ^ 2 : ℝ) : ℂ) * (Fintype.card d : ℂ) := by
      rw [Finset.mul_sum, Matrix.trace_sum]
      simp only [smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, hOrtho]
      rw [Finset.sum_eq_single m]
      · simp [sq]
      · intro n _ hnm; simp [hnm.symm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hinner, ← Finset.sum_mul, Complex.ofReal_sum]
  rw [htr, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_div_cancel_right₀ _ hD]

/-- If `|c_m| ≤ 1` for all `m`, then the spectral variance of `∑ m, c_m P_m` is at most `card ι`. -/
theorem spectralVariance_pauliSum_le_card [DecidableEq ι] [Nonempty d] {P : ι → Matrix d d ℂ}
    (hTr : ∀ m, (P m).trace = 0)
    (hOrtho : ∀ m n, (P m * P n).trace = if m = n then (Fintype.card d : ℂ) else 0)
    {c : ι → ℝ} (hc : ∀ m, |c m| ≤ 1) :
    spectralVariance (∑ m : ι, (c m : ℂ) • P m) ≤ (Fintype.card ι : ℝ) := by
  rw [spectralVariance_pauliSum hTr hOrtho c]
  calc ∑ m : ι, c m ^ 2 ≤ ∑ _m : ι, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hc m)
    _ = (Fintype.card ι : ℝ) := by simp

end PauliExpansion

section QubitPauliOperators

private lemma trace_zmod2_self (x : ZMod 2) : Algebra.trace (ZMod 2) (ZMod 2) x = x := by
  rw [Algebra.trace_eq_matrix_trace (Module.Basis.singleton Unit (ZMod 2))]
  simp [Matrix.trace, Algebra.leftMulMatrix_apply]

private lemma isTraceDualBasis_singleton_zmod2 :
    @FiniteField.IsTraceDualBasis 2 ⟨Nat.prime_two⟩ (ZMod 2) Unit _ _ _
      (Module.Basis.singleton Unit (ZMod 2)) (Module.Basis.singleton Unit (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [FiniteField.isTraceDualBasis_def]; intro i j; cases i; cases j; simp

/-- Hermitian multi-qubit Pauli string `⨂_{j ∈ J} σ_{a_j, b_j}` built from `Matrix.quditPauli` at
`p = 2` with phase factor `i^{∑_j (a_j b_j).val}`. -/
def qubitPauliString {J : Type*} [Fintype J] (a b : J → ZMod 2) :
    Matrix (J → Unit → ZMod 2) (J → Unit → ZMod 2) ℂ :=
  (Matrix.quditHalfPhase 2 ^ (∑ j : J, (a j * b j).val)) •
    @Matrix.quditPauli 2 ⟨Nat.prime_two⟩ (ZMod 2) Unit J _ _ _ _
      (Module.Basis.singleton Unit (ZMod 2)) (Module.Basis.singleton Unit (ZMod 2)) a b
theorem qubitPauliString_def {J : Type*} [Fintype J] (a b : J → ZMod 2) :
    qubitPauliString a b =
      (Matrix.quditHalfPhase 2 ^ (∑ j : J, (a j * b j).val)) •
        @Matrix.quditPauli 2 ⟨Nat.prime_two⟩ (ZMod 2) Unit J _ _ _ _
          (Module.Basis.singleton Unit (ZMod 2)) (Module.Basis.singleton Unit (ZMod 2)) a b := by
  rfl

/-- Every multi-qubit Pauli string `qubitPauliString a b` is Hermitian. -/
theorem isHermitian_qubitPauliString {J : Type*} [Fintype J] (a b : J → ZMod 2) :
    (qubitPauliString a b).IsHermitian := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k : ℕ := ∑ j : J, (a j * b j).val
  have hk_symp : Matrix.quditSymplecticTrace 2 a b = (k : ZMod 2) := by
    rw [Matrix.quditSymplecticTrace_def]
    simp only [k, trace_zmod2_self, Nat.cast_sum, ZMod.natCast_zmod_val]
  have hneg (f : J → ZMod 2) : -f = f := funext fun j ↦
    neg_eq_of_add_eq_zero_right (by rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul])
  have h2k : Matrix.quditHalfPhase 2 ^ (2 * k) = WeylHeisenberg.rootOfUnity (k : ZMod 2) := by
    rw [pow_mul, Matrix.quditHalfPhase_sq 2, WeylHeisenberg.rootOfUnity_pow, mul_one]
  have hphase : star (Matrix.quditHalfPhase 2 ^ k) *
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace 2 a b) =
      Matrix.quditHalfPhase 2 ^ k := by
    rw [hk_symp, ← h2k, two_mul, pow_add, star_pow, ← mul_assoc, ← mul_pow,
      Matrix.star_quditHalfPhase_mul_self 2, one_pow, one_mul]
  rw [Matrix.IsHermitian, qubitPauliString_def, Matrix.conjTranspose_smul,
    Matrix.quditPauli_conjTranspose isTraceDualBasis_singleton_zmod2, smul_smul, hphase,
    hneg a, hneg b]

/-- Trace of a multi-qubit Pauli string: `card (J → Unit → ZMod 2)` at `(0, 0)` and `0` otherwise.
-/
theorem trace_qubitPauliString {J : Type*} [Fintype J] [DecidableEq J] (a b : J → ZMod 2) :
    (qubitPauliString a b).trace =
      if a = 0 ∧ b = 0 then (Fintype.card (J → Unit → ZMod 2) : ℂ) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [qubitPauliString_def, Matrix.trace_smul, Matrix.trace_quditPauli, smul_eq_mul]
  by_cases h : a = 0 ∧ b = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- Hilbert–Schmidt trace orthogonality of multi-qubit Pauli strings. -/
theorem trace_qubitPauliString_mul {J : Type*} [Fintype J] [DecidableEq J]
    (a b a' b' : J → ZMod 2) :
    (qubitPauliString a b * qubitPauliString a' b').trace =
      if a = a' ∧ b = b' then (Fintype.card (J → Unit → ZMod 2) : ℂ) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← (isHermitian_qubitPauliString a b).eq, qubitPauliString_def, qubitPauliString_def,
    Matrix.conjTranspose_smul, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_conjTranspose_quditPauli_mul isTraceDualBasis_singleton_zmod2]
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, star_pow, ← mul_pow, Matrix.star_quditHalfPhase_mul_self 2,
      one_pow, one_mul, Fintype.card_fun, Fintype.card_unique, pow_one, ZMod.card]
  · simp [h]

/-- Spectral moments of a multi-qubit Hamiltonian expanded over distinct non-identity Pauli
strings with real coefficients `|c_m| ≤ 1`. -/
theorem qubitPauliHamiltonian_spectral_moments {ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq J] {ab : ι → (J → ZMod 2) × (J → ZMod 2)} (hinj : Function.Injective ab)
    (hne : ∀ m, ab m ≠ (0, 0)) {c : ι → ℝ} (hc : ∀ m, |c m| ≤ 1) :
    let H := ∑ m : ι, (c m : ℂ) • qubitPauliString (ab m).1 (ab m).2
    H.IsHermitian ∧ spectralMean H = 0 ∧ spectralVariance H = ∑ m : ι, c m ^ 2 ∧
      spectralVariance H ≤ (Fintype.card ι : ℝ) := by
  classical
  have hHerm : ∀ m, (qubitPauliString (ab m).1 (ab m).2).IsHermitian :=
    fun m ↦ isHermitian_qubitPauliString (ab m).1 (ab m).2
  have hTr : ∀ m, (qubitPauliString (ab m).1 (ab m).2).trace = 0 := fun m ↦ by
    rw [trace_qubitPauliString]
    have hnot : ¬((ab m).1 = 0 ∧ (ab m).2 = 0) := fun ⟨h1, h2⟩ ↦ hne m (Prod.ext h1 h2)
    simp [hnot]
  have hOrtho : ∀ m n,
      (qubitPauliString (ab m).1 (ab m).2 * qubitPauliString (ab n).1 (ab n).2).trace =
        if m = n then (Fintype.card (J → Unit → ZMod 2) : ℂ) else 0 := fun m n ↦ by
    rw [trace_qubitPauliString_mul]
    have hiff : ((ab m).1 = (ab n).1 ∧ (ab m).2 = (ab n).2) ↔ m = n :=
      ⟨fun ⟨h1, h2⟩ ↦ hinj (Prod.ext h1 h2), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    simp [hiff]
  exact ⟨isHermitian_pauliSum hHerm c, spectralMean_pauliSum hTr c,
    spectralVariance_pauliSum hTr hOrtho c, spectralVariance_pauliSum_le_card hTr hOrtho hc⟩

end QubitPauliOperators

/-! ### Section 2: Gaussian Spectral Density, Partition Function, and Generalized Purities -/

section GaussianSpectrum

/-- Normalized Gaussian spectral density `(√(2π Δ²))⁻¹ exp(-(E - μ)² / (2 Δ²))`. -/
def gaussianSpectralDensity (μ Δ E : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.exp (-((E - μ) ^ 2) / (2 * Δ ^ 2))
theorem gaussianSpectralDensity_def (μ Δ E : ℝ) :
    gaussianSpectralDensity μ Δ E =
      (Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.exp (-((E - μ) ^ 2) / (2 * Δ ^ 2)) := by rfl

/-- Normalization of the Gaussian spectral density for `Δ > 0`: `∫ E, f(E) = 1`. -/
theorem integral_gaussianSpectralDensity (μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ E : ℝ, gaussianSpectralDensity μ Δ E = 1 := by
  have hΔ2 : 0 < 2 * Δ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * Δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [gaussianSpectralDensity_def]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(x ^ 2) / (2 * Δ ^ 2))) μ]
  have harg : (fun x : ℝ ↦ Real.exp (-(x ^ 2) / (2 * Δ ^ 2))) =
      fun x : ℝ ↦ Real.exp (-(1 / (2 * Δ ^ 2)) * x ^ 2) := by ext x; congr 1; ring
  rw [harg, integral_gaussian (1 / (2 * Δ ^ 2)),
    show Real.pi / (1 / (2 * Δ ^ 2)) = 2 * Real.pi * Δ ^ 2 by field_simp [hΔ2.ne'],
    inv_mul_cancel₀ hsqrt_pos.ne']

/-- Partition function under a Gaussian spectral density of dimension `D`, mean `μ`, and standard
deviation `Δ` at inverse temperature `β`. -/
def gaussianPartitionFn (D μ Δ β : ℝ) : ℝ := D * Real.exp (-β * μ + (1 / 2) * β ^ 2 * Δ ^ 2)
theorem gaussianPartitionFn_def (D μ Δ β : ℝ) :
    gaussianPartitionFn D μ Δ β = D * Real.exp (-β * μ + (1 / 2) * β ^ 2 * Δ ^ 2) := by rfl

/-- Gaussian partition function integral identity for `Δ > 0`:
`D * ∫ E, f(E) exp(-β E) = D * exp(-β μ + (1 / 2) β² Δ²)`. -/
theorem mul_integral_gaussianSpectralDensity_mul_exp (D μ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (β : ℝ) :
    D * ∫ E : ℝ, gaussianSpectralDensity μ Δ E * Real.exp (-β * E) =
      D * Real.exp (-β * μ + (1 / 2) * β ^ 2 * Δ ^ 2) := by
  have hΔ2 : 2 * Δ ^ 2 ≠ 0 := by positivity
  have hpt : (fun E : ℝ ↦ gaussianSpectralDensity μ Δ E * Real.exp (-β * E)) =
      fun E : ℝ ↦ Real.exp (-β * μ + (1 / 2) * β ^ 2 * Δ ^ 2) *
        gaussianSpectralDensity (μ - β * Δ ^ 2) Δ E := by
    ext E; simp only [gaussianSpectralDensity_def]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2; field_simp [hΔ2]; ring
  rw [hpt, MeasureTheory.integral_const_mul, integral_gaussianSpectralDensity (μ - β * Δ ^ 2) hΔ,
    mul_one]

/-- Generalized purity `D^(1 - q) * exp((1 / 2) q (q - 1) β² Δ²)` under the Gaussian spectrum. -/
def gaussianGenPurity (D Δ β q : ℝ) : ℝ :=
  D ^ (1 - q) * Real.exp ((1 / 2) * q * (q - 1) * β ^ 2 * Δ ^ 2)
theorem gaussianGenPurity_def (D Δ β q : ℝ) :
    gaussianGenPurity D Δ β q =
      D ^ (1 - q) * Real.exp ((1 / 2) * q * (q - 1) * β ^ 2 * Δ ^ 2) := by rfl

/-- Generalized purity ratio `Z_{q β} / Z_β ^ q = gaussianGenPurity D Δ β q` for real `q` and
`D > 0`. -/
theorem gaussianPartitionFn_div_rpow {D : ℝ} (hD : 0 < D) (μ Δ β q : ℝ) :
    gaussianPartitionFn D μ Δ (q * β) / (gaussianPartitionFn D μ Δ β) ^ q =
      gaussianGenPurity D Δ β q := by
  rw [gaussianPartitionFn_def, gaussianPartitionFn_def, gaussianGenPurity_def,
    Real.mul_rpow hD.le (Real.exp_pos _).le, ← Real.exp_mul, mul_div_mul_comm, ← Real.exp_sub]
  congr 1
  · conv_lhs => arg 1; rw [← Real.rpow_one D]
    rw [← Real.rpow_sub hD]
  · congr 1; ring

/-- Generalized purity ratio `Z_{q β} / Z_β ^ q = gaussianGenPurity D Δ β q` for natural `q` and
`D > 0`. -/
theorem gaussianPartitionFn_div_pow {D : ℝ} (hD : 0 < D) (μ Δ β : ℝ) (q : ℕ) :
    gaussianPartitionFn D μ Δ ((q : ℝ) * β) / (gaussianPartitionFn D μ Δ β) ^ q =
      gaussianGenPurity D Δ β q := by
  rw [← Real.rpow_natCast]; exact gaussianPartitionFn_div_rpow hD μ Δ β (q : ℝ)

/-- Self-consistency characterization: for `D > 0` and `q > 1`,
`gaussianGenPurity D Δ β q ≤ 1 ↔ β² Δ² ≤ (2 / q) log D`. -/
theorem gaussianGenPurity_le_one_iff {D : ℝ} (hD : 0 < D) (Δ β : ℝ) {q : ℝ} (hq : 1 < q) :
    gaussianGenPurity D Δ β q ≤ 1 ↔ β ^ 2 * Δ ^ 2 ≤ (2 / q) * Real.log D := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [gaussianGenPurity_def, Real.rpow_def_of_pos hD, ← Real.exp_add, Real.exp_le_one_iff]
  have hfac : Real.log D * (1 - q) + (1 / 2) * q * (q - 1) * β ^ 2 * Δ ^ 2 =
      (q - 1) * ((q / 2) * (β ^ 2 * Δ ^ 2) - Real.log D) := by ring
  rw [hfac, mul_nonpos_iff]
  have hnot : ¬(q - 1 ≤ 0) := not_le.mpr hq1
  simp only [hq1.le, true_and, hnot, false_and, or_false, sub_nonpos]
  rw [← le_div_iff₀' (by positivity : 0 < q / 2), div_eq_mul_inv, inv_div, mul_comm (Real.log D)]

/-- Qubit specialization (`D = 2 ^ N_A`) of the self-consistency characterization for `q > 1`. -/
theorem gaussianGenPurity_qubits_le_one_iff (N_A : ℕ) (Δ β : ℝ) {q : ℝ} (hq : 1 < q) :
    gaussianGenPurity ((2 : ℝ) ^ N_A) Δ β q ≤ 1 ↔
      β ^ 2 * Δ ^ 2 ≤ (2 / q) * ((N_A : ℝ) * Real.log 2) := by
  rw [gaussianGenPurity_le_one_iff (by positivity) Δ β hq, Real.log_pow]

end GaussianSpectrum

/-! ### Section 3: Schatten Norms, Effective Dimension, and Critical Inverse Temperature -/

section SchattenAndCriticalTemp

/-- Gaussian-approximation Schatten `p`-norm `(gaussianGenPurity D Δ β p) ^ (1 / p)`. -/
def gaussianSchattenNorm (D Δ β p : ℝ) : ℝ := (gaussianGenPurity D Δ β p) ^ (1 / p)
theorem gaussianSchattenNorm_def (D Δ β p : ℝ) :
    gaussianSchattenNorm D Δ β p = (gaussianGenPurity D Δ β p) ^ (1 / p) := by rfl

/-- Closed-form Gaussian Schatten `p`-norm for `D > 0` and `p > 0`:
`D ^ (-(1 - 1 / p)) * exp(((p - 1) / 2) β² Δ²)`. -/
theorem gaussianSchattenNorm_eq {D : ℝ} (hD : 0 < D) (Δ β : ℝ) {p : ℝ} (hp : 0 < p) :
    gaussianSchattenNorm D Δ β p =
      D ^ (-(1 - 1 / p)) * Real.exp (((p - 1) / 2) * β ^ 2 * Δ ^ 2) := by
  rw [gaussianSchattenNorm_def, gaussianGenPurity_def,
    Real.mul_rpow (Real.rpow_pos_of_pos hD _).le (Real.exp_pos _).le,
    ← Real.rpow_mul hD.le, ← Real.exp_mul]
  congr 1
  · congr 1; field_simp [hp.ne']; ring
  · congr 1; field_simp [hp.ne']

/-- Gaussian Schatten `2`-norm for `D > 0`: `D ^ (-1/2) * exp(β² Δ² / 2)`. -/
theorem gaussianSchattenNorm_two {D : ℝ} (hD : 0 < D) (Δ β : ℝ) :
    gaussianSchattenNorm D Δ β 2 = D ^ (-(1 / 2 : ℝ)) * Real.exp (β ^ 2 * Δ ^ 2 / 2) := by
  rw [gaussianSchattenNorm_eq hD Δ β two_pos]; congr 1 <;> [congr 1; congr 1] <;> ring

/-- Gaussian Schatten `4`-norm for `D > 0`: `D ^ (-3/4) * exp(3 β² Δ² / 2)`. -/
theorem gaussianSchattenNorm_four {D : ℝ} (hD : 0 < D) (Δ β : ℝ) :
    gaussianSchattenNorm D Δ β 4 = D ^ (-(3 / 4 : ℝ)) * Real.exp (3 * β ^ 2 * Δ ^ 2 / 2) := by
  rw [gaussianSchattenNorm_eq hD Δ β (by norm_num)]; congr 1 <;> [congr 1; congr 1] <;> ring

/-- Gaussian Schatten `4`-to-`2` norm ratio for `D > 0`: `D ^ (-1/4) * exp(β² Δ²)`. -/
theorem gaussianSchattenNorm_four_div_two {D : ℝ} (hD : 0 < D) (Δ β : ℝ) :
    gaussianSchattenNorm D Δ β 4 / gaussianSchattenNorm D Δ β 2 =
      D ^ (-(1 / 4 : ℝ)) * Real.exp (β ^ 2 * Δ ^ 2) := by
  rw [gaussianSchattenNorm_four hD, gaussianSchattenNorm_two hD, mul_div_mul_comm,
    ← Real.rpow_sub hD, ← Real.exp_sub]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Qubit specialization (`D = 2 ^ N_A`) of `‖σ_A‖_4 / ‖σ_A‖_2`:
`exp(β² Δ² - (N_A / 4) log 2)`. -/
theorem gaussianSchattenNorm_four_div_two_qubits (N_A : ℕ) (Δ β : ℝ) :
    gaussianSchattenNorm ((2 : ℝ) ^ N_A) Δ β 4 / gaussianSchattenNorm ((2 : ℝ) ^ N_A) Δ β 2 =
      Real.exp (β ^ 2 * Δ ^ 2 - (N_A : ℝ) / 4 * Real.log 2) := by
  rw [gaussianSchattenNorm_four_div_two (by positivity), Real.rpow_def_of_pos (by positivity),
    Real.log_pow, ← Real.exp_add]
  congr 1; ring

/-- Gaussian-approximation fourth-order effective dimension `(‖σ_A‖_2 / ‖σ_A‖_4) ^ 4`. -/
def gaussianEffDim4 (D Δ β : ℝ) : ℝ :=
  (gaussianSchattenNorm D Δ β 2 / gaussianSchattenNorm D Δ β 4) ^ (4 : ℕ)
theorem gaussianEffDim4_def (D Δ β : ℝ) :
    gaussianEffDim4 D Δ β =
      (gaussianSchattenNorm D Δ β 2 / gaussianSchattenNorm D Δ β 4) ^ (4 : ℕ) := by rfl

/-- Closed-form Gaussian effective dimension for `D > 0`: `D * exp(-4 β² Δ²)`. -/
theorem gaussianEffDim4_eq {D : ℝ} (hD : 0 < D) (Δ β : ℝ) :
    gaussianEffDim4 D Δ β = D * Real.exp (-4 * β ^ 2 * Δ ^ 2) := by
  rw [gaussianEffDim4_def, ← inv_div, gaussianSchattenNorm_four_div_two hD, inv_pow, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul hD.le, ← Real.exp_nat_mul,
    show (-(1 / 4 : ℝ)) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, mul_inv, inv_inv,
    ← Real.exp_neg]
  congr 2; push_cast; ring

/-- At infinite temperature (`β = 0`), the Gaussian effective dimension equals `D` for `D > 0`. -/
theorem gaussianEffDim4_zero {D : ℝ} (hD : 0 < D) (Δ : ℝ) : gaussianEffDim4 D Δ 0 = D := by
  simp [gaussianEffDim4_eq hD]

/-- Critical inverse temperature `β_c = √((N_A / (4 Δ²)) log 2)`. -/
def criticalInvTemp (N_A : ℕ) (Δ : ℝ) : ℝ := Real.sqrt (((N_A : ℝ) / (4 * Δ ^ 2)) * Real.log 2)
theorem criticalInvTemp_def (N_A : ℕ) (Δ : ℝ) :
    criticalInvTemp N_A Δ = Real.sqrt (((N_A : ℝ) / (4 * Δ ^ 2)) * Real.log 2) := by rfl

/-- Exact scaling relation `β_c² Δ² = (N_A / 4) log 2` for `Δ ≠ 0`. -/
theorem sq_criticalInvTemp_mul_sq (N_A : ℕ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    criticalInvTemp N_A Δ ^ 2 * Δ ^ 2 = (N_A : ℝ) / 4 * Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [criticalInvTemp_def, Real.sq_sqrt (by positivity)]; field_simp [hΔ]

/-- Monotonicity of `criticalInvTemp` in an upper bound `Δ² ≤ M` on the spectral variance. -/
theorem le_criticalInvTemp_of_sq_le (N_A : ℕ) {Δ M : ℝ} (hΔ : Δ ≠ 0) (hM : Δ ^ 2 ≤ M) :
    Real.sqrt (((N_A : ℝ) / (4 * M)) * Real.log 2) ≤ criticalInvTemp N_A Δ := by
  rw [criticalInvTemp_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg N_A) (by positivity) (by linarith)

/-- For a local Hamiltonian with `Δ² ≤ α N_A` (`α > 0`, `Δ ≠ 0`), `√(log 2 / (4 α)) ≤ β_c`. -/
theorem le_criticalInvTemp_of_linear_variance {N_A : ℕ} {Δ α : ℝ} (hΔ : Δ ≠ 0) (hα : 0 < α)
    (hbound : Δ ^ 2 ≤ α * (N_A : ℝ)) :
    Real.sqrt (Real.log 2 / (4 * α)) ≤ criticalInvTemp N_A Δ := by
  have hNpos : 0 < (N_A : ℝ) := pos_of_mul_pos_right ((sq_pos_of_ne_zero hΔ).trans_le hbound) hα.le
  rw [show Real.log 2 / (4 * α) = ((N_A : ℝ) / (4 * (α * (N_A : ℝ)))) * Real.log 2 by
    field_simp [hα.ne', hNpos.ne']]
  exact le_criticalInvTemp_of_sq_le N_A hΔ hbound

/-- The critical inverse temperature satisfies the `q = 4` self-consistency bound
`β_c² Δ² ≤ N_A log 2 / 2`. -/
theorem sq_criticalInvTemp_mul_sq_le_self_consistency (N_A : ℕ) (Δ : ℝ) :
    criticalInvTemp N_A Δ ^ 2 * Δ ^ 2 ≤ (N_A : ℝ) * Real.log 2 / 2 := by
  have hNlog : 0 ≤ (N_A : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg N_A) (Real.log_nonneg one_le_two)
  by_cases hΔ : Δ = 0
  · subst hΔ; simp; linarith
  · rw [sq_criticalInvTemp_mul_sq N_A hΔ]; linarith

/-- At `β = β_c`, the fourth-order Gaussian generalized purity satisfies
`gaussianGenPurity (2 ^ N_A) Δ β_c 4 ≤ 1`. -/
theorem gaussianGenPurity_criticalInvTemp_four_le_one (N_A : ℕ) (Δ : ℝ) :
    gaussianGenPurity ((2 : ℝ) ^ N_A) Δ (criticalInvTemp N_A Δ) 4 ≤ 1 := by
  rw [gaussianGenPurity_qubits_le_one_iff N_A Δ _ (by norm_num)]
  linarith [sq_criticalInvTemp_mul_sq_le_self_consistency N_A Δ]

/-- Strict suppression below `β_c`: for `0 ≤ β < β_c`, `‖σ_A‖_4 / ‖σ_A‖_2 < 1`. -/
theorem gaussianSchattenNorm_four_div_two_lt_one (N_A : ℕ) (Δ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β < criticalInvTemp N_A Δ) :
    gaussianSchattenNorm ((2 : ℝ) ^ N_A) Δ β 4 / gaussianSchattenNorm ((2 : ℝ) ^ N_A) Δ β 2 < 1 :=
  by
  have hΔ : Δ ≠ 0 := fun h0 ↦ by
    have hzero : criticalInvTemp N_A Δ = 0 := by simp [criticalInvTemp_def, h0]
    linarith
  have hβc : 0 ≤ criticalInvTemp N_A Δ := Real.sqrt_nonneg _
  have hmul : β ^ 2 * Δ ^ 2 < (N_A : ℝ) / 4 * Real.log 2 := by
    rw [← sq_criticalInvTemp_mul_sq N_A hΔ]
    exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_ne_zero hΔ)
  rw [gaussianSchattenNorm_four_div_two_qubits, Real.exp_lt_one_iff]; linarith

/-- Exponential suppression in `N_A`: for `0 ≤ β ≤ c * β_c`,
`‖σ_A‖_4 / ‖σ_A‖_2 ≤ exp(-(1 - c²) (N_A / 4) log 2)`. -/
theorem gaussianSchattenNorm_four_div_two_le_exp (N_A : ℕ) (Δ c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β ≤ c * criticalInvTemp N_A Δ) :
    gaussianSchattenNorm ((2 : ℝ) ^ N_A) Δ β 4 / gaussianSchattenNorm ((2 : ℝ) ^ N_A) Δ β 2 ≤
      Real.exp (-(1 - c ^ 2) * (N_A : ℝ) / 4 * Real.log 2) := by
  rw [gaussianSchattenNorm_four_div_two_qubits, Real.exp_le_exp]
  have hsq : β ^ 2 ≤ c ^ 2 * criticalInvTemp N_A Δ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hβ0 hβ 2
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hnn : 0 ≤ c ^ 2 * ((N_A : ℝ) / 4 * Real.log 2) := by positivity
    linarith
  · have hmul : β ^ 2 * Δ ^ 2 ≤ c ^ 2 * ((N_A : ℝ) / 4 * Real.log 2) := by
      rw [← sq_criticalInvTemp_mul_sq N_A hΔ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg Δ)
    linarith

end SchattenAndCriticalTemp

/-! ### Section 4: Exact Gibbs-State Consistency Witness -/

section ExactGibbsWitness
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma exp_nat_mul_smul (A : Matrix d d ℂ) (q : ℕ) :
    (NormedSpace.exp A) ^ q = NormedSpace.exp ((q : ℝ) • A) := by
  induction q with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← Matrix.exp_add_of_commute]
    · congr 1; rw [Nat.cast_succ, add_smul, one_smul]
    · exact (Commute.refl A).smul_left (k : ℝ)

/-- Exact discrete generalized-purity formula for `σ_A = Matrix.gibbsDensity H β⁻¹`:
`Re(Tr(σ_A ^ q)) = Z_{q β} / Z_β ^ q`. -/
theorem re_trace_gibbsDensity_pow (H : Matrix d d ℂ) (β : ℝ) (q : ℕ) :
    RCLike.re ((Matrix.gibbsDensity H β⁻¹ ^ q).trace) =
      RCLike.re (NormedSpace.exp (-(((q : ℝ) * β) • H))).trace /
        (RCLike.re (NormedSpace.exp (-(β • H))).trace) ^ q := by
  rw [Matrix.gibbsDensity_def, inv_inv, smul_pow, exp_nat_mul_smul, smul_neg, smul_smul,
    Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, inv_pow,
    div_eq_inv_mul]

/-- At inverse temperature `β = 0`, `Matrix.gibbsDensity H 0⁻¹` equals `(card d)⁻¹ • 1`. -/
theorem gibbsDensity_inv_zero (H : Matrix d d ℂ) :
    Matrix.gibbsDensity H (0 : ℝ)⁻¹ = (Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ) := by
  rw [inv_zero, Matrix.gibbsDensity_zero_right]

/-- Schatten `p`-norm (`p > 0`) of `(card d)⁻¹ • 1` on a nonempty Hilbert space equals
`(card d) ^ (-(1 - 1 / p))`. -/
theorem schattenNorm_inv_card_smul_one [Nonempty d] {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) =
      (Fintype.card d : ℝ) ^ (-(1 - 1 / p)) := by
  have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hsmul : ((Fintype.card d : ℝ)⁻¹ • (1 : Matrix d d ℂ)) =
      (((Fintype.card d : ℝ)⁻¹ : ℂ) • (1 : Matrix d d ℂ)) := by ext i j; simp [Complex.real_smul]
  have hone : Matrix.schattenNorm p (1 : Matrix d d ℂ) = (Fintype.card d : ℝ) ^ (1 / p) := by
    rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef Matrix.PosSemidef.one,
      CFC.rpow_eq_cfc_real Matrix.PosSemidef.one.nonneg,
      ← (algebraMap ℝ (Matrix d d ℂ)).map_one, cfc_algebraMap, Real.one_rpow, map_one,
      Matrix.trace_one, RCLike.natCast_re]
  rw [hsmul, Matrix.schattenNorm_smul hp, hone, norm_inv, Complex.norm_real, Real.norm_natCast,
    ← Real.rpow_neg_one, ← Real.rpow_add hD]
  congr 1; ring

/-- At `β = 0`, `‖Matrix.gibbsDensity H 0⁻¹‖_p = (card d) ^ (-(1 - 1 / p))` for `p > 0`. -/
theorem schattenNorm_gibbsDensity_inv_zero [Nonempty d] (H : Matrix d d ℂ) {p : ℝ} (hp : 0 < p) :
    Matrix.schattenNorm p (Matrix.gibbsDensity H (0 : ℝ)⁻¹) =
      (Fintype.card d : ℝ) ^ (-(1 - 1 / p)) := by
  rw [gibbsDensity_inv_zero, schattenNorm_inv_card_smul_one hp]

/-- At `β = 0`, `‖Matrix.gibbsDensity H 0⁻¹‖_2 = (card d) ^ (-1/2)`. -/
theorem schattenNorm_two_gibbsDensity_inv_zero [Nonempty d] (H : Matrix d d ℂ) :
    Matrix.schattenNorm 2 (Matrix.gibbsDensity H (0 : ℝ)⁻¹) =
      (Fintype.card d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [schattenNorm_gibbsDensity_inv_zero H two_pos]; congr 1; norm_num

/-- At `β = 0`, `‖Matrix.gibbsDensity H 0⁻¹‖_4 = (card d) ^ (-3/4)`. -/
theorem schattenNorm_four_gibbsDensity_inv_zero [Nonempty d] (H : Matrix d d ℂ) :
    Matrix.schattenNorm 4 (Matrix.gibbsDensity H (0 : ℝ)⁻¹) =
      (Fintype.card d : ℝ) ^ (-(3 / 4 : ℝ)) := by
  rw [schattenNorm_gibbsDensity_inv_zero H (by norm_num)]; congr 1; norm_num

/-- At `β = 0`, `(‖σ_A‖_2 / ‖σ_A‖_4) ^ 4 = card d` for `σ_A = Matrix.gibbsDensity H 0⁻¹`. -/
theorem effDim4_gibbsDensity_inv_zero [Nonempty d] (H : Matrix d d ℂ) :
    (Matrix.schattenNorm 2 (Matrix.gibbsDensity H (0 : ℝ)⁻¹) /
        Matrix.schattenNorm 4 (Matrix.gibbsDensity H (0 : ℝ)⁻¹)) ^ (4 : ℕ) =
      (Fintype.card d : ℝ) := by
  have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  rw [schattenNorm_two_gibbsDensity_inv_zero, schattenNorm_four_gibbsDensity_inv_zero,
    ← Real.rpow_sub hD, ← Real.rpow_natCast, ← Real.rpow_mul hD.le,
    show (-(1 / 2 : ℝ) - -(3 / 4 : ℝ)) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Agreement at `β = 0` between the Gibbs effective dimension and `gaussianEffDim4 (card d) Δ 0`.
-/
theorem effDim4_gibbsDensity_inv_zero_eq_gaussian [Nonempty d] (H : Matrix d d ℂ) (Δ : ℝ) :
    (Matrix.schattenNorm 2 (Matrix.gibbsDensity H (0 : ℝ)⁻¹) /
        Matrix.schattenNorm 4 (Matrix.gibbsDensity H (0 : ℝ)⁻¹)) ^ (4 : ℕ) =
      gaussianEffDim4 (Fintype.card d) Δ 0 := by
  rw [effDim4_gibbsDensity_inv_zero, gaussianEffDim4_zero (Nat.cast_pos.mpr Fintype.card_pos)]

private lemma twoQubit_pauliHamiltonian_gibbs_aux :
    ∃ H : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ,
      H.IsHermitian ∧ spectralMean H = 0 ∧ spectralVariance H = 2 := by
  let ab : Fin 2 → (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) :=
    ![(![1, 0], ![0, 0]), (![0, 0], ![0, 1])]
  have hinj : Function.Injective ab := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exact absurd (congrArg (fun p ↦ p.1 0) hij) (by decide)
  have hne : ∀ m : Fin 2, ab m ≠ (0, 0) := fun m ↦ by
    fin_cases m
    · exact fun h ↦ absurd (congrArg (fun p ↦ p.1 0) h) (by decide)
    · exact fun h ↦ absurd (congrArg (fun p ↦ p.2 1) h) (by decide)
  obtain ⟨hHerm₀, hMean₀, hVar₀, -⟩ :=
    qubitPauliHamiltonian_spectral_moments hinj hne (c := fun _ ↦ 1) (fun _ ↦ by norm_num)
  set H₀ := ∑ m : Fin 2, ((1 : ℝ) : ℂ) • qubitPauliString (ab m).1 (ab m).2
  let e : (Fin 2 → Unit → ZMod 2) ≃ (Fin 2 → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ Equiv.funUnique Unit (ZMod 2)
  let H : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ := H₀.reindex e e
  have htrace (M : Matrix (Fin 2 → Unit → ZMod 2) (Fin 2 → Unit → ZMod 2) ℂ) :
      (M.reindex e e).trace = M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hHerm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_reindex, hHerm₀.eq]
  have hMean : spectralMean H = 0 := by
    rw [spectralMean_def, htrace]
    simpa [spectralMean_def, Fintype.card_congr e] using hMean₀
  have hmul : H * H = (H₀ * H₀).reindex e e := by simp [H]
  have hVar : spectralVariance H = 2 := by
    rw [spectralVariance_def, hmul, htrace, hMean]
    simpa [spectralVariance_def, Fintype.card_congr e, hMean₀] using hVar₀
  exact ⟨H, hHerm, hMean, hVar⟩

/-- Intended-domain witness on two qubits (`D = 4`): `H = X₀ + Z₁` is Hermitian with spectral mean
`0`, spectral variance `2`, valid Gibbs density matrix at every `β`, and `β = 0` effective
dimension `4`. -/
theorem exists_twoQubit_pauliHamiltonian_gibbs_witness :
    ∃ H : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ,
      H.IsHermitian ∧ spectralMean H = 0 ∧ spectralVariance H = 2 ∧
      (∀ β : ℝ, (Matrix.gibbsDensity H β⁻¹).IsDensityMatrix) ∧
      (Matrix.schattenNorm 2 (Matrix.gibbsDensity H (0 : ℝ)⁻¹) /
        Matrix.schattenNorm 4 (Matrix.gibbsDensity H (0 : ℝ)⁻¹)) ^ (4 : ℕ) = 4 := by
  obtain ⟨H, hHerm, hMean, hVar⟩ := twoQubit_pauliHamiltonian_gibbs_aux
  refine ⟨H, hHerm, hMean, hVar, fun β ↦ hHerm.isDensityMatrix_gibbsDensity β⁻¹, ?_⟩
  rw [effDim4_gibbsDensity_inv_zero]; norm_num [Fintype.card_fun]

end ExactGibbsWitness

end Papers.arxiv_2601_00266

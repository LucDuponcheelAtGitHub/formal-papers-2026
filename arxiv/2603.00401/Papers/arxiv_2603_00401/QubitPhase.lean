module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam P. McGuinness, "Genuine certifiable
   randomness from a black-box", arXiv:2603.00401 (v3), https://arxiv.org/abs/2603.00401.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Papers.arxiv_2603_00401.AntipodalMetric
public import Papers.arxiv_2603_00401.Defs

/-!
# Qubit Phase States, Microwave Spin Control, and Kraus Phase Decomposition

This module formalizes the qubit state space, nitrogen-vacancy (NV) microwave spin control,
projective phase measurements, arbitrary-Hilbert-space Kraus/POVM Born-probability phase
decompositions, and sharpness counterexamples of `arXiv:2603.00401v3` under standard Lean axioms:

1. **Qubit Hilbert space, equatorial phase states, non-separability, and two-qubit benchmarks**:
   - Two-dimensional Hilbert space `Qubit` (`EuclideanSpace ℂ (Fin 2)`), basis states `ketUp` and
     `ketDown`, equatorial phase state `phaseState θ`, unit norm, and `finrank_qubit`.
   - Universal non-separability of every qubit phase state across all candidate bipartite
     decompositions (`not_isBipartiteDecomposition_qubit`,
     `isNonSeparableQuantumState_phaseState`), canonical two-qubit tensor isomorphism
     `twoQubitEquiv : Qubit ⊗[ℂ] Qubit ≃ₗ[ℂ] TwoQubit` preserving the tensor-product inner product,
     separable product benchmark `ketUpPair` (`isSeparableQuantumState_ketUpPair`), and maximally
     entangled Bell-state non-separability benchmark `bellState`
     (`isNonSeparableQuantumState_bellState`).

2. **Pauli matrices, NV microwave Hamiltonian, and preparation/readout pulses**:
   - Pauli matrices `pauliX`, `pauliY`, `pauliZ` via `TauCeti.pauli`, Hermiticity, the resonant NV
     centre Hamiltonian `nvHamiltonian` (`nvHamiltonian_isHermitian`), and its exact rotating-frame
     transformation `nvRotatingFrame` (`nvHamiltonian_rotatingFrame`) for all `t₀, t ∈ ℝ`.
   - Rotating-frame `π / 2` preparation unitary `nvPrepPulse`, unitarity
     (`nvPrepPulse_mul_conjTranspose`), and preparation `(nvPrepPulse (π * θ)).mulVec ketUp =
     phaseState θ` (`nvPrepPulse_mulVec_ketUp`), together with the readout pulse `piHalfPulse`,
     `rotatedPhaseState θ φ`, matrix-defined readout measurement `nvReadoutMeasurement φ`, and
     Bloch-sphere chordal distance `bloch_chord_dist`.

3. **General Kraus/POVM phase decomposition, projective measurements, and sharpness witnesses**:
   - Rank-one projections (`rankOneProj`, via `InnerProductSpace.rankOne`) and arbitrary-Hilbert-
     space Kraus/POVM phase parameters (`krausPhaseCenter`, `krausPhaseRadius`, `krausPhaseShift`)
     for any `A : H →L[ℂ] H` and isometric qubit embedding `V : Qubit →ₗᵢ[ℂ] H`, proving
     `bornProb_comp_phaseState_eq` and completeness (`tsum_krausPhaseCenter_eq_one`,
     `sum_krausPhaseCenter_eq_one`).
   - Readout probability families (`expMeasProb`, `optMeasProb`, `genMeasProb`), unit-qubit
     representation (`exists_genMeasProb_of_unit_qubit`), `Z`-basis readout (`zBasisMeasurement`),
     equatorial projective measurement `phiMeasurement φ` (`bornProb_phiMeasurement_phaseState`),
     non-projective Hermitian `(M2)` counterexamples (`pauliXMeasurement`, `scaledIdMeasurement`),
     and the 3-outcome Hermitian symmetric trine POVM counterexample (`trineMeasurement`).

## Main declarations

- `Papers.arxiv_2603_00401.Qubit`, `Papers.arxiv_2603_00401.ketUp`,
  `Papers.arxiv_2603_00401.ketDown`, `Papers.arxiv_2603_00401.phaseState`,
  `Papers.arxiv_2603_00401.isNonSeparableQuantumState_phaseState`,
  `Papers.arxiv_2603_00401.TwoQubit`, `Papers.arxiv_2603_00401.twoQubitEquiv`,
  `Papers.arxiv_2603_00401.ketUpPair`,
  `Papers.arxiv_2603_00401.isSeparableQuantumState_ketUpPair`,
  `Papers.arxiv_2603_00401.bellState`,
  `Papers.arxiv_2603_00401.isNonSeparableQuantumState_bellState`
- `Papers.arxiv_2603_00401.pauliX`, `Papers.arxiv_2603_00401.pauliY`,
  `Papers.arxiv_2603_00401.pauliZ`, `Papers.arxiv_2603_00401.nvHamiltonian`,
  `Papers.arxiv_2603_00401.nvRotatingFrame`,
  `Papers.arxiv_2603_00401.nvHamiltonian_rotatingFrame`,
  `Papers.arxiv_2603_00401.nvPrepPulse`, `Papers.arxiv_2603_00401.piHalfPulse`,
  `Papers.arxiv_2603_00401.rotatedPhaseState`, `Papers.arxiv_2603_00401.nvReadoutMeasurement`,
  `Papers.arxiv_2603_00401.bloch_chord_dist`
- `Papers.arxiv_2603_00401.rankOneProj`, `Papers.arxiv_2603_00401.krausPhaseCenter`,
  `Papers.arxiv_2603_00401.krausPhaseRadius`, `Papers.arxiv_2603_00401.krausPhaseShift`,
  `Papers.arxiv_2603_00401.bornProb_comp_phaseState_eq`,
  `Papers.arxiv_2603_00401.tsum_krausPhaseCenter_eq_one`,
  `Papers.arxiv_2603_00401.sum_krausPhaseCenter_eq_one`
- `Papers.arxiv_2603_00401.expMeasProb`, `Papers.arxiv_2603_00401.optMeasProb`,
  `Papers.arxiv_2603_00401.genMeasProb`, `Papers.arxiv_2603_00401.zBasisMeasurement`,
  `Papers.arxiv_2603_00401.phiMeasurement`, `Papers.arxiv_2603_00401.pauliXMeasurement`,
  `Papers.arxiv_2603_00401.scaledIdMeasurement`, `Papers.arxiv_2603_00401.trineMeasurement`

## Source correspondence

- `\label{eq:phase}` and Glossary Definition 8 (lines 276–279, 312–314, 452, 675–683 of
  `arXiv:2603.00401v3`): `Qubit`, `ketUp`, `ketDown`, `phaseState`, `finrank_qubit`,
  `not_isBipartiteDecomposition_qubit`, `isNonSeparableQuantumState_phaseState`, `TwoQubit`,
  `twoQubitEquiv`, `ketUpPair`, `isSeparableQuantumState_ketUpPair`, `bellState`,
  `isNonSeparableQuantumState_bellState`, `bloch_chord_dist`.
- `\label{eq:Ham}` and NV spin preparation/readout (lines 385–397 of `arXiv:2603.00401v3`):
  `pauliX`, `pauliY`, `pauliZ`, `nvHamiltonian`, `nvHamiltonian_isHermitian`, `nvRotatingFrame`,
  `nvHamiltonian_rotatingFrame`, `nvPrepPulse`, `nvPrepPulse_mulVec_ketUp`, `piHalfPulse`,
  `rotatedPhaseState`, `piHalfPulse_mulVec_phaseState`, `nvReadoutMeasurement`.
- `\label{eq:meas_prob}`, and projective/POVM phase distributions (lines
  265, 276, 393–396, 528–537 of `arXiv:2603.00401v3`): `expMeasProb`, `optMeasProb`, `genMeasProb`,
  `exists_genMeasProb_of_unit_qubit`, `rankOneProj`, `zBasisMeasurement`, `phiMeasurement`,
  `krausPhaseCenter`, `krausPhaseRadius`, `krausPhaseShift`, `bornProb_comp_phaseState_eq`,
  `tsum_krausPhaseCenter_eq_one`, `sum_krausPhaseCenter_eq_one`, `pauliXMeasurement`,
  `scaledIdMeasurement`, `trineMeasurement`.

## Formalization notes

See `Papers/arxiv_2603_00401/README.md` (`## Formalization Notes`) for:
- Non-projective Hermitian measurement counterexamples to the unprojected `(M2)` equivalence
  (lines 265, 276 of `arXiv:2603.00401v3`): `pauliXMeasurement`, `scaledIdMeasurement`.
- The 3-outcome Hermitian symmetric trine POVM counterexample to Appendix line 536's remark on
  `> 2`-outcome qubit POVMs (`trineMeasurement`, `trineMeasurement_nonconstant_all_outcomes`).
-/

public section

open scoped InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2603_00401

/-! ### 1. Qubit Hilbert space, equatorial phase states, and non-separability -/

/-- The two-dimensional qubit Hilbert space `ℂ²` equipped with the standard `L²` inner product. -/
abbrev Qubit : Type := EuclideanSpace ℂ (Fin 2)

/-- Spin-up computational basis vector `|↑⟩ = (1, 0)ᵀ` in `Qubit`. -/
noncomputable def ketUp : Qubit := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]

/-- Spin-down computational basis vector `|↓⟩ = (0, 1)ᵀ` in `Qubit`. -/
noncomputable def ketDown : Qubit := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]

theorem ketUp_def : ketUp = (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0] := by rfl
theorem ketDown_def : ketDown = (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1] := by rfl
theorem ketUp_apply (i : Fin 2) : ketUp i = (![1, 0] : Fin 2 → ℂ) i := by rfl
theorem ketDown_apply (i : Fin 2) : ketDown i = (![0, 1] : Fin 2 → ℂ) i := by rfl

@[simp, grind =] theorem ketUp_zero : ketUp 0 = 1 := by rfl
@[simp, grind =] theorem ketUp_one : ketUp 1 = 0 := by rfl
@[simp, grind =] theorem ketDown_zero : ketDown 0 = 0 := by rfl
@[simp, grind =] theorem ketDown_one : ketDown 1 = 1 := by rfl

theorem ketUp_eq_single : ketUp = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem ketDown_eq_single : ketDown = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

@[simp, grind =] theorem norm_ketUp : ‖ketUp‖ = 1 := by
  rw [ketUp_eq_single]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

theorem isQuantumState_ketUp : IsQuantumState ketUp := (isQuantumState_iff ketUp).mpr norm_ketUp

@[simp, grind =] theorem norm_ketDown : ‖ketDown‖ = 1 := by
  rw [ketDown_eq_single]; exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

theorem isQuantumState_ketDown : IsQuantumState ketDown :=
  (isQuantumState_iff ketDown).mpr norm_ketDown

@[simp, grind =] theorem inner_ketUp (ψ : Qubit) : ⟪ketUp, ψ⟫_ℂ = ψ 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]

@[simp, grind =] theorem inner_ketDown (ψ : Qubit) : ⟪ketDown, ψ⟫_ℂ = ψ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]

/-- The qubit phase state `|θ⟩ = (1 / √2) (|↑⟩ + exp(i π θ) |↓⟩)`. -/
noncomputable def phaseState (θ : ℝ) : Qubit :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm
    ![(1 / Real.sqrt 2 : ℂ), Complex.exp (Complex.I * Real.pi * θ) / Real.sqrt 2]

theorem phaseState_def (θ : ℝ) :
    phaseState θ =
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![(1 / Real.sqrt 2 : ℂ), Complex.exp (Complex.I * Real.pi * θ) / Real.sqrt 2] := by rfl

theorem phaseState_apply (θ : ℝ) (i : Fin 2) :
    phaseState θ i =
      (![(1 / Real.sqrt 2 : ℂ),
        Complex.exp (Complex.I * Real.pi * θ) / Real.sqrt 2] : Fin 2 → ℂ) i := by rfl

@[simp, grind =] theorem phaseState_zero (θ : ℝ) :
    phaseState θ 0 = (1 / Real.sqrt 2 : ℂ) := by rfl
@[simp, grind =] theorem phaseState_one (θ : ℝ) :
    phaseState θ 1 = Complex.exp (Complex.I * Real.pi * θ) / Real.sqrt 2 := by rfl

/-- Decomposition of `phaseState θ` in the `{|↑⟩, |↓⟩}` computational basis. -/
theorem phaseState_eq_smul_ketUp_add_ketDown (θ : ℝ) :
    phaseState θ =
      (1 / Real.sqrt 2 : ℂ) • ketUp +
        (Complex.exp (Complex.I * Real.pi * θ) / Real.sqrt 2) • ketDown := by
  ext i; fin_cases i <;> simp

private theorem norm_exp_I_pi_mul (θ : ℝ) : ‖Complex.exp (Complex.I * Real.pi * θ)‖ = 1 := by
  rw [show Complex.I * Real.pi * (θ : ℂ) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi * θ)

private theorem norm_complex_sqrt_two : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

private theorem sq_complex_sqrt_two : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  norm_cast; exact Real.mul_self_sqrt (by norm_num)

/-- The squared norm of `phaseState θ` is `1`. -/
theorem norm_sq_phaseState (θ : ℝ) : ‖phaseState θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, phaseState_zero, phaseState_one, norm_div, norm_one,
    norm_exp_I_pi_mul, norm_complex_sqrt_two]
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Every phase state `|θ⟩` has unit norm `‖phaseState θ‖ = 1`. -/
@[simp, grind =] theorem norm_phaseState (θ : ℝ) : ‖phaseState θ‖ = 1 := by
  nlinarith [norm_sq_phaseState θ, norm_nonneg (phaseState θ)]

/-- Every phase state `|θ⟩` is a unit quantum state. -/
theorem isQuantumState_phaseState (θ : ℝ) : IsQuantumState (phaseState θ) :=
  (isQuantumState_iff (phaseState θ)).mpr (norm_phaseState θ)

/-- The complex Hilbert space `Qubit` has dimension `2`. -/
theorem finrank_qubit : Module.finrank ℂ Qubit = 2 := finrank_euclideanSpace_fin

/-- Because `Qubit` has prime complex dimension `2`, `Qubit` admits no nontrivial bipartite
tensor-product decomposition `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] Qubit`. -/
theorem not_isBipartiteDecomposition_qubit {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] Qubit) :
    ¬ IsBipartiteDecomposition e :=
  not_isBipartiteDecomposition_of_prime_finrank (by rw [finrank_qubit]; exact Nat.prime_two) e

/-- Because `Qubit` has prime complex dimension `2`, every equatorial phase state `phaseState θ`
is a non-separable quantum state with respect to every candidate bipartite tensor-product
decomposition `e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] Qubit`. -/
theorem isNonSeparableQuantumState_phaseState (θ : ℝ) {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (e : H₁ ⊗[ℂ] H₂ ≃ₗ[ℂ] Qubit) :
    IsNonSeparableQuantumState e (phaseState θ) :=
  (isQuantumState_phaseState θ).isNonSeparableQuantumState_of_prime_finrank
    (by rw [finrank_qubit]; exact Nat.prime_two) e

/-- The four-dimensional two-qubit Hilbert space `ℂ² ⊗ ℂ²` equipped with the standard `L²` inner
product on `Fin 2 × Fin 2`. -/
abbrev TwoQubit : Type := EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The two-qubit Hilbert space `TwoQubit` has complex dimension `4`. -/
theorem finrank_twoQubit : Module.finrank ℂ TwoQubit = 4 := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]

/-- Canonical bilinear map `(ψ₁, ψ₂) ↦ ((i, j) ↦ ψ₁ i * ψ₂ j)` from `Qubit × Qubit` into
`TwoQubit`. -/
private noncomputable def twoQubitBilin : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubit where
  toFun ψ₁ :=
    { toFun := fun ψ₂ ↦ (WithLp.equiv 2 (Fin 2 × Fin 2 → ℂ)).symm (fun p ↦ ψ₁ p.1 * ψ₂ p.2)
      map_add' := fun x y ↦ by ext ⟨i, j⟩; simp [mul_add]
      map_smul' := fun c x ↦ by ext ⟨i, j⟩; simp [mul_left_comm] }
  map_add' x y := by ext ψ₂ ⟨i, j⟩; simp [add_mul]
  map_smul' c x := by ext ψ₂ ⟨i, j⟩; simp [mul_assoc]

/-- Inverse linear map `TwoQubit →ₗ[ℂ] Qubit ⊗[ℂ] Qubit` expanding a two-qubit vector in the
computational basis `{|↑⟩ ⊗ |↑⟩, |↑⟩ ⊗ |↓⟩, |↓⟩ ⊗ |↑⟩, |↓⟩ ⊗ |↓⟩}`. -/
private noncomputable def twoQubitInvLinear : TwoQubit →ₗ[ℂ] Qubit ⊗[ℂ] Qubit where
  toFun Φ :=
    Φ (0, 0) • (ketUp ⊗ₜ[ℂ] ketUp) + Φ (0, 1) • (ketUp ⊗ₜ[ℂ] ketDown) +
      Φ (1, 0) • (ketDown ⊗ₜ[ℂ] ketUp) + Φ (1, 1) • (ketDown ⊗ₜ[ℂ] ketDown)
  map_add' Φ₁ Φ₂ := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c Φ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- Canonical computational-basis tensor isomorphism `Qubit ⊗[ℂ] Qubit ≃ₗ[ℂ] TwoQubit` mapping
`|i⟩ ⊗ |j⟩` to `|i, j⟩`. -/
noncomputable def twoQubitEquiv : Qubit ⊗[ℂ] Qubit ≃ₗ[ℂ] TwoQubit :=
  LinearEquiv.ofLinearMap (TensorProduct.lift twoQubitBilin) twoQubitInvLinear
    (LinearMap.ext fun Φ ↦ by
      ext ⟨i, j⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, twoQubitInvLinear, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, map_smul, TensorProduct.lift.tmul, twoQubitBilin, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      change Φ (0, 0) * (ketUp i * ketUp j) + Φ (0, 1) * (ketUp i * ketDown j) +
        Φ (1, 0) * (ketDown i * ketUp j) + Φ (1, 1) * (ketDown i * ketDown j) = Φ (i, j)
      fin_cases i <;> fin_cases j <;> simp)
    (TensorProduct.ext' fun ψ₁ ψ₂ ↦ by
      have hexp : ∀ ψ : Qubit, ψ = ψ 0 • ketUp + ψ 1 • ketDown := fun ψ ↦ by
        ext k; fin_cases k <;> simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        twoQubitInvLinear, twoQubitBilin, LinearMap.coe_mk, AddHom.coe_mk]
      change (ψ₁ 0 * ψ₂ 0) • (ketUp ⊗ₜ[ℂ] ketUp) + (ψ₁ 0 * ψ₂ 1) • (ketUp ⊗ₜ[ℂ] ketDown) +
        (ψ₁ 1 * ψ₂ 0) • (ketDown ⊗ₜ[ℂ] ketUp) + (ψ₁ 1 * ψ₂ 1) • (ketDown ⊗ₜ[ℂ] ketDown) =
        ψ₁ ⊗ₜ[ℂ] ψ₂
      conv_rhs => rw [hexp ψ₁, hexp ψ₂]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_smul]
      simp_rw [mul_comm (ψ₂ _) (ψ₁ _)]
      abel)

/-- Coordinate formula for `twoQubitEquiv` on pure tensors: `(twoQubitEquiv (ψ₁ ⊗ₜ ψ₂)) (i, j) =
ψ₁ i * ψ₂ j`. -/
theorem twoQubitEquiv_tmul_apply (ψ₁ ψ₂ : Qubit) (i j : Fin 2) :
    twoQubitEquiv (ψ₁ ⊗ₜ[ℂ] ψ₂) (i, j) = ψ₁ i * ψ₂ j := by
  rfl

/-- `twoQubitEquiv` is a genuine nontrivial bipartite Hilbert-space tensor-product decomposition
(`dim ℂ² = 2 > 1` on both factors and inner-product preserving on pure tensors). -/
theorem isBipartiteDecomposition_twoQubitEquiv : IsBipartiteDecomposition twoQubitEquiv := by
  have hr : 1 < Module.rank ℂ Qubit :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_qubit]; omega)
  refine (isBipartiteDecomposition_iff twoQubitEquiv).mpr ⟨hr, hr, fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [twoQubitEquiv_tmul_apply, RCLike.inner_apply, map_mul, Fin.sum_univ_two]
  ring

/-- Computational-basis product state `|↑↑⟩` in `TwoQubit`. -/
noncomputable def ketUpPair : TwoQubit := EuclideanSpace.single (0, 0) 1

theorem ketUpPair_def : ketUpPair = EuclideanSpace.single (0, 0) (1 : ℂ) := by rfl

@[simp, grind =] theorem norm_ketUpPair : ‖ketUpPair‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2 × Fin 2)).1 (0, 0)

theorem isQuantumState_ketUpPair : IsQuantumState ketUpPair :=
  (isQuantumState_iff ketUpPair).mpr norm_ketUpPair

theorem twoQubitEquiv_ketUp_tmul_ketUp : twoQubitEquiv (ketUp ⊗ₜ[ℂ] ketUp) = ketUpPair := by
  ext ⟨i, j⟩
  rw [twoQubitEquiv_tmul_apply]
  fin_cases i <;> fin_cases j <;> simp [ketUpPair_def, EuclideanSpace.single]

/-- Positive four-dimensional separability benchmark: `ketUpPair` (`|↑↑⟩`) is a separable quantum
state relative to `twoQubitEquiv`. -/
theorem isSeparableQuantumState_ketUpPair : IsSeparableQuantumState twoQubitEquiv ketUpPair :=
  (isSeparableQuantumState_iff twoQubitEquiv ketUpPair).mpr
    ⟨isQuantumState_ketUpPair, isBipartiteDecomposition_twoQubitEquiv,
      ketUp, ketUp, isQuantumState_ketUp, isQuantumState_ketUp, twoQubitEquiv_ketUp_tmul_ketUp⟩

/-- Computational-basis product state `|↓↓⟩` in `TwoQubit`. -/
noncomputable def ketDownPair : TwoQubit := EuclideanSpace.single (1, 1) 1

theorem ketDownPair_def : ketDownPair = EuclideanSpace.single (1, 1) (1 : ℂ) := by rfl

@[simp, grind =] theorem norm_ketDownPair : ‖ketDownPair‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2 × Fin 2)).1 (1, 1)

/-- Maximally entangled two-qubit Bell state `(|↑↑⟩ + |↓↓⟩) / √2` in `TwoQubit`. -/
noncomputable def bellState : TwoQubit := (1 / Real.sqrt 2 : ℂ) • (ketUpPair + ketDownPair)

theorem bellState_def :
    bellState = (1 / Real.sqrt 2 : ℂ) • (ketUpPair + ketDownPair) := by rfl

theorem norm_sq_bellState : ‖bellState‖ ^ 2 = 1 := by
  have horth : ⟪ketUpPair, ketDownPair⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2 × Fin 2)).2 (by decide)
  have hadd : ‖ketUpPair + ketDownPair‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      norm_ketUpPair, norm_ketDownPair]
    norm_num
  rw [bellState_def, norm_smul, mul_pow, norm_div, norm_one, norm_complex_sqrt_two, hadd,
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

@[simp, grind =] theorem norm_bellState : ‖bellState‖ = 1 := by
  nlinarith [norm_sq_bellState, norm_nonneg bellState]

theorem isQuantumState_bellState : IsQuantumState bellState :=
  (isQuantumState_iff bellState).mpr norm_bellState

/-- `twoQubitEquiv.symm bellState` is not a pure product tensor `ψ₁ ⊗ₜ[ℂ] ψ₂` in
`Qubit ⊗[ℂ] Qubit`. -/
theorem not_isProductVector_symm_bellState : ¬ IsProductVector (twoQubitEquiv.symm bellState) := by
  intro hprod
  rcases (isProductVector_iff _).mp hprod with ⟨ψ₁, ψ₂, hsymm⟩
  have heq : bellState = twoQubitEquiv (ψ₁ ⊗ₜ[ℂ] ψ₂) := by
    simpa using congrArg twoQubitEquiv hsymm
  have h00 : (1 / Real.sqrt 2 : ℂ) = ψ₁ 0 * ψ₂ 0 := by
    have h := congrFun (congrArg WithLp.ofLp heq) (0, 0)
    simpa [bellState_def, ketUpPair_def, ketDownPair_def, EuclideanSpace.single,
      twoQubitEquiv_tmul_apply] using h
  have h01 : (0 : ℂ) = ψ₁ 0 * ψ₂ 1 := by
    have h := congrFun (congrArg WithLp.ofLp heq) (0, 1)
    simpa [bellState_def, ketUpPair_def, ketDownPair_def, EuclideanSpace.single,
      twoQubitEquiv_tmul_apply] using h
  have h11 : (1 / Real.sqrt 2 : ℂ) = ψ₁ 1 * ψ₂ 1 := by
    have h := congrFun (congrArg WithLp.ofLp heq) (1, 1)
    simpa [bellState_def, ketUpPair_def, ketDownPair_def, EuclideanSpace.single,
      twoQubitEquiv_tmul_apply] using h
  have hdet : (ψ₁ 0 * ψ₂ 0) * (ψ₁ 1 * ψ₂ 1) = (ψ₁ 0 * ψ₂ 1) * (ψ₁ 1 * ψ₂ 0) := by ring
  rw [← h00, ← h11, ← h01, zero_mul] at hdet
  have hnz : (1 / Real.sqrt 2 : ℂ) ≠ 0 :=
    one_div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  exact mul_ne_zero hnz hnz hdet

/-- The entangled Bell state `bellState` is not separable relative to `twoQubitEquiv`. -/
theorem not_isSeparableQuantumState_bellState :
    ¬ IsSeparableQuantumState twoQubitEquiv bellState :=
  fun hsep ↦ not_isProductVector_symm_bellState hsep.isProductVector_symm

/-- Negative four-dimensional separability benchmark (Summary line 452 & Glossary Definition 8):
the maximally entangled two-qubit Bell state `(|↑↑⟩ + |↓↓⟩) / √2` is a single non-separable
quantum state relative to `twoQubitEquiv`. -/
theorem isNonSeparableQuantumState_bellState :
    IsNonSeparableQuantumState twoQubitEquiv bellState :=
  (isNonSeparableQuantumState_iff twoQubitEquiv bellState).mpr
    ⟨isQuantumState_bellState, not_isSeparableQuantumState_bellState⟩

/-! ### 2. Pauli matrices, NV spin Hamiltonian, and microwave preparation/readout pulses -/

/-- Pauli matrix `σ_x` on `Fin 2`, defined via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Pauli matrix `σ_y` on `Fin 2`, defined via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Pauli matrix `σ_z` on `Fin 2`, defined via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

theorem pauliX_eq_matrix : pauliX = Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, TauCeti.pauli_apply]

theorem pauliY_eq_matrix : pauliY = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, TauCeti.pauli_apply]

theorem pauliZ_eq_matrix : pauliZ = Matrix.of ![![1, 0], ![0, -1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, TauCeti.pauli_apply]

theorem pauliX_isHermitian : pauliX.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]

theorem pauliY_isHermitian : pauliY.IsHermitian := TauCeti.isHermitian_pauli ![0, 1, 0]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]

/-- The NV centre resonant microwave Hamiltonian
`H(t₀, t) = (ℏ ω₀ / 2) σ_z + (ℏ Ω / 2) cos(ω (t₀ + t) + ϕ) σ_y -
  (ℏ Ω / 2) sin(ω (t₀ + t) + ϕ) σ_x`. -/
noncomputable def nvHamiltonian (ℏ ω₀ Ω ω ϕ t₀ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ℏ * ω₀ / 2 : ℝ) : ℂ) • pauliZ +
    ((ℏ * Ω / 2 * Real.cos (ω * (t₀ + t) + ϕ) : ℝ) : ℂ) • pauliY -
    ((ℏ * Ω / 2 * Real.sin (ω * (t₀ + t) + ϕ) : ℝ) : ℂ) • pauliX

theorem nvHamiltonian_def (ℏ ω₀ Ω ω ϕ t₀ t : ℝ) :
    nvHamiltonian ℏ ω₀ Ω ω ϕ t₀ t =
      ((ℏ * ω₀ / 2 : ℝ) : ℂ) • pauliZ +
        ((ℏ * Ω / 2 * Real.cos (ω * (t₀ + t) + ϕ) : ℝ) : ℂ) • pauliY -
        ((ℏ * Ω / 2 * Real.sin (ω * (t₀ + t) + ϕ) : ℝ) : ℂ) • pauliX := by rfl

/-- The NV centre microwave Hamiltonian `nvHamiltonian` is Hermitian for all real parameters. -/
theorem nvHamiltonian_isHermitian (ℏ ω₀ Ω ω ϕ t₀ t : ℝ) :
    (nvHamiltonian ℏ ω₀ Ω ω ϕ t₀ t).IsHermitian := by
  rw [Matrix.IsHermitian, nvHamiltonian_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    pauliX_isHermitian.eq, pauliY_isHermitian.eq, pauliZ_isHermitian.eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- At `t₀ = 0, t = 0`, subtracting the static Zeeman splitting `(ℏ ω₀ / 2) σ_z` from
`nvHamiltonian` leaves `(ℏ Ω / 2)` times the transverse Pauli drive `cos ϕ σ_y - sin ϕ σ_x`. -/
theorem nvHamiltonian_sub_zeeman_zero (ℏ ω₀ Ω ω ϕ : ℝ) :
    nvHamiltonian ℏ ω₀ Ω ω ϕ 0 0 - ((ℏ * ω₀ / 2 : ℝ) : ℂ) • pauliZ =
      ((ℏ * Ω / 2 : ℝ) : ℂ) • (Real.cos ϕ • pauliY - Real.sin ϕ • pauliX) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nvHamiltonian, pauliX_eq_matrix, pauliY_eq_matrix, pauliZ_eq_matrix,
      Complex.real_smul] <;> ring

/-- Rotating-frame unitary `U₀(t) = exp(-i (ω₀ t / 2) σ_z) = diag(e^{-i ω₀ t / 2}, e^{i ω₀ t / 2})`
transforming the resonant NV microwave Hamiltonian `nvHamiltonian` into the time-independent
transverse drive frame. -/
noncomputable def nvRotatingFrame (ω₀ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    ![Complex.exp (-Complex.I * ((ω₀ * t / 2 : ℝ) : ℂ)),
      Complex.exp (Complex.I * ((ω₀ * t / 2 : ℝ) : ℂ))]

theorem nvRotatingFrame_def (ω₀ t : ℝ) :
    nvRotatingFrame ω₀ t =
      Matrix.diagonal
        ![Complex.exp (-Complex.I * ((ω₀ * t / 2 : ℝ) : ℂ)),
          Complex.exp (Complex.I * ((ω₀ * t / 2 : ℝ) : ℂ))] := by rfl

/-- Unitarity of the rotating-frame transformation `nvRotatingFrame ω₀ t`. -/
theorem nvRotatingFrame_mul_conjTranspose (ω₀ t : ℝ) :
    nvRotatingFrame ω₀ t * (nvRotatingFrame ω₀ t)ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nvRotatingFrame, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj,
      ← Complex.exp_add, map_ofNat]

/-- Exact rotating-frame reduction of the resonant NV microwave Hamiltonian (`ω = ω₀`) for all
`t₀, t ∈ ℝ`:
`U₀(t₀ + t)† H(t₀, t) U₀(t₀ + t) - (ℏ ω₀ / 2) σ_z = (ℏ Ω / 2) (cos ϕ σ_y - sin ϕ σ_x)`. -/
theorem nvHamiltonian_rotatingFrame (ℏ ω₀ Ω ϕ t₀ t : ℝ) :
    (nvRotatingFrame ω₀ (t₀ + t))ᴴ * nvHamiltonian ℏ ω₀ Ω ω₀ ϕ t₀ t *
        nvRotatingFrame ω₀ (t₀ + t) - ((ℏ * ω₀ / 2 : ℝ) : ℂ) • pauliZ =
      ((ℏ * Ω / 2 : ℝ) : ℂ) • (Real.cos ϕ • pauliY - Real.sin ϕ • pauliX) := by
  let α : ℝ := ω₀ * (t₀ + t)
  have h1 : Complex.exp (Complex.I * ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) / 2)) *
      Complex.exp (Complex.I * ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) / 2)) =
      Complex.exp ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-(Complex.I * ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) / 2))) *
      Complex.exp (-(Complex.I * ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) / 2))) =
      Complex.exp (-((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ))) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h01 :
      (-(Complex.I * Complex.cos ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ)) -
        Complex.sin ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ)) *
        Complex.exp ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) * Complex.I) =
      -(Complex.I * Complex.cos ϕ) - Complex.sin ϕ := by
    have he1 : -(Complex.I * Complex.cos (α + ϕ)) - Complex.sin (α + ϕ) =
        -Complex.I * Complex.exp (-((α + ϕ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have he2 : -(Complex.I * Complex.cos ϕ) - Complex.sin ϕ =
        -Complex.I * Complex.exp (-(ϕ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring_nf; rw [Complex.I_sq]; ring
    have hraw : (-(Complex.I * Complex.cos (α + ϕ)) - Complex.sin (α + ϕ)) *
        Complex.exp ((α : ℂ) * Complex.I) = -(Complex.I * Complex.cos ϕ) - Complex.sin ϕ := by
      rw [he1, he2, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    dsimp [α] at hraw; push_cast at hraw; exact hraw
  have h10 :
      (Complex.I * Complex.cos ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ) -
        Complex.sin ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ)) *
        Complex.exp (-((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ))) * Complex.I) =
      Complex.I * Complex.cos ϕ - Complex.sin ϕ := by
    have he1 : Complex.I * Complex.cos (α + ϕ) - Complex.sin (α + ϕ) =
        Complex.I * Complex.exp (((α + ϕ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have he2 : Complex.I * Complex.cos ϕ - Complex.sin ϕ =
        Complex.I * Complex.exp ((ϕ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      ring_nf; rw [Complex.I_sq]; ring
    have hraw : (Complex.I * Complex.cos (α + ϕ) - Complex.sin (α + ϕ)) *
        Complex.exp (-(α : ℂ) * Complex.I) = Complex.I * Complex.cos ϕ - Complex.sin ϕ := by
      rw [he1, he2, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    dsimp [α] at hraw; push_cast at hraw; exact hraw
  have hdiag : Complex.exp (Complex.I * ((ω₀ * (t₀ + t) / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((ω₀ * (t₀ + t) / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [nvRotatingFrame, nvHamiltonian, pauliX_eq_matrix, pauliY_eq_matrix,
      pauliZ_eq_matrix, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, Fin.reduceEq,
      Complex.real_smul, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
      mul_one, mul_neg, neg_mul, Complex.star_def, map_zero, ← Complex.exp_conj, map_neg,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  · linear_combination ((ℏ * ω₀ / 2 : ℝ) : ℂ) * hdiag
  · push_cast
    linear_combination (((ℏ : ℂ) * (Ω : ℂ) / 2) *
      (-(Complex.I * Complex.cos ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ)) -
        Complex.sin ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ))) * h1 +
      ((ℏ : ℂ) * (Ω : ℂ) / 2) * h01
  · push_cast
    linear_combination (((ℏ : ℂ) * (Ω : ℂ) / 2) *
      (Complex.I * Complex.cos ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ) -
        Complex.sin ((ω₀ : ℂ) * ((t₀ : ℂ) + (t : ℂ)) + ϕ))) * h2 +
      ((ℏ : ℂ) * (Ω : ℂ) / 2) * h10
  · linear_combination -((ℏ * ω₀ / 2 : ℝ) : ℂ) * hdiag

/-- Rotating-frame resonant `π / 2` microwave preparation unitary generated by the transverse NV
drive `cos ϕ σ_y - sin ϕ σ_x`:
`U_prep(ϕ) = (1 / √2) (I - i (cos ϕ σ_y - sin ϕ σ_x))`. -/
noncomputable def nvPrepPulse (ϕ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • (1 - Complex.I • (Real.cos ϕ • pauliY - Real.sin ϕ • pauliX))

theorem nvPrepPulse_def (ϕ : ℝ) :
    nvPrepPulse ϕ =
      (1 / Real.sqrt 2 : ℂ) • (1 - Complex.I • (Real.cos ϕ • pauliY - Real.sin ϕ • pauliX)) := by
  rfl

/-- Unitarity of the NV rotating-frame `π / 2` preparation pulse:
`nvPrepPulse ϕ * (nvPrepPulse ϕ)ᴴ = 1`. -/
theorem nvPrepPulse_mul_conjTranspose (ϕ : ℝ) :
    nvPrepPulse ϕ * (nvPrepPulse ϕ)ᴴ = 1 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Real.cos ϕ • pauliY - Real.sin ϕ • pauliX
  have hDh : Dᴴ = D := by
    dsimp [D]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      pauliY_isHermitian.eq, pauliX_isHermitian.eq]
    simp
  have hDsq : D * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, pauliX_eq_matrix, pauliY_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.real_smul]
    · linear_combination Complex.cos_sq_add_sin_sq ϕ - Complex.cos ϕ ^ 2 * Complex.I_sq
    · linear_combination Complex.cos_sq_add_sin_sq ϕ - Complex.cos ϕ ^ 2 * Complex.I_sq
  change ((1 / Real.sqrt 2 : ℂ) • (1 - Complex.I • D)) *
      ((1 / Real.sqrt 2 : ℂ) • (1 - Complex.I • D))ᴴ = 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hDh]
  simp only [Complex.star_def, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I, neg_smul,
    sub_neg_eq_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod :
      (1 - Complex.I • D) * (1 + Complex.I • D) =
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, hDsq, two_smul]
    abel
  rw [hprod, smul_smul]
  have hc : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2 = 1 := by
    calc
      (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) * 2
          = 2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
      _ = 1 := by rw [sq_complex_sqrt_two]; norm_num
  rw [hc, one_smul]

private theorem exp_I_pi_mul_eq (θ : ℝ) :
    Complex.exp (Complex.I * Real.pi * θ) =
      Complex.cos (Real.pi * θ) + Complex.sin (Real.pi * θ) * Complex.I := by
  rw [Complex.cos_add_sin_I]
  congr 1
  ring

/-- Applying the NV preparation pulse `nvPrepPulse (π θ)` to `ketUp` prepares `phaseState θ`. -/
theorem nvPrepPulse_mulVec_ketUp (θ : ℝ) :
    (nvPrepPulse (Real.pi * θ)).mulVec ketUp = phaseState θ := by
  ext i
  fin_cases i
  · simp [nvPrepPulse, pauliX_eq_matrix, pauliY_eq_matrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · simp [nvPrepPulse, pauliX_eq_matrix, pauliY_eq_matrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.real_smul, exp_I_pi_mul_eq]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The readout `π / 2`-pulse unitary matrix
`U^{π/2}_φ = (1 / √2) Matrix.of ![![1, -e^{-iπφ}], ![1, e^{-iπφ}]]`. -/
noncomputable def piHalfPulse (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) •
    Matrix.of ![![1, -Complex.exp (-Complex.I * Real.pi * φ)],
                ![1, Complex.exp (-Complex.I * Real.pi * φ)]]

theorem piHalfPulse_def (φ : ℝ) :
    piHalfPulse φ =
      (1 / Real.sqrt 2 : ℂ) •
        Matrix.of ![![1, -Complex.exp (-Complex.I * Real.pi * φ)],
                    ![1, Complex.exp (-Complex.I * Real.pi * φ)]] := by rfl

/-- Unitarity of the readout `π / 2`-pulse matrix: `piHalfPulse φ * (piHalfPulse φ)ᴴ = 1`. -/
theorem piHalfPulse_mul_conjTranspose (φ : ℝ) :
    piHalfPulse φ * (piHalfPulse φ)ᴴ = 1 := by
  let z : ℂ := Complex.exp (-Complex.I * Real.pi * φ)
  have hz : z * (starRingEnd ℂ) z = 1 := by
    have h1 := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq] at h1
    have hnorm : ‖z‖ = 1 := by
      have he : -Complex.I * Real.pi * (φ : ℂ) = ((-Real.pi * φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp [z]
      rw [he]
      exact Complex.norm_exp_ofReal_mul_I (-Real.pi * φ)
    simpa [hnorm] using h1
  have hinv : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, sq, sq_complex_sqrt_two, one_div]
  change ((1 / Real.sqrt 2 : ℂ) • Matrix.of ![![1, -z], ![1, z]]) *
      ((1 / Real.sqrt 2 : ℂ) • Matrix.of ![![1, -z], ![1, z]])ᴴ = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination (1 + z * (starRingEnd ℂ) z) * hinv + (1 / 2 : ℂ) * hz
  · linear_combination -(((Real.sqrt 2 : ℂ))⁻¹ ^ 2) * hz + hinv - hinv
  · linear_combination -(((Real.sqrt 2 : ℂ))⁻¹ ^ 2) * hz + hinv - hinv
  · linear_combination (1 + z * (starRingEnd ℂ) z) * hinv + (1 / 2 : ℂ) * hz

/-- The rotated phase state
`|θ - φ⟩ = U^{π/2}_φ |θ⟩ = ((1 - e^{iπ(θ - φ)}) |↑⟩ + (1 + e^{iπ(θ - φ)}) |↓⟩) / 2`. -/
noncomputable def rotatedPhaseState (θ φ : ℝ) : Qubit :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm
    ![(1 - Complex.exp (Complex.I * Real.pi * (θ - φ))) / 2,
      (1 + Complex.exp (Complex.I * Real.pi * (θ - φ))) / 2]

@[simp, grind =]
theorem rotatedPhaseState_zero (θ φ : ℝ) :
    rotatedPhaseState θ φ 0 = (1 - Complex.exp (Complex.I * Real.pi * (θ - φ))) / 2 := by rfl

@[simp, grind =]
theorem rotatedPhaseState_one (θ φ : ℝ) :
    rotatedPhaseState θ φ 1 = (1 + Complex.exp (Complex.I * Real.pi * (θ - φ))) / 2 := by rfl

/-- Applying `piHalfPulse φ` to `phaseState θ` produces `rotatedPhaseState θ φ`. -/
theorem piHalfPulse_mulVec_phaseState (θ φ : ℝ) :
    (piHalfPulse φ).mulVec (phaseState θ) = rotatedPhaseState θ φ := by
  have hexp :
      Complex.exp (-(Complex.I * Real.pi * φ)) * Complex.exp (Complex.I * Real.pi * θ) =
        Complex.exp (Complex.I * Real.pi * ((θ : ℂ) - (φ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, sq, sq_complex_sqrt_two, one_div]
  ext i
  fin_cases i
  · simp [piHalfPulse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (1 - Complex.exp (-(Complex.I * Real.pi * ↑φ)) *
        Complex.exp (Complex.I * Real.pi * ↑θ)) * hinv - (1 / 2 : ℂ) * hexp
  · simp [piHalfPulse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (1 + Complex.exp (-(Complex.I * Real.pi * ↑φ)) *
        Complex.exp (Complex.I * Real.pi * ↑θ)) * hinv + (1 / 2 : ℂ) * hexp

/-- Squared spin-up amplitude (`|↑⟩`, index `0`) of `rotatedPhaseState θ φ`. -/
theorem norm_sq_rotatedPhaseState_zero (θ φ : ℝ) :
    ‖rotatedPhaseState θ φ 0‖ ^ 2 = Real.sin (Real.pi * (θ - φ) / 2) ^ 2 := by
  rw [rotatedPhaseState_zero, ← Complex.normSq_eq_norm_sq,
    show Complex.I * Real.pi * ((θ : ℂ) - (φ : ℂ)) = ((Real.pi * (θ - φ) : ℝ) : ℂ) * Complex.I
      by push_cast; ring,
    Complex.normSq_apply, Complex.div_ofNat_re, Complex.sub_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re, Complex.div_ofNat_im, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_im, zero_sub]
  have hcos2 := Real.cos_two_mul' (Real.pi * (θ - φ) / 2)
  have hsin2 := Real.sin_two_mul (Real.pi * (θ - φ) / 2)
  rw [show 2 * (Real.pi * (θ - φ) / 2) = Real.pi * (θ - φ) by ring] at hcos2 hsin2
  rw [hcos2, hsin2]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (θ - φ) / 2)]

/-- Squared spin-down amplitude (`|↓⟩`, index `1`) of `rotatedPhaseState θ φ`. -/
theorem norm_sq_rotatedPhaseState_one (θ φ : ℝ) :
    ‖rotatedPhaseState θ φ 1‖ ^ 2 = Real.cos (Real.pi * (θ - φ) / 2) ^ 2 := by
  rw [rotatedPhaseState_one, ← Complex.normSq_eq_norm_sq,
    show Complex.I * Real.pi * ((θ : ℂ) - (φ : ℂ)) = ((Real.pi * (θ - φ) : ℝ) : ℂ) * Complex.I
      by push_cast; ring,
    Complex.normSq_apply, Complex.div_ofNat_re, Complex.add_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re, Complex.div_ofNat_im, Complex.add_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_im, zero_add]
  have hcos2 := Real.cos_two_mul' (Real.pi * (θ - φ) / 2)
  have hsin2 := Real.sin_two_mul (Real.pi * (θ - φ) / 2)
  rw [show 2 * (Real.pi * (θ - φ) / 2) = Real.pi * (θ - φ) by ring] at hcos2 hsin2
  rw [hcos2, hsin2]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (θ - φ) / 2)]

/-- The rotated phase state `|θ - φ⟩` has squared norm `1`. -/
theorem norm_sq_rotatedPhaseState (θ φ : ℝ) : ‖rotatedPhaseState θ φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_sq_rotatedPhaseState_zero,
    norm_sq_rotatedPhaseState_one, Real.sin_sq_add_cos_sq]

/-- The rotated phase state `|θ - φ⟩` has unit norm `1`. -/
@[simp, grind =]
theorem norm_rotatedPhaseState (θ φ : ℝ) : ‖rotatedPhaseState θ φ‖ = 1 := by
  nlinarith [norm_sq_rotatedPhaseState θ φ, norm_nonneg (rotatedPhaseState θ φ)]

/-- Every rotated phase state `|θ - φ⟩` is a unit quantum state. -/
theorem isQuantumState_rotatedPhaseState (θ φ : ℝ) :
    IsQuantumState (rotatedPhaseState θ φ) :=
  (isQuantumState_iff (rotatedPhaseState θ φ)).mpr (norm_rotatedPhaseState θ φ)

/-! ### 3. General Hilbert-space Kraus/POVM phase decomposition -/

private theorem re_exp_I_pi_mul_complex (θ : ℝ) (z : ℂ) :
    (Complex.exp (Complex.I * Real.pi * θ) * z).re =
      ‖z‖ * Real.cos (Real.pi * (θ - (-Complex.arg z / Real.pi))) := by
  let φ : ℝ := -Complex.arg z / Real.pi
  have hprod :
      Complex.exp (Complex.I * Real.pi * θ) * z =
        (‖z‖ : ℂ) * Complex.exp (((Real.pi * (θ - φ) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    have hmul :
        Complex.exp (Complex.I * Real.pi * (θ : ℂ)) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
          (‖z‖ : ℂ) *
            (Complex.exp (Complex.I * Real.pi * (θ : ℂ)) *
              Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [φ]
    push_cast
    field_simp [hpi]
    ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

section KrausPhaseDecomposition

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Constant (`θ`-independent) mean Born weight `(‖A (V |↑⟩)‖² + ‖A (V |↓⟩)‖²) / 2` of a
measurement operator `A : H →L[ℂ] H` along an isometric qubit embedding `V : Qubit →ₗᵢ[ℂ] H`. -/
noncomputable def krausPhaseCenter (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) : ℝ :=
  (‖A (V ketUp)‖ ^ 2 + ‖A (V ketDown)‖ ^ 2) / 2

/-- First-harmonic visibility amplitude `‖⟪A (V |↑⟩), A (V |↓⟩)⟫_ℂ‖` of a measurement operator
`A : H →L[ℂ] H` along `V : Qubit →ₗᵢ[ℂ] H`. -/
noncomputable def krausPhaseRadius (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) : ℝ :=
  ‖⟪A (V ketUp), A (V ketDown)⟫_ℂ‖

/-- Phase offset `-arg ⟪A (V |↑⟩), A (V |↓⟩)⟫_ℂ / π` of a measurement operator `A : H →L[ℂ] H`
along `V : Qubit →ₗᵢ[ℂ] H`. -/
noncomputable def krausPhaseShift (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) : ℝ :=
  -Complex.arg ⟪A (V ketUp), A (V ketDown)⟫_ℂ / Real.pi

theorem krausPhaseCenter_def (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) :
    krausPhaseCenter A V = (‖A (V ketUp)‖ ^ 2 + ‖A (V ketDown)‖ ^ 2) / 2 := by rfl
theorem krausPhaseRadius_def (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) :
    krausPhaseRadius A V = ‖⟪A (V ketUp), A (V ketDown)⟫_ℂ‖ := by rfl
theorem krausPhaseShift_def (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) :
    krausPhaseShift A V = -Complex.arg ⟪A (V ketUp), A (V ketDown)⟫_ℂ / Real.pi := by rfl

theorem krausPhaseCenter_nonneg (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) :
    0 ≤ krausPhaseCenter A V := by rw [krausPhaseCenter_def]; positivity

/-- The Kraus visibility amplitude `krausPhaseRadius A V` is non-negative. -/
theorem krausPhaseRadius_nonneg (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) :
    0 ≤ krausPhaseRadius A V := norm_nonneg _

/-- Cauchy–Schwarz and AM–GM bound: `krausPhaseRadius A V ≤ krausPhaseCenter A V`. -/
theorem krausPhaseRadius_le_center (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) :
    krausPhaseRadius A V ≤ krausPhaseCenter A V := by
  rw [krausPhaseRadius_def, krausPhaseCenter_def]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (A (V ketUp)) (A (V ketDown))
  nlinarith [sq_nonneg (‖A (V ketUp)‖ - ‖A (V ketDown)‖)]

/-- Exact harmonic phase decomposition of the Born probability `bornProb A (V (phaseState θ))`
for an arbitrary bounded operator `A : H →L[ℂ] H` and isometric qubit embedding
`V : Qubit →ₗᵢ[ℂ] H`. -/
theorem bornProb_comp_phaseState_eq (A : H →L[ℂ] H) (V : Qubit →ₗᵢ[ℂ] H) (θ : ℝ) :
    bornProb A (V (phaseState θ)) =
      krausPhaseCenter A V +
        krausPhaseRadius A V * Real.cos (Real.pi * (θ - krausPhaseShift A V)) := by
  let α : ℂ := Complex.exp (Complex.I * Real.pi * θ)
  let u₀ : H := A (V ketUp)
  let u₁ : H := A (V ketDown)
  have hvec : A (V (phaseState θ)) = (1 / Real.sqrt 2 : ℂ) • (u₀ + α • u₁) := by
    rw [phaseState_eq_smul_ketUp_add_ketDown θ, map_add, map_smul, map_smul, map_add, map_smul,
      map_smul, smul_add, smul_smul]
    congr 2; change α / Real.sqrt 2 = 1 / Real.sqrt 2 * α; ring
  have hprob : bornProb A (V (phaseState θ)) = (‖u₀ + α • u₁‖ ^ 2) / 2 := by
    rw [bornProb_apply, hvec, norm_smul, norm_div, norm_one, norm_complex_sqrt_two, mul_pow,
      div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnorm_add : ‖u₀ + α • u₁‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * (α * ⟪u₀, u₁⟫_ℂ).re + ‖u₁‖ ^ 2 := by
    have h1 := norm_add_sq (𝕜 := ℂ) u₀ (α • u₁)
    rwa [inner_smul_right, norm_smul, norm_exp_I_pi_mul θ, one_mul] at h1
  rw [hprob, hnorm_add, re_exp_I_pi_mul_complex θ ⟪u₀, u₁⟫_ℂ, krausPhaseCenter_def,
    krausPhaseRadius_def, krausPhaseShift_def]
  change (‖u₀‖ ^ 2 +
        2 * (‖⟪u₀, u₁⟫_ℂ‖ * Real.cos (Real.pi * (θ - -Complex.arg ⟪u₀, u₁⟫_ℂ / Real.pi))) +
        ‖u₁‖ ^ 2) / 2 =
      (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2) / 2 +
        ‖⟪u₀, u₁⟫_ℂ‖ * Real.cos (Real.pi * (θ - -Complex.arg ⟪u₀, u₁⟫_ℂ / Real.pi))
  ring

/-- For any quantum measurement `M : QuantumMeasurement ι H` and isometric qubit embedding
`V : Qubit →ₗᵢ[ℂ] H`, the mean outcome weights `krausPhaseCenter (M.op x) V` are summable. -/
theorem summable_krausPhaseCenter (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) :
    Summable (fun x : ι ↦ krausPhaseCenter (M.op x) V) :=
  ((M.summable_sq (V ketUp)).add (M.summable_sq (V ketDown))).div_const 2

/-- Completeness of the Kraus phase centers: `∑' x : ι, krausPhaseCenter (M.op x) V = 1`. -/
theorem tsum_krausPhaseCenter_eq_one (M : QuantumMeasurement ι H) (V : Qubit →ₗᵢ[ℂ] H) :
    ∑' x : ι, krausPhaseCenter (M.op x) V = 1 := by
  have hup : HasSum (fun x : ι ↦ ‖M.op x (V ketUp)‖ ^ 2) 1 := by
    have h1 := (M.summable_sq (V ketUp)).hasSum
    rwa [M.complete (V ketUp), V.norm_map ketUp, norm_ketUp, one_pow] at h1
  have hdown : HasSum (fun x : ι ↦ ‖M.op x (V ketDown)‖ ^ 2) 1 := by
    have h2 := (M.summable_sq (V ketDown)).hasSum
    rwa [M.complete (V ketDown), V.norm_map ketDown, norm_ketDown, one_pow] at h2
  simp only [krausPhaseCenter_def]
  rw [((hup.add hdown).div_const 2).tsum_eq]; norm_num

/-- Finite-outcome completeness of the Kraus phase centers:
`∑ x : ι, krausPhaseCenter (M.op x) V = 1`. -/
theorem sum_krausPhaseCenter_eq_one [Fintype ι] (M : QuantumMeasurement ι H)
    (V : Qubit →ₗᵢ[ℂ] H) : ∑ x : ι, krausPhaseCenter (M.op x) V = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional ι), tsum_krausPhaseCenter_eq_one]

end KrausPhaseDecomposition

/-! ### 4. Rank-one projections, qubit readout distributions, and projective measurements -/

/-- The rank-one operator `|v⟩⟨v|` on a complex inner product space, defined via Mathlib's
canonical `InnerProductSpace.rankOne ℂ v v`. -/
noncomputable def rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ v v

theorem rankOneProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : H) :
    rankOneProj v = InnerProductSpace.rankOne ℂ v v := by rfl

@[simp, grind =]
theorem rankOneProj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v u : H) : rankOneProj v u = ⟪v, u⟫_ℂ • v :=
  InnerProductSpace.rankOne_apply v v u

/-- For a unit quantum state `v`, the Born rule probability of `rankOneProj v` on `ψ` equals
`‖⟪v, ψ⟫_ℂ‖²`. -/
theorem bornProb_rankOneProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : H} (hv : IsQuantumState v) (ψ : H) :
    bornProb (rankOneProj v) ψ = ‖⟪v, ψ⟫_ℂ‖ ^ 2 := by
  simp [norm_smul, hv.norm_eq_one]

/-- For any unit quantum state `v`, `rankOneProj v` is an orthogonal projection. -/
theorem isOrthogonalProjection_rankOneProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : H} (hv : IsQuantumState v) :
    IsOrthogonalProjection (rankOneProj v) := by
  rw [isOrthogonalProjection_iff]
  refine ⟨fun u w ↦ ?_, fun u ↦ ?_⟩
  · simp only [rankOneProj_apply, inner_smul_left, inner_smul_right]
    rw [← inner_conj_symm u v]; ring
  · simp [rankOneProj_apply, inner_self_eq_norm_sq_to_K, hv.norm_eq_one]

/-- Experimental NV spin readout probability distribution with contrast `a` and background `b`:
`p(x = 0) = a cos²(π (θ - φ) / 2) + b` and `p(x = 1) = a sin²(π (θ - φ) / 2) + b`. -/
noncomputable def expMeasProb (a b θ φ : ℝ) (x : Fin 2) : ℝ :=
  if x = 0 then a * Real.cos (Real.pi * (θ - φ) / 2) ^ 2 + b
  else a * Real.sin (Real.pi * (θ - φ) / 2) ^ 2 + b

theorem expMeasProb_def (a b θ φ : ℝ) (x : Fin 2) :
    expMeasProb a b θ φ x =
      if x = 0 then a * Real.cos (Real.pi * (θ - φ) / 2) ^ 2 + b
      else a * Real.sin (Real.pi * (θ - φ) / 2) ^ 2 + b := by rfl

@[simp, grind =] theorem expMeasProb_zero (a b θ φ : ℝ) :
    expMeasProb a b θ φ 0 = a * Real.cos (Real.pi * (θ - φ) / 2) ^ 2 + b := by rfl
@[simp, grind =] theorem expMeasProb_one (a b θ φ : ℝ) :
    expMeasProb a b θ φ 1 = a * Real.sin (Real.pi * (θ - φ) / 2) ^ 2 + b := by rfl

/-- Ideal equatorial projective measurement probability mass function
`p(x; θ) = cos²((π / 2) (θ - φ + x))` for `x ∈ {0, 1}`. -/
noncomputable def optMeasProb (θ φ : ℝ) (x : Fin 2) : ℝ :=
  Real.cos (Real.pi / 2 * (θ - φ + (x.val : ℝ))) ^ 2

theorem optMeasProb_def (θ φ : ℝ) (x : Fin 2) :
    optMeasProb θ φ x = Real.cos (Real.pi / 2 * (θ - φ + (x.val : ℝ))) ^ 2 := by rfl

@[simp, grind =] theorem optMeasProb_zero (θ φ : ℝ) :
    optMeasProb θ φ 0 = Real.cos (Real.pi * (θ - φ) / 2) ^ 2 := by
  rw [optMeasProb_def]; congr 2; simp; ring

@[simp, grind =] theorem optMeasProb_one (θ φ : ℝ) :
    optMeasProb θ φ 1 = Real.sin (Real.pi * (θ - φ) / 2) ^ 2 := by
  rw [optMeasProb_def]
  have harg : Real.pi / 2 * (θ - φ + ((1 : Fin 2).val : ℝ)) =
      Real.pi * (θ - φ) / 2 + Real.pi / 2 := by simp; ring
  rw [harg, Real.cos_add_pi_div_two, neg_sq]

theorem optMeasProb_nonneg (θ φ : ℝ) (x : Fin 2) : 0 ≤ optMeasProb θ φ x := sq_nonneg _

@[simp, grind =] theorem expMeasProb_one_zero (θ φ : ℝ) (x : Fin 2) :
    expMeasProb 1 0 θ φ x = optMeasProb θ φ x := by fin_cases x <;> simp

/-- The ideal two-outcome measurement probabilities sum to `1`. -/
theorem optMeasProb_add (θ φ : ℝ) : optMeasProb θ φ 0 + optMeasProb θ φ 1 = 1 := by
  rw [optMeasProb_zero, optMeasProb_one, Real.cos_sq_add_sin_sq]

/-- General two-outcome projective measurement probability distribution on `|θ⟩`:
`p(x = 0) = Φ cos(π (θ - φ)) + 1 / 2` and `p(x = 1) = 1 / 2 - Φ cos(π (θ - φ))`. -/
noncomputable def genMeasProb (Φ φ θ : ℝ) (x : Fin 2) : ℝ :=
  if x = 0 then Φ * Real.cos (Real.pi * (θ - φ)) + 1 / 2
  else 1 / 2 - Φ * Real.cos (Real.pi * (θ - φ))

theorem genMeasProb_def (Φ φ θ : ℝ) (x : Fin 2) :
    genMeasProb Φ φ θ x =
      if x = 0 then Φ * Real.cos (Real.pi * (θ - φ)) + 1 / 2
      else 1 / 2 - Φ * Real.cos (Real.pi * (θ - φ)) := by rfl

@[simp, grind =] theorem genMeasProb_zero (Φ φ θ : ℝ) :
    genMeasProb Φ φ θ 0 = Φ * Real.cos (Real.pi * (θ - φ)) + 1 / 2 := by rfl
@[simp, grind =] theorem genMeasProb_one (Φ φ θ : ℝ) :
    genMeasProb Φ φ θ 1 = 1 / 2 - Φ * Real.cos (Real.pi * (θ - φ)) := by rfl

/-- For `0 ≤ Φ ≤ 1 / 2`, `genMeasProb Φ φ θ x` is non-negative for both outcomes `x ∈ {0, 1}`. -/
theorem genMeasProb_nonneg {Φ : ℝ} (hΦ₀ : 0 ≤ Φ) (hΦ₁ : Φ ≤ 1 / 2) (φ θ : ℝ) (x : Fin 2) :
    0 ≤ genMeasProb Φ φ θ x := by
  fin_cases x
  · rw [Fin.zero_eta, genMeasProb_zero]; nlinarith [Real.neg_one_le_cos (Real.pi * (θ - φ))]
  · rw [Fin.mk_one, genMeasProb_one]; nlinarith [Real.cos_le_one (Real.pi * (θ - φ))]

/-- The general two-outcome measurement probabilities sum to `1`. -/
theorem genMeasProb_sum (Φ φ θ : ℝ) : genMeasProb Φ φ θ 0 + genMeasProb Φ φ θ 1 = 1 := by
  rw [genMeasProb_zero, genMeasProb_one]; ring

/-- At maximum visibility `Φ = 1 / 2`, `genMeasProb (1 / 2) φ θ` coincides with
`optMeasProb θ φ`. -/
theorem genMeasProb_half_eq_optMeasProb (φ θ : ℝ) (x : Fin 2) :
    genMeasProb (1 / 2) φ θ x = optMeasProb θ φ x := by
  have hcos : Real.cos (Real.pi * (θ - φ)) = 2 * Real.cos (Real.pi * (θ - φ) / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (Real.pi * (θ - φ) / 2)
    rwa [show 2 * (Real.pi * (θ - φ) / 2) = Real.pi * (θ - φ) by ring] at h
  fin_cases x
  · change genMeasProb (1 / 2) φ θ 0 = optMeasProb θ φ 0
    rw [genMeasProb_zero, optMeasProb_zero, hcos]; ring
  · change genMeasProb (1 / 2) φ θ 1 = optMeasProb θ φ 1
    rw [genMeasProb_one, optMeasProb_one, hcos, Real.sin_sq]; ring

/-- Convex decomposition of `genMeasProb Φ φ θ` into weight `2 Φ` on `optMeasProb θ φ` and weight
`1 - 2 Φ` on the uniform coin `(1 / 2, 1 / 2)`. -/
theorem genMeasProb_convex_decomp (Φ φ θ : ℝ) (x : Fin 2) :
    genMeasProb Φ φ θ x = (2 * Φ) * optMeasProb θ φ x + (1 - 2 * Φ) * (1 / 2) := by
  fin_cases x
  · change genMeasProb Φ φ θ 0 = (2 * Φ) * optMeasProb θ φ 0 + (1 - 2 * Φ) * (1 / 2)
    rw [← genMeasProb_half_eq_optMeasProb φ θ 0, genMeasProb_zero, genMeasProb_zero]; ring
  · change genMeasProb Φ φ θ 1 = (2 * Φ) * optMeasProb θ φ 1 + (1 - 2 * Φ) * (1 / 2)
    rw [← genMeasProb_half_eq_optMeasProb φ θ 1, genMeasProb_one, genMeasProb_one]; ring

/-- Projective measurement representation on `Qubit`: for every unit vector `ψ ∈ ℂ²`, there exist
`Φ ∈ [0, 1 / 2]` and `φ ∈ ℝ` such that for all `θ ∈ ℝ`, `‖⟪ψ, phaseState θ⟫_ℂ‖²` equals
`genMeasProb Φ φ θ 0` and `1 - ‖⟪ψ, phaseState θ⟫_ℂ‖²` equals `genMeasProb Φ φ θ 1`. -/
theorem exists_genMeasProb_of_unit_qubit (ψ : Qubit) (hψ : ‖ψ‖ = 1) :
    ∃ Φ φ : ℝ, 0 ≤ Φ ∧ Φ ≤ 1 / 2 ∧
      ∀ θ : ℝ,
        ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 = genMeasProb Φ φ θ 0 ∧
        1 - ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 = genMeasProb Φ φ θ 1 := by
  have hstate : IsQuantumState ψ := (isQuantumState_iff ψ).mpr hψ
  let A : Qubit →L[ℂ] Qubit := rankOneProj ψ
  let V : Qubit →ₗᵢ[ℂ] Qubit := LinearIsometry.id
  have hcenter : krausPhaseCenter A V = 1 / 2 := by
    rw [krausPhaseCenter_def]
    have h0 : ‖A (V ketUp)‖ = ‖ψ 0‖ := by
      simp only [A, V, LinearIsometry.id_apply, rankOneProj_apply, norm_smul, hψ, mul_one]
      rw [← inner_conj_symm (𝕜 := ℂ) ψ ketUp, Complex.norm_conj, inner_ketUp]
    have h1 : ‖A (V ketDown)‖ = ‖ψ 1‖ := by
      simp only [A, V, LinearIsometry.id_apply, rankOneProj_apply, norm_smul, hψ, mul_one]
      rw [← inner_conj_symm (𝕜 := ℂ) ψ ketDown, Complex.norm_conj, inner_ketDown]
    have hsq : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
      have hsq1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq1
    rw [h0, h1, hsq]
  refine ⟨krausPhaseRadius A V, krausPhaseShift A V, krausPhaseRadius_nonneg A V,
    (krausPhaseRadius_le_center A V).trans_eq hcenter, fun θ ↦ ?_⟩
  have hmain :
      ‖⟪ψ, phaseState θ⟫_ℂ‖ ^ 2 =
        1 / 2 + krausPhaseRadius A V * Real.cos (Real.pi * (θ - krausPhaseShift A V)) := by
    rw [← bornProb_rankOneProj hstate (phaseState θ)]
    simpa [A, V, hcenter] using bornProb_comp_phaseState_eq A V θ
  exact ⟨by rw [hmain, genMeasProb_zero]; ring, by rw [hmain, genMeasProb_one]; ring⟩

/-- The projective computational-basis (`Z`-basis) quantum measurement `{|↑⟩⟨↑|, |↓⟩⟨↓|}` on
`Qubit`. -/
noncomputable def zBasisMeasurement : QuantumMeasurement (Fin 2) Qubit :=
  QuantumMeasurement.ofFintype
    (fun x ↦ if x = 0 then rankOneProj ketUp else rankOneProj ketDown)
    (fun ψ ↦ by
      rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq ψ, Fin.sum_univ_two]; simp [norm_smul])

@[simp, grind =] theorem zBasisMeasurement_op_zero :
    zBasisMeasurement.op 0 = rankOneProj ketUp := by simp [zBasisMeasurement]
@[simp, grind =] theorem zBasisMeasurement_op_one :
    zBasisMeasurement.op 1 = rankOneProj ketDown := by simp [zBasisMeasurement]

/-- `zBasisMeasurement` is a projective quantum measurement. -/
theorem isProjectiveMeasurement_zBasisMeasurement :
    IsProjectiveMeasurement zBasisMeasurement := by
  rw [isProjectiveMeasurement_iff]; intro x; fin_cases x
  · rw [Fin.zero_eta, zBasisMeasurement_op_zero]
    exact isOrthogonalProjection_rankOneProj isQuantumState_ketUp
  · rw [Fin.mk_one, zBasisMeasurement_op_one]
    exact isOrthogonalProjection_rankOneProj isQuantumState_ketDown

/-- Born probability of `zBasisMeasurement` outcome `0` (`|↑⟩`) on `rotatedPhaseState θ φ`. -/
theorem bornProb_zBasisMeasurement_rotatedPhaseState_zero (θ φ : ℝ) :
    bornProb (zBasisMeasurement.op 0) (rotatedPhaseState θ φ) = optMeasProb θ φ 1 := by
  rw [zBasisMeasurement_op_zero, bornProb_rankOneProj isQuantumState_ketUp, inner_ketUp,
    norm_sq_rotatedPhaseState_zero, optMeasProb_one]

/-- Born probability of `zBasisMeasurement` outcome `1` (`|↓⟩`) on `rotatedPhaseState θ φ`. -/
theorem bornProb_zBasisMeasurement_rotatedPhaseState_one (θ φ : ℝ) :
    bornProb (zBasisMeasurement.op 1) (rotatedPhaseState θ φ) = optMeasProb θ φ 0 := by
  rw [zBasisMeasurement_op_one, bornProb_rankOneProj isQuantumState_ketDown, inner_ketDown,
    norm_sq_rotatedPhaseState_one, optMeasProb_zero]

/-- For every phase parameter `θ ∈ ℝ`, `zBasisMeasurement` satisfies the non-eigenstate randomness
condition on `phaseState θ`. -/
theorem isNonEigenstateMeasurement_zBasisMeasurement_phaseState (θ : ℝ) :
    IsNonEigenstateMeasurement zBasisMeasurement (phaseState θ) := by
  rw [isProjectiveMeasurement_zBasisMeasurement.isNonEigenstateMeasurement_iff_bornProb_lt_one
    (isQuantumState_phaseState θ)]
  intro x; fin_cases x
  · rw [Fin.zero_eta, zBasisMeasurement_op_zero, bornProb_rankOneProj isQuantumState_ketUp,
      inner_ketUp, phaseState_zero, norm_div, norm_one, norm_complex_sqrt_two, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [Fin.mk_one, zBasisMeasurement_op_one, bornProb_rankOneProj isQuantumState_ketDown,
      inner_ketDown, phaseState_one, norm_div, norm_exp_I_pi_mul, norm_complex_sqrt_two, div_pow,
      one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

private theorem exp_I_pi_add_one (φ : ℝ) :
    Complex.exp (Complex.I * Real.pi * ((φ + 1 : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * Real.pi * (φ : ℂ)) := by
  have hsplit : Complex.I * Real.pi * ((φ + 1 : ℝ) : ℂ) =
      Complex.I * Real.pi * (φ : ℂ) + Real.pi * Complex.I := by push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Equatorial phase projective measurement `{|φ⟩⟨φ|, |φ + 1⟩⟨φ + 1|}` on `Qubit`, realizing the
optimal two-outcome distribution `optMeasProb θ φ` directly on `phaseState θ`. -/
noncomputable def phiMeasurement (φ : ℝ) : QuantumMeasurement (Fin 2) Qubit :=
  QuantumMeasurement.ofFintype
    (fun x ↦ if x = 0 then rankOneProj (phaseState φ) else rankOneProj (phaseState (φ + 1)))
    (fun ψ ↦ by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, rankOneProj_apply, norm_smul,
        norm_phaseState, mul_one]
      let a : ℂ := ψ 0
      let w : ℂ := (starRingEnd ℂ) (Complex.exp (Complex.I * Real.pi * (φ : ℂ)))
      let b : ℂ := w * ψ 1
      have ha_ip : ⟪phaseState φ, ψ⟫_ℂ = (a + b) / Real.sqrt 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, phaseState_zero, phaseState_one]
        simp [RCLike.inner_apply, a, b, w]; ring
      have hb_ip : ⟪phaseState (φ + 1), ψ⟫_ℂ = (a - b) / Real.sqrt 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, phaseState_zero, phaseState_one, exp_I_pi_add_one]
        simp [RCLike.inner_apply, a, b, w]; ring
      have hw : ‖w‖ = 1 := by simp [w, norm_exp_I_pi_mul]
      rw [ha_ip, hb_ip, norm_div, norm_div, norm_complex_sqrt_two, div_pow, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hb_norm : ‖b‖ ^ 2 = ‖ψ 1‖ ^ 2 := by simp [b, hw]
      rw [hb_norm, EuclideanSpace.norm_sq_eq ψ, Fin.sum_univ_two]
      change ((‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 + 2 * (a * (starRingEnd ℂ) b).re) / 2) +
          ((‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 - 2 * (a * (starRingEnd ℂ) b).re) / 2) = ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2
      ring)

@[simp, grind =] theorem phiMeasurement_op_zero (φ : ℝ) :
    (phiMeasurement φ).op 0 = rankOneProj (phaseState φ) := by simp [phiMeasurement]
@[simp, grind =] theorem phiMeasurement_op_one (φ : ℝ) :
    (phiMeasurement φ).op 1 = rankOneProj (phaseState (φ + 1)) := by simp [phiMeasurement]

/-- `phiMeasurement φ` is a projective quantum measurement for every `φ ∈ ℝ`. -/
theorem isProjectiveMeasurement_phiMeasurement (φ : ℝ) :
    IsProjectiveMeasurement (phiMeasurement φ) := by
  rw [isProjectiveMeasurement_iff]; intro x; fin_cases x
  · rw [Fin.zero_eta, phiMeasurement_op_zero]
    exact isOrthogonalProjection_rankOneProj (isQuantumState_phaseState φ)
  · rw [Fin.mk_one, phiMeasurement_op_one]
    exact isOrthogonalProjection_rankOneProj (isQuantumState_phaseState (φ + 1))

/-- Born rule probability of `phiMeasurement φ` on `phaseState θ`: outcome `x ∈ {0, 1}` occurs
with exact probability `optMeasProb θ φ x`. -/
theorem bornProb_phiMeasurement_phaseState (φ θ : ℝ) (x : Fin 2) :
    bornProb ((phiMeasurement φ).op x) (phaseState θ) = optMeasProb θ φ x := by
  have hexp_conj :
      Complex.exp (Complex.I * Real.pi * (θ : ℂ)) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * Real.pi * (φ : ℂ))) =
        Complex.exp (Complex.I * Real.pi * ((θ : ℂ) - (φ : ℂ))) := by
    have hconj : (starRingEnd ℂ) (Complex.exp (Complex.I * Real.pi * (φ : ℂ))) =
        Complex.exp (-(Complex.I * Real.pi * (φ : ℂ))) := by
      rw [← Complex.exp_conj]; congr 1; simp
    rw [hconj, ← Complex.exp_add]; congr 1; ring
  have hinv : (1 / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, sq, sq_complex_sqrt_two]
  fin_cases x
  · rw [Fin.zero_eta, phiMeasurement_op_zero, bornProb_rankOneProj (isQuantumState_phaseState φ)]
    have hip : ⟪phaseState φ, phaseState θ⟫_ℂ = rotatedPhaseState θ φ 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, phaseState_zero, phaseState_one, phaseState_zero,
        phaseState_one, rotatedPhaseState_one]
      simp only [RCLike.inner_apply, map_div₀, map_one, Complex.conj_ofReal]
      linear_combination (1 + Complex.exp (Complex.I * Real.pi * ↑θ) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * Real.pi * ↑φ))) * hinv +
        (1 / 2 : ℂ) * hexp_conj
    rw [hip, norm_sq_rotatedPhaseState_one, optMeasProb_zero]
  · rw [Fin.mk_one, phiMeasurement_op_one,
      bornProb_rankOneProj (isQuantumState_phaseState (φ + 1))]
    have hip : ⟪phaseState (φ + 1), phaseState θ⟫_ℂ = rotatedPhaseState θ φ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, phaseState_zero, phaseState_one, phaseState_zero,
        phaseState_one, exp_I_pi_add_one, rotatedPhaseState_zero]
      simp only [RCLike.inner_apply, map_div₀, map_one, map_neg, Complex.conj_ofReal]
      linear_combination (1 - Complex.exp (Complex.I * Real.pi * ↑θ) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * Real.pi * ↑φ))) * hinv -
        (1 / 2 : ℂ) * hexp_conj
    rw [hip, norm_sq_rotatedPhaseState_zero, optMeasProb_one]

/-! ### 5. Matrix-Defined NV Readout Measurement, Bloch Chordal Distance, and Sharpness Witnesses -/

/-- Continuous linear map on `Qubit` induced by a `2 × 2` complex matrix `A`. -/
private noncomputable def qubitMatrixCLM (A : Matrix (Fin 2) (Fin 2) ℂ) : Qubit →L[ℂ] Qubit :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

private theorem qubitMatrixCLM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Qubit) :
    qubitMatrixCLM A ψ = (WithLp.equiv 2 (Fin 2 → ℂ)).symm (A.mulVec ψ) := by
  rfl

/-- Matrix-defined NV readout measurement `{X^φ_0, X^φ_1} = {|↓⟩⟨↓| U^{π/2}_φ, |↑⟩⟨↑| U^{π/2}_φ}`
matching lines 393–395 of `arXiv:2603.00401v3`. -/
noncomputable def nvReadoutMeasurement (φ : ℝ) : QuantumMeasurement (Fin 2) Qubit :=
  QuantumMeasurement.ofFintype
    (fun x ↦ if x = 0 then (rankOneProj ketDown).comp (qubitMatrixCLM (piHalfPulse φ))
             else (rankOneProj ketUp).comp (qubitMatrixCLM (piHalfPulse φ)))
    (fun ψ ↦ by
      let z : ℂ := Complex.exp (-Complex.I * Real.pi * φ)
      have hz : ‖z‖ = 1 := by
        dsimp [z]
        rw [show -Complex.I * Real.pi * (φ : ℂ) = ((-Real.pi * φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-Real.pi * φ)
      have h0 : qubitMatrixCLM (piHalfPulse φ) ψ 0 = (ψ 0 - z * ψ 1) / Real.sqrt 2 := by
        simp [qubitMatrixCLM_apply, piHalfPulse, dotProduct, Fin.sum_univ_two, z]; ring
      have h1 : qubitMatrixCLM (piHalfPulse φ) ψ 1 = (ψ 0 + z * ψ 1) / Real.sqrt 2 := by
        simp [qubitMatrixCLM_apply, piHalfPulse, dotProduct, Fin.sum_univ_two, z]; ring
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, ContinuousLinearMap.comp_apply,
        rankOneProj_apply, norm_smul, norm_ketDown, norm_ketUp, mul_one, inner_ketDown, inner_ketUp,
        h0, h1, norm_div, norm_complex_sqrt_two, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq ψ, Fin.sum_univ_two]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
        Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, hz,
        one_mul]
      ring)

/-- Born probability of the matrix-defined NV readout measurement `nvReadoutMeasurement φ` on
`phaseState θ` equals `optMeasProb θ φ x`. -/
theorem bornProb_nvReadoutMeasurement_phaseState (φ θ : ℝ) (x : Fin 2) :
    bornProb ((nvReadoutMeasurement φ).op x) (phaseState θ) = optMeasProb θ φ x := by
  have hrot : qubitMatrixCLM (piHalfPulse φ) (phaseState θ) = rotatedPhaseState θ φ := by
    ext i
    have h := congrFun (piHalfPulse_mulVec_phaseState θ φ) i
    simpa [qubitMatrixCLM_apply] using h
  fin_cases x
  · simp only [Fin.zero_eta, nvReadoutMeasurement, QuantumMeasurement.ofFintype_op, ↓reduceIte,
      bornProb_apply, ContinuousLinearMap.comp_apply, hrot]
    rw [← bornProb_apply, bornProb_rankOneProj isQuantumState_ketDown, inner_ketDown,
      norm_sq_rotatedPhaseState_one, optMeasProb_zero]
  · simp only [Fin.mk_one, nvReadoutMeasurement, QuantumMeasurement.ofFintype_op, Fin.reduceEq,
      ↓reduceIte, bornProb_apply, ContinuousLinearMap.comp_apply, hrot]
    rw [← bornProb_apply, bornProb_rankOneProj isQuantumState_ketUp, inner_ketUp,
      norm_sq_rotatedPhaseState_zero, optMeasProb_one]

/-- Squared Bloch-sphere chordal distance between equatorial phase states equals `antipodalDist²`:
`1 - |⟨θ₁ | θ₂⟩|² = antipodalDist θ₁ θ₂ ^ 2`. -/
theorem bloch_chord_dist_sq (θ₁ θ₂ : ℝ) :
    1 - ‖⟪phaseState θ₁, phaseState θ₂⟫_ℂ‖ ^ 2 = antipodalDist θ₁ θ₂ ^ 2 := by
  have h1 : ‖⟪phaseState θ₁, phaseState θ₂⟫_ℂ‖ ^ 2 = Real.cos (Real.pi * (θ₂ - θ₁) / 2) ^ 2 := by
    rw [← bornProb_rankOneProj (isQuantumState_phaseState θ₁), ← phiMeasurement_op_zero θ₁,
      bornProb_phiMeasurement_phaseState θ₁ θ₂ 0, optMeasProb_zero]
  rw [h1, antipodalDist_sq, show Real.pi * (θ₂ - θ₁) / 2 = -(Real.pi * (θ₁ - θ₂) / 2) by ring,
    Real.cos_neg]
  linarith [Real.sin_sq_add_cos_sq (Real.pi * (θ₁ - θ₂) / 2)]

/-- Bloch-sphere chordal distance between equatorial phase states equals `antipodalDist`:
`√(1 - |⟨θ₁ | θ₂⟩|²) = antipodalDist θ₁ θ₂`. -/
theorem bloch_chord_dist (θ₁ θ₂ : ℝ) :
    Real.sqrt (1 - ‖⟪phaseState θ₁, phaseState θ₂⟫_ℂ‖ ^ 2) = antipodalDist θ₁ θ₂ := by
  rw [bloch_chord_dist_sq, Real.sqrt_sq (antipodalDist_nonneg θ₁ θ₂)]

/-- Single-outcome Hermitian non-projective measurement `{σ_x}` on `Qubit`, witnessing that
non-eigenstate condition `(M2)` alone does not imply `bornProb < 1` without
`IsProjectiveMeasurement` (lines 265, 276 of `arXiv:2603.00401v3`). -/
noncomputable def pauliXMeasurement : QuantumMeasurement (Fin 1) Qubit :=
  QuantumMeasurement.ofFintype (fun _ ↦ qubitMatrixCLM pauliX) (fun ψ ↦ by
    rw [Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [qubitMatrixCLM_apply, pauliX_eq_matrix, dotProduct, Fin.sum_univ_two, add_comm])

/-- Every operator in `pauliXMeasurement` is Hermitian (symmetric). -/
theorem pauliXMeasurement_isHermitian (x : Fin 1) (u v : Qubit) :
    ⟪pauliXMeasurement.op x u, v⟫_ℂ = ⟪u, pauliXMeasurement.op x v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [pauliXMeasurement, qubitMatrixCLM_apply, pauliX_eq_matrix, dotProduct,
    Fin.sum_univ_two, RCLike.inner_apply, add_comm]

/-- Counterexample (forward direction of unprojected `(M2)` equivalence, lines 265, 276):
`pauliXMeasurement` is Hermitian and satisfies `IsNonEigenstateMeasurement` on `ketUp`, yet
produces outcome `0` deterministically with Born probability `1`. -/
theorem pauliXMeasurement_nonEigenstate_yet_prob_one :
    IsNonEigenstateMeasurement pauliXMeasurement ketUp ∧
      bornProb (pauliXMeasurement.op 0) ketUp = 1 := by
  constructor
  · rw [isNonEigenstateMeasurement_iff]
    intro x c hc heig
    have h0 := congrFun (congrArg WithLp.ofLp heig) 0
    simp [pauliXMeasurement, qubitMatrixCLM_apply, pauliX_eq_matrix, dotProduct,
      Fin.sum_univ_two] at h0
    exact hc h0.symm
  · rw [bornProb_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [pauliXMeasurement, qubitMatrixCLM_apply, pauliX_eq_matrix, dotProduct, Fin.sum_univ_two]

/-- Two-outcome Hermitian non-projective measurement `{(1 / √2) I, (1 / √2) I}` on `Qubit`,
witnessing that `∀ x, bornProb < 1` does not imply `(M2)` without `IsProjectiveMeasurement`
(lines 265, 276 of `arXiv:2603.00401v3`). -/
noncomputable def scaledIdMeasurement : QuantumMeasurement (Fin 2) Qubit :=
  QuantumMeasurement.ofFintype
    (fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Qubit)
    (fun ψ ↦ by
      rw [Fin.sum_univ_two]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
        mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring)

/-- Every operator in `scaledIdMeasurement` is Hermitian (symmetric). -/
theorem scaledIdMeasurement_isHermitian (x : Fin 2) (u v : Qubit) :
    ⟪scaledIdMeasurement.op x u, v⟫_ℂ = ⟪u, scaledIdMeasurement.op x v⟫_ℂ := by
  simp [scaledIdMeasurement, inner_smul_left, inner_smul_right]

/-- Counterexample (reverse direction of unprojected `(M2)` equivalence, lines 265, 276):
`scaledIdMeasurement` is Hermitian and gives every outcome Born probability `1 / 2 < 1` on `ketUp`,
yet `ketUp` is an eigenstate of every measurement operator (so `IsNonEigenstateMeasurement`
fails). -/
theorem scaledIdMeasurement_prob_lt_one_yet_eigenstate :
    ¬ IsNonEigenstateMeasurement scaledIdMeasurement ketUp ∧
      ∀ x : Fin 2, bornProb (scaledIdMeasurement.op x) ketUp < 1 := by
  constructor
  · intro hne
    have hne' := (isNonEigenstateMeasurement_iff scaledIdMeasurement ketUp).mp hne
    have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact hne' 0 ((1 / Real.sqrt 2 : ℝ) : ℂ) hc (by simp [scaledIdMeasurement])
  · intro x
    simp only [scaledIdMeasurement, QuantumMeasurement.ofFintype_op, bornProb_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      norm_ketUp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Three-outcome Hermitian symmetric trine POVM on `Qubit` with Kraus operators
`M_k = √(2 / 3) |2k / 3⟩⟨2k / 3|` (`k ∈ Fin 3`), refuting Appendix line 536's remark that any
qubit POVM with more than two outcomes has extra outcomes independent of `θ`. -/
noncomputable def trineMeasurement : QuantumMeasurement (Fin 3) Qubit :=
  QuantumMeasurement.ofFintype
    (fun k ↦ ((Real.sqrt (2 / 3) : ℝ) : ℂ) • rankOneProj (phaseState (2 * (k.val : ℝ) / 3)))
    (fun ψ ↦ by
      have hterm : ∀ φ : ℝ,
          ‖(((Real.sqrt (2 / 3) : ℝ) : ℂ) • rankOneProj (phaseState φ)) ψ‖ ^ 2 =
            (1 / 3 : ℝ) * (‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2) +
              (2 / 3 : ℝ) * (Real.cos (Real.pi * φ) * (ψ 0 * (starRingEnd ℂ) (ψ 1)).re -
                Real.sin (Real.pi * φ) * (ψ 0 * (starRingEnd ℂ) (ψ 1)).im) := by
        intro φ
        rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), rankOneProj_apply, norm_smul,
          norm_phaseState, mul_one]
        let z : ℂ := Complex.exp (Complex.I * Real.pi * (φ : ℂ))
        have hip : ⟪phaseState φ, ψ⟫_ℂ =
            (ψ 0 + (starRingEnd ℂ) z * ψ 1) / Real.sqrt 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two, phaseState_zero, phaseState_one]
          simp only [RCLike.inner_apply, map_div₀, map_one, Complex.conj_ofReal, z]
          ring
        have hnorm_z : ‖(starRingEnd ℂ) z‖ = 1 := by simp [z, norm_exp_I_pi_mul]
        have hsq : ‖⟪phaseState φ, ψ⟫_ℂ‖ ^ 2 =
            (‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 + 2 * (ψ 0 * (z * (starRingEnd ℂ) (ψ 1))).re) / 2 := by
          rw [hip, norm_div, norm_complex_sqrt_two, div_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Complex.normSq_eq_norm_sq,
            Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul,
            hnorm_z, one_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hre : (ψ 0 * (z * (starRingEnd ℂ) (ψ 1))).re =
            Real.cos (Real.pi * φ) * (ψ 0 * (starRingEnd ℂ) (ψ 1)).re -
              Real.sin (Real.pi * φ) * (ψ 0 * (starRingEnd ℂ) (ψ 1)).im := by
          rw [show ψ 0 * (z * (starRingEnd ℂ) (ψ 1)) = z * (ψ 0 * (starRingEnd ℂ) (ψ 1)) by ring,
            show z = Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I) by
              dsimp [z]; congr 1; push_cast; ring,
            Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [hsq, hre]; ring
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, hterm]
      have hc0 : Real.cos (Real.pi * (2 * 0 / 3)) = 1 := by simp
      have hs0 : Real.sin (Real.pi * (2 * 0 / 3)) = 0 := by simp
      have hc1 : Real.cos (Real.pi * (2 * 1 / 3)) = -(1 / 2) := by
        rw [show Real.pi * (2 * 1 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      have hs1 : Real.sin (Real.pi * (2 * 1 / 3)) = Real.sqrt 3 / 2 := by
        rw [show Real.pi * (2 * 1 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      have hc2 : Real.cos (Real.pi * (2 * 2 / 3)) = -(1 / 2) := by
        rw [show Real.pi * (2 * 2 / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three]
      have hs2 : Real.sin (Real.pi * (2 * 2 / 3)) = -(Real.sqrt 3 / 2) := by
        rw [show Real.pi * (2 * 2 / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_three]
      rw [hc0, hs0, hc1, hs1, hc2, hs2, EuclideanSpace.norm_sq_eq ψ, Fin.sum_univ_two]
      ring)

/-- Every operator in `trineMeasurement` is Hermitian (symmetric). -/
theorem trineMeasurement_isHermitian (k : Fin 3) (u v : Qubit) :
    ⟪trineMeasurement.op k u, v⟫_ℂ = ⟪u, trineMeasurement.op k v⟫_ℂ := by
  simp only [trineMeasurement, QuantumMeasurement.ofFintype_op, FunLike.coe_smul,
    Pi.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  exact ((isOrthogonalProjection_iff _).mp
    (isOrthogonalProjection_rankOneProj (isQuantumState_phaseState (2 * (k.val : ℝ) / 3)))).1 u v

/-- Exact Born probability of outcome `k ∈ Fin 3` of `trineMeasurement` on `phaseState θ`:
`bornProb (trineMeasurement.op k) (phaseState θ) = (2 / 3) * cos²(π (θ - 2k / 3) / 2)`. -/
theorem bornProb_trineMeasurement_phaseState (k : Fin 3) (θ : ℝ) :
    bornProb (trineMeasurement.op k) (phaseState θ) =
      (2 / 3 : ℝ) * Real.cos (Real.pi * (θ - 2 * (k.val : ℝ) / 3) / 2) ^ 2 := by
  rw [trineMeasurement, QuantumMeasurement.ofFintype_op, bornProb_apply,
    FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), ← bornProb_apply, ← phiMeasurement_op_zero,
    bornProb_phiMeasurement_phaseState, optMeasProb_zero]

/-- Counterexample to Appendix line 536 of `arXiv:2603.00401v3`: `trineMeasurement` is a valid
3-outcome Hermitian qubit POVM (`QuantumMeasurement (Fin 3) Qubit`) for which every single outcome
`k ∈ Fin 3` has strictly `θ`-dependent Born probability (attaining `2 / 3` at `θ = 2k / 3` and `0`
at `θ = 2k / 3 + 1`). -/
theorem trineMeasurement_nonconstant_all_outcomes (k : Fin 3) :
    ∃ θ₁ θ₂ : ℝ,
      bornProb (trineMeasurement.op k) (phaseState θ₁) ≠
        bornProb (trineMeasurement.op k) (phaseState θ₂) := by
  refine ⟨2 * (k.val : ℝ) / 3, 2 * (k.val : ℝ) / 3 + 1, ?_⟩
  rw [bornProb_trineMeasurement_phaseState, bornProb_trineMeasurement_phaseState]
  have h1 : Real.pi * (2 * (k.val : ℝ) / 3 - 2 * (k.val : ℝ) / 3) / 2 = 0 := by ring
  have h2 : Real.pi * (2 * (k.val : ℝ) / 3 + 1 - 2 * (k.val : ℝ) / 3) / 2 = Real.pi / 2 := by ring
  rw [h1, h2, Real.cos_zero, Real.cos_pi_div_two]
  norm_num

end Papers.arxiv_2603_00401

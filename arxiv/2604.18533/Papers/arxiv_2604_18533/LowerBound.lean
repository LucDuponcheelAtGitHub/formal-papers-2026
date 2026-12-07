module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Daniel Stilck França,
   "Hamiltonian dynamics from pure dissipation", arXiv:2604.18533,
   https://arxiv.org/abs/2604.18533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18533.UpperBound
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.Pauli

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Geometric Lower Bound for Purely Dissipative Simulation (Theorems 2 & 3)

Formalizes the Bloch-sphere geometric lower bound for uniform-in-time purely dissipative simulation
of qubit Hamiltonian dynamics: **Theorem 3** (`thm:uniform_qubit_lb`, `main.tex:342-560`)
and **Theorem 2** (`the2`, `main.tex:144-159`) of `arXiv:2604.18533`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2604_18533.sigmaZ`: Pauli-`Z` matrix `σ_z = TauCeti.pauli ![0, 0, 1]`.
- `Papers.arxiv_2604_18533.pauliScalar`, `Papers.arxiv_2604_18533.pauliVec`: complex Pauli
  decomposition `F = a I + u · σ` of any `2 × 2` complex matrix.
- `Papers.arxiv_2604_18533.blochS`, `Papers.arxiv_2604_18533.blochOmega`,
  `Papers.arxiv_2604_18533.blochB`: affine Bloch generator `B = S + [ω ×]` of a purely
  dissipative qubit Lindbladian (Step 1, Eqs. `eq:bloch_generator`–`eq:omega_formula`).
- `Papers.arxiv_2604_18533.rotZ`: `3 × 3` rotation matrix `R_z(θ)` around the `z`-axis.

## Main results

- `Papers.arxiv_2604_18533.pureDissipativeLindbladian_pauli_eq`: exact Bloch action
  `ℒ_D(r · σ) = (B r) · σ`.
- `Papers.arxiv_2604_18533.eucNorm_blochOmega_sq_le`: `|ω|² ≤ m C² (-Tr S)` (Eqs. `maine1`,
  `eq:omega_vs_traceS`).
- `Papers.arxiv_2604_18533.neg_trace_blochS_le_of_uniform`: `-Tr S ≤ 6 ε / T` (Eqs. `maine2`,
  `eq:traceS_upper`).
- `Papers.arxiv_2604_18533.eucNorm_blochOmega_ge_of_uniform`: `|ω| ≥ Θ / (8 T)` (Eqs. `maine3`,
  `eq:omega_lower`).
- `Papers.arxiv_2604_18533.theorem_uniform_qubit_lb`: **Theorem 3** (`thm:uniform_qubit_lb`),
  `T ≥ Θ² / (384 m C² ε) = ‖H‖² t² / (96 m C² ε)`.
- `Papers.arxiv_2604_18533.theorem_2`: **Theorem 2** (`the2`), existential worst-case qubit
  family achieving `T = Ω(‖H‖² t² / (m C² ε))`.
-/

public section

namespace Papers.arxiv_2604_18533

open Matrix Complex Filter Topology

section DetExpBridge

private lemma det_eq_exp_trace_of_entry_hasSum (A E : Matrix (Fin 3) (Fin 3) ℝ)
    (hsum : ∀ i j : Fin 3,
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (E i j)) :
    E.det = Real.exp A.trace := by
  have hE : E = NormedSpace.exp A := by
    ext i j
    exact (hsum i j).unique (Matrix.exp_series_hasSum_exp_apply A i j)
  rw [hE, Matrix.det_exp, Real.exp_eq_exp_ℝ]

end DetExpBridge

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

@[instance_reducible]
private noncomputable def realMat3NormedAlgebraRat :
    NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) :=
  let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.l2OpNormedAlgebraReal
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 3) (Fin 3) ℝ)

@[instance_reducible]
private noncomputable def superop2NormedAlgebraRat : NormedAlgebra ℚ (Superop (Fin 2)) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Superop (Fin 2))

@[instance_reducible]
private noncomputable def mat2NormedAlgebraRat : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin 2) (Fin 2) ℂ)

/-- Euclidean embedding of `Fin 3 → ℝ` into `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def toEuc (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 x

private lemma toEuc_add (x y : Fin 3 → ℝ) : toEuc (x + y) = toEuc x + toEuc y := rfl

private lemma toEuc_sub (x y : Fin 3 → ℝ) : toEuc (x - y) = toEuc x - toEuc y := rfl

private lemma toEuc_smul (c : ℝ) (x : Fin 3 → ℝ) : toEuc (c • x) = c • toEuc x := rfl

private lemma norm_toEuc_sq (x : Fin 3 → ℝ) : ‖toEuc x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [toEuc, dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_toEuc_eq_sqrt_dotProduct (x : Fin 3 → ℝ) : ‖toEuc x‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [← Real.sqrt_sq (norm_nonneg (toEuc x)), norm_toEuc_sq]

private lemma norm_toEuc_mulVec_le (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ‖toEuc (A *ᵥ x)‖ ≤ ‖A‖ * ‖toEuc x‖ := by
  have h1 : toEuc (A *ᵥ x) = Matrix.toEuclideanCLM (𝕜 := ℝ) A (toEuc x) :=
    (Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) A x).symm
  rw [h1, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (toEuc x)

private lemma l2OpNorm_real3_le_of_unit (A : Matrix (Fin 3) (Fin 3) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hunit : ∀ r : Fin 3 → ℝ, ‖toEuc r‖ = 1 → ‖toEuc (A *ᵥ r)‖ ≤ c) :
    ‖A‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let r : Fin 3 → ℝ := (‖x‖⁻¹ • x).ofLp
    have hr : ‖toEuc r‖ = 1 := by
      have hto : toEuc r = ‖x‖⁻¹ • x := rfl
      rw [hto, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) A x = ‖x‖ • toEuc (A *ᵥ r) := by
      have hto : toEuc r = ‖x‖⁻¹ • x := rfl
      have hto2 : toEuc (A *ᵥ r) = Matrix.toEuclideanCLM (𝕜 := ℝ) A (toEuc r) :=
        (Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) A r).symm
      rw [hto2, hto, map_smul, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    rw [hmul, norm_smul, Real.norm_of_nonneg hxpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hunit r hr) hxpos.le

private lemma l2OpNorm_le_one_of_mem_unitaryGroup_real {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℝ) : ‖U‖ ≤ 1 := by
  refine l2OpNorm_real3_le_of_unit U zero_le_one fun r hr ↦ ?_
  have hU_mul : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hdot : (U *ᵥ r) ⬝ᵥ (U *ᵥ r) = r ⬝ᵥ r := by
    calc (U *ᵥ r) ⬝ᵥ (U *ᵥ r) = (r ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ r) := by rw [Matrix.vecMul_transpose]
      _ = r ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ r)) := by rw [← Matrix.dotProduct_mulVec]
      _ = r ⬝ᵥ ((Uᵀ * U) *ᵥ r) := by rw [Matrix.mulVec_mulVec]
      _ = r ⬝ᵥ r := by rw [hU_mul, Matrix.one_mulVec]
  rw [norm_toEuc_eq_sqrt_dotProduct, hdot, ← norm_toEuc_eq_sqrt_dotProduct, hr]

private lemma l2OpNorm_le_trace_of_posSemidef_real {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P.PosSemidef) : ‖P‖ ≤ P.trace := by
  have hspec := hP.isHermitian.spectral_theorem
  set W : Matrix (Fin 3) (Fin 3) ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hW : W ∈ Matrix.unitaryGroup (Fin 3) ℝ := hP.isHermitian.eigenvectorUnitary.property
  have hWh : Wᴴ ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hW
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues)
  have hPW : P = W * D * Wᴴ := by
    simpa [W, D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      Matrix.star_eq_conjTranspose] using hspec
  have hP_le_D : ‖P‖ ≤ ‖D‖ := by
    rw [hPW]
    calc ‖W * D * Wᴴ‖ ≤ ‖W * D‖ * ‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖W‖ * ‖D‖) * ‖Wᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖D‖) * 1 := by
          gcongr
          · exact l2OpNorm_le_one_of_mem_unitaryGroup_real hW
          · exact l2OpNorm_le_one_of_mem_unitaryGroup_real hWh
      _ = ‖D‖ := by ring
  have hD_le : ‖D‖ ≤ P.trace := by
    rw [Matrix.l2_opNorm_diagonal, hP.isHermitian.trace_eq_sum_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ hP.eigenvalues_nonneg i)).mpr fun i ↦ ?_
    have hterm : ‖(RCLike.ofReal (K := ℝ) ∘ hP.isHermitian.eigenvalues) i‖ =
        hP.isHermitian.eigenvalues i := by
      simp [Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)
  exact hP_le_D.trans hD_le

/-! ### Pauli-`Z` and Complex Pauli Decomposition -/

/-- The Pauli-`Z` matrix `σ_z = diag(1, -1) = TauCeti.pauli ![0, 0, 1]`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Entrywise presentation of `sigmaZ`. -/
theorem sigmaZ_apply : sigmaZ = !![(1 : ℂ), 0; 0, -1] := by
  simp [sigmaZ, TauCeti.pauli_apply]

/-- `sigmaZ` equals `Matrix.diagonal ![1, -1]`. -/
theorem sigmaZ_eq_diagonal : sigmaZ = Matrix.diagonal ![(1 : ℂ), -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaZ_apply]

/-- `sigmaZ` is Hermitian. -/
theorem isHermitian_sigmaZ : sigmaZ.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 0, 1]

/-- The `L²` operator norm of `σ_z` is `1`. -/
theorem l2OpNorm_sigmaZ : ‖sigmaZ‖ = 1 := by
  rw [sigmaZ_eq_diagonal, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> simp
  · simpa using (norm_le_pi_norm ![(1 : ℂ), -1] 0)

/-- The `L²` operator norm of `H = (ν / 2) σ_z` is `|ν| / 2`. -/
theorem l2OpNorm_half_smul_sigmaZ (ν : ℝ) :
    ‖((ν / 2 : ℝ) : ℂ) • sigmaZ‖ = |ν| / 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, l2OpNorm_sigmaZ, mul_one,
    abs_div, abs_two]

/-- Scalar component `a = (1/2) Tr(F)` in `F = a I + u · σ`. -/
noncomputable def pauliScalar (F : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (F 0 0 + F 1 1) / 2

/-- Trace identity `pauliScalar F = (1/2) Tr(F)`. -/
theorem pauliScalar_eq_half_trace (F : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliScalar F = (2 : ℂ)⁻¹ * F.trace := by
  simp only [pauliScalar, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

/-- Complex Pauli vector `u ∈ ℂ³` in `F = a I + u · σ`. -/
noncomputable def pauliVec (F : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![(F 0 1 + F 1 0) / 2, (F 1 0 - F 0 1) / (2 * I), (F 0 0 - F 1 1) / 2]

/-- Trace identity `pauliVec F k = (1/2) Tr(F σ_k)`. -/
theorem pauliVec_eq_half_trace_mul_pauli (F : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) :
    pauliVec F k = (2 : ℂ)⁻¹ * (F * TauCeti.pauli (Pi.single k 1)).trace := by
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  fin_cases k
  · simp [pauliVec, TauCeti.pauli_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  · simp [pauliVec, TauCeti.pauli_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  · simp [pauliVec, TauCeti.pauli_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring

/-- Complex linear combination `u · σ` for `u : Fin 3 → ℂ`. -/
def pauliC (u : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u 2, u 0 - u 1 * I; u 0 + u 1 * I, -u 2]

/-- Every `2 × 2` complex matrix decomposes uniquely as `F = a I + u · σ`. -/
theorem eq_pauliScalar_add_pauliC (F : Matrix (Fin 2) (Fin 2) ℂ) :
    F = pauliScalar F • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliC (pauliVec F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliScalar, pauliVec, pauliC, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero]
  · ring
  · have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    field_simp [hI]; ring
  · have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    field_simp [hI]; ring
  · ring

/-- The scalar coefficient `a = (1/2) Tr(F)` satisfies `|a| ≤ ‖F‖_∞` (`main.tex:415`). -/
theorem norm_pauliScalar_le_l2OpNorm (F : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖pauliScalar F‖ ≤ ‖F‖ := by
  have htr : pauliScalar F = ((Fintype.card (Fin 2) : ℕ) : ℂ)⁻¹ * F.trace := by
    simp only [pauliScalar, Fintype.card_fin, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    push_cast; ring
  rw [htr]
  exact Matrix.norm_normalized_trace_le_l2_opNorm F

/-! ### Step 1: Bloch Form of a Purely Dissipative Qubit Generator -/

/-- Single-jump symmetric Bloch contraction matrix `S_j = 2 (Re(u_j u_jᴴ) - |u_j|² I₃)`
(Eq. `eq:S_formula`, `main.tex:392`). -/
noncomputable def blochSSingle (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    2 * ((u i * star (u k)).re - if i = k then ∑ l : Fin 3, ‖u l‖ ^ 2 else 0)

/-- Single-jump Bloch rotation vector `ω_j = -2 Im(a_j^* u_j)`
(Eq. `eq:omega_formula`, `main.tex:394`). -/
def blochOmegaSingle (a : ℂ) (u : Fin 3 → ℂ) : Fin 3 → ℝ :=
  fun i ↦ -2 * (star a * u i).im

/-- Symmetric Bloch contraction matrix `S = ∑_{j ∈ s} S_j` of a purely dissipative generator. -/
noncomputable def blochS {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ j ∈ s, blochSSingle (pauliVec (F j))

/-- Effective Bloch rotation vector `ω = ∑_{j ∈ s} ω_j` of a purely dissipative generator. -/
noncomputable def blochOmega {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 3 → ℝ :=
  ∑ j ∈ s, blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j))

/-- Coordinate formula for the effective Bloch rotation vector `ω_k = ∑_j -2 Im(a_j^* u_{j,k})`. -/
theorem blochOmega_apply {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 3) :
    blochOmega s F k = ∑ j ∈ s, -2 * (star (pauliScalar (F j)) * pauliVec (F j) k).im := by
  simp [blochOmega, blochOmegaSingle]

/-- Full linear Bloch generator `B = S + [ω ×]` (Eq. `eq:bloch_generator`, `main.tex:387`). -/
noncomputable def blochB {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  blochS s F + TauCeti.crossProductMatrix ℝ (blochOmega s F)

/-- Exact Pauli-basis action of a single dissipator `𝒟_F(r · σ) = ((S_j + [ω_j ×]) r) · σ`. -/
theorem dissipator_pauli_eq (F : Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    dissipator F (TauCeti.pauli r) =
      TauCeti.pauli
        ((blochSSingle (pauliVec F) +
          TauCeti.crossProductMatrix ℝ (blochOmegaSingle (pauliScalar F) (pauliVec F))) *ᵥ r) := by
  have hF := eq_pauliScalar_add_pauliC F
  generalize pauliScalar F = a at hF ⊢
  generalize pauliVec F = u at hF ⊢
  rw [hF]
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hhalf_re : ((2⁻¹ : ℂ)).re = 2⁻¹ := by norm_num
  have hhalf_im : ((2⁻¹ : ℂ)).im = 0 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    (simp only [dissipator_apply, pauliC, TauCeti.pauli_apply, blochSSingle, blochOmegaSingle,
      TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, hnorm_sq,
      Complex.star_def, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im];
     simp only [hhalf_re, hhalf_im];
     ring)

/-- Exact Pauli-basis action of a purely dissipative qubit Lindbladian:
`ℒ_D(r · σ) = (B r) · σ` (Step 1, Eq. `eq:bloch_generator`). -/
theorem pureDissipativeLindbladian_pauli_eq {α : Type*} (s : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 3 → ℝ) :
    pureDissipativeLindbladian s F (TauCeti.pauli r) =
      TauCeti.pauli (blochB s F *ᵥ r) := by
  rw [pureDissipativeLindbladian_apply]
  have hsum :
      (∑ j ∈ s, dissipator (F j) (TauCeti.pauli r)) =
      ∑ j ∈ s, TauCeti.pauli ((blochSSingle (pauliVec (F j)) +
        TauCeti.crossProductMatrix ℝ
          (blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)))) *ᵥ r) :=
    Finset.sum_congr rfl fun j _ ↦ dissipator_pauli_eq (F j) r
  rw [hsum, ← map_sum]
  congr 1
  simp only [blochB, blochS, blochOmega, map_sum, ← Finset.sum_add_distrib, Matrix.sum_mulVec]

/-- Each single-jump contraction matrix `S_j` is real symmetric. -/
theorem blochSSingle_isSymm (u : Fin 3 → ℂ) : (blochSSingle u).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, blochSSingle, Matrix.of_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, eq_comm]
  ring

/-- The total contraction matrix `S` is real symmetric (`Sᵀ = S`). -/
theorem blochS_isSymm {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    (blochS s F).IsSymm := by
  rw [Matrix.IsSymm, blochS, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ blochSSingle_isSymm (pauliVec (F j))

/-- Quadratic form of `S_j`: `xᵀ S_j x = 2 (|x · u|² - |u|² |x|²) ≤ 0` (`main.tex:402-403`). -/
theorem dotProduct_blochSSingle_mulVec_nonpos (u : Fin 3 → ℂ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (blochSSingle u *ᵥ x) ≤ 0 := by
  have hform : x ⬝ᵥ (blochSSingle u *ᵥ x) =
      2 * (‖∑ k : Fin 3, (x k : ℂ) * u k‖ ^ 2 -
        (∑ k : Fin 3, ‖u k‖ ^ 2) * (∑ k : Fin 3, (x k) ^ 2)) := by
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [dotProduct, Matrix.mulVec, blochSSingle, Matrix.of_apply, Fin.sum_univ_three,
      hnorm_sq, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Fin.reduceEq, ↓reduceIte]
    ring
  rw [hform]
  have hcs : ‖∑ k : Fin 3, (x k : ℂ) * u k‖ ^ 2 ≤
      (∑ k : Fin 3, ‖u k‖ ^ 2) * (∑ k : Fin 3, (x k) ^ 2) := by
    have htri : ‖∑ k : Fin 3, (x k : ℂ) * u k‖ ≤ ∑ k : Fin 3, ‖u k‖ * |x k| := by
      calc ‖∑ k : Fin 3, (x k : ℂ) * u k‖
          ≤ ∑ k : Fin 3, ‖(x k : ℂ) * u k‖ := norm_sum_le _ _
        _ = ∑ k : Fin 3, ‖u k‖ * |x k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun k ↦ ‖u k‖) (fun k ↦ |x k|)
    have habs : (∑ k : Fin 3, |x k| ^ 2) = ∑ k : Fin 3, (x k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ sq_abs (x k)
    rw [habs] at hcs2
    exact hsq.trans hcs2
  linarith

/-- The Bloch contraction matrix satisfies `-S ⪰ 0`, i.e., `S ⪯ 0` (`main.tex:400`). -/
theorem neg_blochS_posSemidef {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    (-blochS s F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_eq_transpose_of_trivial, (blochS_isSymm s F).eq]
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, blochS,
      Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonpos fun j _ ↦ dotProduct_blochSSingle_mulVec_nonpos (pauliVec (F j)) x

/-- Trace identity `-Tr(S) = 4 ∑_j |u_j|²` (Eq. `eq:traceS_formula`, `main.tex:412`). -/
theorem neg_trace_blochS_eq {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    -(blochS s F).trace = 4 * ∑ j ∈ s, ∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2 := by
  rw [blochS, Matrix.trace_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Matrix.trace, Matrix.diag, blochSSingle, Matrix.of_apply, Fin.sum_univ_three,
    hnorm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, ↓reduceIte]
  ring

/-- Operator-norm vs. trace bound `‖S‖_∞ ≤ -Tr(S)` (Eq. `eq:Snorm_trace`, `main.tex:407`). -/
theorem l2OpNorm_blochS_le_neg_trace {α : Type*} (s : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    ‖blochS s F‖ ≤ -(blochS s F).trace := by
  have h := l2OpNorm_le_trace_of_posSemidef_real (neg_blochS_posSemidef s F)
  simpa [norm_neg, Matrix.trace_neg] using h

/-- Trace of the Bloch generator `Tr(B) = Tr(S)` since `Tr([ω ×]) = 0` (`main.tex:457`). -/
theorem trace_blochB_eq {α : Type*} (s : Finset α) (F : α → Matrix (Fin 2) (Fin 2) ℂ) :
    (blochB s F).trace = (blochS s F).trace := by
  rw [blochB, Matrix.trace_add]
  have htr : (TauCeti.crossProductMatrix ℝ (blochOmega s F)).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, TauCeti.crossProductMatrix_apply, Fin.sum_univ_three]
  rw [htr, add_zero]

/-- **Step 1 key inequality** (Eqs. `maine1` and `eq:omega_vs_traceS`, `main.tex:171, 424`):
`|ω|² ≤ |s| C² (-Tr S)` whenever `‖F_j‖_∞ ≤ C` for all `j ∈ s`. -/
theorem eucNorm_blochOmega_sq_le {α : Type*} (s : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ j ∈ s, ‖F j‖ ≤ C) :
    ‖WithLp.toLp 2 (blochOmega s F)‖ ^ 2 ≤ (s.card : ℝ) * C ^ 2 * (-(blochS s F).trace) := by
  change ‖toEuc (blochOmega s F)‖ ^ 2 ≤ (s.card : ℝ) * C ^ 2 * (-(blochS s F).trace)
  have hvec_sum : toEuc (blochOmega s F) =
      ∑ j ∈ s, toEuc (blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j))) := by
    ext i
    simp [toEuc, blochOmega]
  have hterm : ∀ j ∈ s,
      ‖toEuc (blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)))‖ ≤
        2 * C * Real.sqrt (∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2) := fun j hj ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _), norm_toEuc_sq]
    have ha : ‖pauliScalar (F j)‖ ≤ C := (norm_pauliScalar_le_l2OpNorm (F j)).trans (hF j hj)
    have hcomp : ∀ k : Fin 3,
        (blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)) k) ^ 2 ≤
          4 * C ^ 2 * ‖pauliVec (F j) k‖ ^ 2 := fun k ↦ by
      simp only [blochOmegaSingle]
      have him : |(star (pauliScalar (F j)) * pauliVec (F j) k).im| ≤
          ‖star (pauliScalar (F j)) * pauliVec (F j) k‖ := Complex.abs_im_le_norm _
      have him_sq : (star (pauliScalar (F j)) * pauliVec (F j) k).im ^ 2 ≤
          ‖star (pauliScalar (F j)) * pauliVec (F j) k‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
      have hmul_sq : ‖star (pauliScalar (F j)) * pauliVec (F j) k‖ ^ 2 ≤
          C ^ 2 * ‖pauliVec (F j) k‖ ^ 2 := by
        rw [norm_mul, norm_star, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg _)
      nlinarith
    have hdot :
        blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)) ⬝ᵥ
          blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)) =
        ∑ k : Fin 3, (blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)) k) ^ 2 := by
      simp only [dotProduct, sq]
    rw [hdot]
    calc ∑ k : Fin 3, (blochOmegaSingle (pauliScalar (F j)) (pauliVec (F j)) k) ^ 2
        ≤ ∑ k : Fin 3, 4 * C ^ 2 * ‖pauliVec (F j) k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hcomp k
      _ = (2 * C) ^ 2 * ∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have hnorm_le : ‖toEuc (blochOmega s F)‖ ≤
      2 * C * ∑ j ∈ s, Real.sqrt (∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2) := by
    rw [hvec_sum, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  have hsq : ‖toEuc (blochOmega s F)‖ ^ 2 ≤
      4 * C ^ 2 * (∑ j ∈ s, Real.sqrt (∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2)) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s)
    (f := fun j ↦ Real.sqrt (∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2))
  have hsq_sum :
      (∑ j ∈ s, Real.sqrt (∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2) ^ 2) =
      ∑ j ∈ s, ∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  rw [hsq_sum] at hcs
  rw [neg_trace_blochS_eq]
  calc ‖toEuc (blochOmega s F)‖ ^ 2
      ≤ 4 * C ^ 2 * (∑ j ∈ s, Real.sqrt (∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2)) ^ 2 := hsq
    _ ≤ 4 * C ^ 2 * ((s.card : ℝ) * ∑ j ∈ s, ∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (s.card : ℝ) * C ^ 2 * (4 * ∑ j ∈ s, ∑ k : Fin 3, ‖pauliVec (F j) k‖ ^ 2) := by ring

/-! ### Step 2: Uniform Channel Closeness Implies Uniform Bloch-Matrix Closeness -/

/-- Exact trace norm of a real Pauli combination `‖r · σ‖₁ = 2 |r|` (`main.tex:438`). -/
theorem traceNorm_pauli_eq (r : Fin 3 → ℝ) :
    (TauCeti.pauli r).traceNorm = 2 * ‖WithLp.toLp 2 r‖ := by
  change (TauCeti.pauli r).traceNorm = 2 * ‖toEuc r‖
  have hmul : (TauCeti.pauli r)ᴴ * TauCeti.pauli r =
      ((r ⬝ᵥ r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [(TauCeti.isHermitian_pauli r).eq, TauCeti.pauli_mul_self]
  let P : Matrix (Fin 2) (Fin 2) ℂ := ((‖toEuc r‖ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hP_nonneg : 0 ≤ P := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (by simp [Complex.le_def, norm_nonneg])
  have hP_sq : P * P = (TauCeti.pauli r)ᴴ * TauCeti.pauli r := by
    rw [hmul]
    simp only [P, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul]
    rw [← sq, norm_toEuc_sq]
  have hM_nonneg : 0 ≤ (TauCeti.pauli r)ᴴ * TauCeti.pauli r :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)
  have hsqrt : CFC.sqrt ((TauCeti.pauli r)ᴴ * TauCeti.pauli r) = P :=
    (CFC.sqrt_eq_iff ((TauCeti.pauli r)ᴴ * TauCeti.pauli r) P hM_nonneg hP_nonneg).mpr hP_sq
  change (CFC.sqrt ((TauCeti.pauli r)ᴴ * TauCeti.pauli r)).trace.re = 2 * ‖toEuc r‖
  rw [hsqrt]
  simp only [P, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

/-- The semigroup exponential of `ℒ_D` acts on Pauli matrices by `exp (τ • B)`
(`main.tex:429-431`). -/
theorem exp_pureDissipative_pauli_eq {α : Type*} (s : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ) (r : Fin 3 → ℝ) :
    NormedSpace.exp (τ • pureDissipativeLindbladian s F) (TauCeti.pauli r) =
      TauCeti.pauli (NormedSpace.exp (τ • blochB s F) *ᵥ r) := by
  let _ : NormedAlgebra ℚ (Superop (Fin 2)) := superop2NormedAlgebraRat
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := realMat3NormedAlgebraRat
  let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.l2OpNormedAlgebraReal
  let L : Superop (Fin 2) := pureDissipativeLindbladian s F
  let B : Matrix (Fin 3) (Fin 3) ℝ := blochB s F
  have hpow : ∀ n : ℕ, ((τ • L) ^ n) (TauCeti.pauli r) = TauCeti.pauli (((τ • B) ^ n) *ᵥ r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', pow_succ']
        change (τ • L) (((τ • L) ^ n) (TauCeti.pauli r)) = _
        rw [ih]
        change τ • L (TauCeti.pauli (((τ • B) ^ n) *ᵥ r)) = _
        rw [pureDissipativeLindbladian_pauli_eq, ← map_smul, ← Matrix.mulVec_mulVec,
          Matrix.smul_mulVec]
  let evL : Superop (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun Φ ↦ Φ (TauCeti.pauli r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont :=
        (ContinuousLinearMap.apply ℂ (Matrix (Fin 2) (Fin 2) ℂ) (TauCeti.pauli r)).continuous }
  let evB : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ TauCeti.pauli (M *ᵥ r)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, map_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] })
  have hsL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (τ • L)).map evL evL.continuous
  have hsB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (τ • B)).map evB evB.continuous
  simp only [Function.comp_def] at hsL hsB
  have hterm : (fun n : ℕ ↦ evL ((n.factorial : ℝ)⁻¹ • (τ • L) ^ n)) =
      fun n : ℕ ↦ evB ((n.factorial : ℝ)⁻¹ • (τ • B) ^ n) := by
    funext n
    simp only [evL, evB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    change (n.factorial : ℝ)⁻¹ • ((τ • L) ^ n) (TauCeti.pauli r) =
      TauCeti.pauli (((n.factorial : ℝ)⁻¹ • (τ • B) ^ n) *ᵥ r)
    rw [hpow n, Matrix.smul_mulVec, map_smul]
  rw [hterm] at hsL
  exact hsL.unique hsB

/-- Counterclockwise rotation `R_z(θ)` around the `z`-axis in Bloch space (`main.tex:435`). -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- `rotZ θ` is orthogonal (lies in `Matrix.unitaryGroup (Fin 3) ℝ`). -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Entrywise exponential of a `2 × 2` diagonal complex matrix under `L²` operator norm. -/
private lemma exp_diagonal_fin2 (v : Fin 2 → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Complex.exp (v i)) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := mat2NormedAlgebraRat
  have hpow : ∀ n : ℕ, (Matrix.diagonal v) ^ n = Matrix.diagonal (fun i ↦ v i ^ n) := by
    intro n
    induction n with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ n ih =>
        rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases h : i = j <;> simp [h, pow_succ]
  ext i j
  let ev : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Matrix.diagonal v)).map ev ev.continuous
  simp only [Function.comp_def] at hs
  have hterm : (fun n : ℕ ↦ ev ((n.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ n)) =
      fun n : ℕ ↦ if i = j then (n.factorial : ℂ)⁻¹ * v i ^ n else 0 := by
    funext n
    change ((n.factorial : ℂ)⁻¹ • (Matrix.diagonal v) ^ n) i j = _
    rw [hpow n, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hev : ev (NormedSpace.exp (Matrix.diagonal v)) =
      NormedSpace.exp (Matrix.diagonal v) i j := rfl
  rw [hterm, hev] at hs
  by_cases hij : i = j
  · subst hij
    have hcexp : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * v i ^ n) (Complex.exp (v i)) := by
      simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (v i)
    simp only [↓reduceIte] at hs
    simpa using hs.unique hcexp
  · simp only [hij, ↓reduceIte] at hs
    have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0 := hasSum_zero
    simpa [hij] using hs.unique hzero

/-- The target unitary channel generated by `H = (ν / 2) σ_z` acts on Bloch vectors as
`R_z(ν s)` (`main.tex:433-436`). -/
theorem unitaryChannel_sigmaZ_pauli_eq (ν s : ℝ) (r : Fin 3 → ℝ) :
    unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s (TauCeti.pauli r) =
      TauCeti.pauli (rotZ (ν * s) *ᵥ r) := by
  have hdiag : ((-(s : ℂ) * I) • (((ν / 2 : ℝ) : ℂ) • sigmaZ)) =
      Matrix.diagonal ![((-(ν * s / 2 : ℝ) : ℂ) * I), (((ν * s / 2 : ℝ) : ℂ) * I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sigmaZ_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    · push_cast; ring
    · simp
    · simp
    · push_cast; ring
  have hdiag2 : (((s : ℂ) * I) • (((ν / 2 : ℝ) : ℂ) • sigmaZ)) =
      Matrix.diagonal ![(((ν * s / 2 : ℝ) : ℂ) * I), ((-(ν * s / 2 : ℝ) : ℂ) * I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sigmaZ_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    · push_cast; ring
    · simp
    · simp
    · push_cast; ring
  have hexp1 : NormedSpace.exp ((-(s : ℂ) * I) • (((ν / 2 : ℝ) : ℂ) • sigmaZ)) =
      Matrix.diagonal ![Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I),
        Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I)] := by
    rw [hdiag, exp_diagonal_fin2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hexp2 : NormedSpace.exp (((s : ℂ) * I) • (((ν / 2 : ℝ) : ℂ) • sigmaZ)) =
      Matrix.diagonal ![Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I),
        Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I)] := by
    rw [hdiag2, exp_diagonal_fin2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [unitaryChannel_apply, hexp1, hexp2]
  have hmul_pos : Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) *
      Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) =
      Complex.exp (((ν * s : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul_neg : Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) *
      Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) =
      Complex.exp ((-(ν * s : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul_zero1 : Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) *
      Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have hmul_zero2 : Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) *
      Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [mul_comm, hmul_zero1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, TauCeti.pauli_apply, rotZ,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul]
  · calc Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) * (r 2 : ℂ) *
            Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I)
        = (Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) *
            Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I)) * (r 2 : ℂ) := by ring
      _ = (r 2 : ℂ) := by rw [hmul_zero1, one_mul]
  · calc Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) * ((r 0 : ℂ) - (r 1 : ℂ) * I) *
            Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I)
        = (Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I) *
            Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I)) * ((r 0 : ℂ) - (r 1 : ℂ) * I) := by ring
      _ = Complex.exp ((-(ν * s : ℝ) : ℂ) * I) * ((r 0 : ℂ) - (r 1 : ℂ) * I) := by rw [hmul_neg]
      _ = ((Real.cos (ν * s) : ℂ) - (Real.sin (ν * s) : ℂ) * I) *
            ((r 0 : ℂ) - (r 1 : ℂ) * I) := by
          rw [show ((-(ν * s : ℝ) : ℂ) * I) = ((-(ν * s) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          push_cast; ring
      _ = ↑(Real.cos (ν * s) * r 0 + -Real.sin (ν * s) * r 1) -
            ↑(Real.sin (ν * s) * r 0 + Real.cos (ν * s) * r 1) * I := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
          linear_combination ((r 1 : ℂ) * (Real.sin (ν * s) : ℂ)) * Complex.I_sq
  · calc Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) * ((r 0 : ℂ) + (r 1 : ℂ) * I) *
            Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I)
        = (Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) *
            Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I)) * ((r 0 : ℂ) + (r 1 : ℂ) * I) := by ring
      _ = Complex.exp (((ν * s : ℝ) : ℂ) * I) * ((r 0 : ℂ) + (r 1 : ℂ) * I) := by rw [hmul_pos]
      _ = ((Real.cos (ν * s) : ℂ) + (Real.sin (ν * s) : ℂ) * I) *
            ((r 0 : ℂ) + (r 1 : ℂ) * I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      _ = ↑(Real.cos (ν * s) * r 0 + -Real.sin (ν * s) * r 1) +
            ↑(Real.sin (ν * s) * r 0 + Real.cos (ν * s) * r 1) * I := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
          linear_combination ((r 1 : ℂ) * (Real.sin (ν * s) : ℂ)) * Complex.I_sq
  · calc Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) * -(r 2 : ℂ) *
            Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I)
        = -(Complex.exp (((ν * s / 2 : ℝ) : ℂ) * I) *
            Complex.exp ((-(ν * s / 2 : ℝ) : ℂ) * I)) * (r 2 : ℂ) := by ring
      _ = -(r 2 : ℂ) := by rw [hmul_zero2]; ring

/-- **Step 2** (Eq. `eq:linear_and_translation_close`, `main.tex:445`): diamond-distance closeness
`‖e^{τ ℒ_D} - 𝒰_s‖_◇ ≤ ε` implies Bloch-matrix closeness `‖e^{τ B} - R_z(ν s)‖_∞ ≤ ε`. -/
theorem l2OpNorm_exp_blochB_sub_rotZ_le {α : Type*} (s_idx : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) {ν τ s ε : ℝ} (hε : 0 ≤ ε)
    (hclose : diamondNorm
      (NormedSpace.exp (τ • pureDissipativeLindbladian s_idx F) -
        unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s) ≤ ε) :
    ‖NormedSpace.exp (τ • blochB s_idx F) - rotZ (ν * s)‖ ≤ ε := by
  refine l2OpNorm_real3_le_of_unit _ hε fun r hr ↦ ?_
  let X : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • TauCeti.pauli r
  have hX_norm : X.traceNorm = 1 := by
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      traceNorm_pauli_eq]
    change 1 / 2 * (2 * ‖toEuc r‖) = 1
    rw [hr]; ring
  have hdiff_app :
      (NormedSpace.exp (τ • pureDissipativeLindbladian s_idx F) -
        unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s) X =
      ((1 / 2 : ℝ) : ℂ) •
        TauCeti.pauli ((NormedSpace.exp (τ • blochB s_idx F) - rotZ (ν * s)) *ᵥ r) := by
    change NormedSpace.exp (τ • pureDissipativeLindbladian s_idx F) X -
      unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s X = _
    simp only [X, map_smul, exp_pureDissipative_pauli_eq, unitaryChannel_sigmaZ_pauli_eq,
      Matrix.sub_mulVec, map_sub, smul_sub]
  have h1 := traceNorm_apply_le_diamondNorm
    (NormedSpace.exp (τ • pureDissipativeLindbladian s_idx F) -
      unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s) X
  rw [hX_norm, mul_one, hdiff_app, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), traceNorm_pauli_eq] at h1
  change 1 / 2 * (2 * ‖toEuc ((NormedSpace.exp (τ • blochB s_idx F) - rotZ (ν * s)) *ᵥ r)‖) ≤ _
    at h1
  linarith

/-! ### Step 3: Determinant, Weyl's Singular-Value Inequality, and Small Total Contraction -/

/-- Determinant of the `L²`-norm matrix exponential on `3 × 3` real matrices equals `exp (Tr A)`. -/
theorem det_exp_real3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (NormedSpace.exp A).det = Real.exp A.trace := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := realMat3NormedAlgebraRat
  let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.l2OpNormedAlgebraReal
  refine det_eq_exp_trace_of_entry_hasSum A (NormedSpace.exp A) fun i j ↦ ?_
  let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map ev ev.continuous
  simp only [Function.comp_def] at hs
  have hev : ev (NormedSpace.exp A) = NormedSpace.exp A i j := rfl
  rw [hev] at hs
  convert hs using 1
  funext k
  change (k.factorial⁻¹ : ℚ) • (A ^ k) i j = ((k.factorial : ℝ)⁻¹ • A ^ k) i j
  simp [Rat.smul_def]

/-- Singular-value determinant lower bound (`main.tex:453-455`): if a `3 × 3` real matrix `A`
lies within `L²` operator distance `ε ≤ 1` of an orthogonal matrix `R ∈ O(3)`, then
`|det A| ≥ (1 - ε)³`. -/
private lemma abs_det_ge_of_close_to_unitary_real3 {A R : Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ}
    (hR : R ∈ Matrix.unitaryGroup (Fin 3) ℝ) (hε : ε ≤ 1) (hclose : ‖A - R‖ ≤ ε) :
    (1 - ε) ^ 3 ≤ |A.det| := by
  have hR_mul : Rᵀ * R = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hR
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hR_det_sq : R.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hR_mul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := Rᵀ * A
  have hM_sub : M - 1 = Rᵀ * (A - R) := by
    simp only [M, mul_sub, hR_mul]
  have hM_close : ‖M - 1‖ ≤ ε := by
    rw [hM_sub]
    have hRT : ‖Rᵀ‖ ≤ 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact l2OpNorm_le_one_of_mem_unitaryGroup_real hR
    calc ‖Rᵀ * (A - R)‖ ≤ ‖Rᵀ‖ * ‖A - R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ε := mul_le_mul hRT hclose (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  let P : Matrix (Fin 3) (Fin 3) ℝ := Mᵀ * M
  have hP_psd : P.PosSemidef := by
    simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have heig_lb : ∀ k : Fin 3, (1 - ε) ^ 2 ≤ hP_herm.eigenvalues k := fun k ↦ by
    let v : EuclideanSpace ℝ (Fin 3) := hP_herm.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hP_herm.eigenvectorBasis.orthonormal.1 k
    have hv_toEuc : toEuc v.ofLp = v := rfl
    have heig_eq : hP_herm.eigenvalues k = ‖toEuc (M *ᵥ v.ofLp)‖ ^ 2 := by
      have h1 := hP_herm.eigenvalues_eq k
      simp only [RCLike.re_to_real, star_trivial, P] at h1
      rw [h1, norm_toEuc_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hMv_lb : 1 - ε ≤ ‖toEuc (M *ᵥ v.ofLp)‖ := by
      have hdecomp : toEuc v.ofLp = toEuc (M *ᵥ v.ofLp) - toEuc ((M - 1) *ᵥ v.ofLp) := by
        rw [← toEuc_sub, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
      have htri : ‖toEuc v.ofLp‖ ≤ ‖toEuc (M *ᵥ v.ofLp)‖ + ‖toEuc ((M - 1) *ᵥ v.ofLp)‖ := by
        rw [hdecomp]
        exact norm_sub_le _ _
      have hdiff : ‖toEuc ((M - 1) *ᵥ v.ofLp)‖ ≤ ε := by
        calc ‖toEuc ((M - 1) *ᵥ v.ofLp)‖ ≤ ‖M - 1‖ * ‖toEuc v.ofLp‖ :=
              norm_toEuc_mulVec_le (M - 1) v.ofLp
          _ = ‖M - 1‖ := by rw [hv_toEuc, hv_norm, mul_one]
          _ ≤ ε := hM_close
      rw [hv_toEuc, hv_norm] at htri
      linarith
    rw [heig_eq]
    exact pow_le_pow_left₀ (by linarith) hMv_lb 2
  have hP_det : P.det = A.det ^ 2 := by
    simp only [P, M, Matrix.det_mul, Matrix.det_transpose]
    calc R.det * A.det * (R.det * A.det) = R.det ^ 2 * A.det ^ 2 := by ring
      _ = A.det ^ 2 := by rw [hR_det_sq, one_mul]
  have hdet_sq : ((1 - ε) ^ 3) ^ 2 ≤ A.det ^ 2 := by
    rw [← hP_det, hP_herm.det_eq_prod_eigenvalues, Fin.prod_univ_three]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have h0 : 0 ≤ (1 - ε) ^ 2 := sq_nonneg _
    have h00 := heig_lb 0
    have h01 := heig_lb 1
    have h02 := heig_lb 2
    have h01_mul : (1 - ε) ^ 2 * (1 - ε) ^ 2 ≤ hP_herm.eigenvalues 0 * hP_herm.eigenvalues 1 :=
      mul_le_mul h00 h01 h0 (h0.trans h00)
    have h012_mul : (1 - ε) ^ 2 * (1 - ε) ^ 2 * (1 - ε) ^ 2 ≤
        hP_herm.eigenvalues 0 * hP_herm.eigenvalues 1 * hP_herm.eigenvalues 2 :=
      mul_le_mul h01_mul h02 h0 (mul_nonneg (h0.trans h00) (h0.trans h01))
    linarith [show ((1 - ε) ^ 3) ^ 2 = (1 - ε) ^ 2 * (1 - ε) ^ 2 * (1 - ε) ^ 2 by ring]
  have hnn : 0 ≤ (1 - ε) ^ 3 := pow_nonneg (by linarith) 3
  nlinarith [sq_abs A.det, abs_nonneg A.det]

/-- Elementary logarithm bound: for `0 ≤ ε ≤ 1 / 2`, `Real.log (1 / (1 - ε)) ≤ 2 * ε`. -/
private lemma log_inv_one_sub_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) :
    Real.log (1 / (1 - ε)) ≤ 2 * ε := by
  have hpos : 0 < 1 - ε := by linarith
  have h1 : Real.log (1 / (1 - ε)) ≤ 1 / (1 - ε) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos hpos)
  have h2 : 1 / (1 - ε) - 1 = ε / (1 - ε) := by field_simp [hpos.ne']; ring
  have h3 : ε / (1 - ε) ≤ 2 * ε := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **Step 3** (Eqs. `maine2`, `eq:traceS_upper`, `eq:Snorm_upper`, `main.tex:452-472`):
uniform closeness at `τ = T` forces `-Tr(S) ≤ 6 ε / T` and `‖S‖_∞ ≤ 6 ε / T`. -/
theorem neg_trace_blochS_le_of_uniform {α : Type*} (s_idx : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) {ν T t ε : ℝ} (hT : 0 < T)
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (hclose : ‖NormedSpace.exp (T • blochB s_idx F) - rotZ (ν * t)‖ ≤ ε) :
    -(blochS s_idx F).trace ≤ 6 * ε / T ∧ ‖blochS s_idx F‖ ≤ 6 * ε / T := by
  let A_T : Matrix (Fin 3) (Fin 3) ℝ := NormedSpace.exp (T • blochB s_idx F)
  have hdet_eq : A_T.det = Real.exp (T * (blochS s_idx F).trace) := by
    rw [det_exp_real3, Matrix.trace_smul, smul_eq_mul, trace_blochB_eq]
  have hdet_ge : (1 - ε) ^ 3 ≤ Real.exp (T * (blochS s_idx F).trace) := by
    have h := abs_det_ge_of_close_to_unitary_real3 (rotZ_mem_unitaryGroup (ν * t))
      (by linarith) hclose
    rwa [hdet_eq, abs_of_pos (Real.exp_pos _)] at h
  have hlog : Real.log ((1 - ε) ^ 3) ≤ T * (blochS s_idx F).trace := by
    have hpos : 0 < (1 - ε) ^ 3 := pow_pos (by linarith) 3
    have h := Real.log_le_log hpos hdet_ge
    rwa [Real.log_exp] at h
  have hlog_eq : -Real.log ((1 - ε) ^ 3) = 3 * Real.log (1 / (1 - ε)) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  have hTtr : -(T * (blochS s_idx F).trace) ≤ 6 * ε := by
    have h1 := log_inv_one_sub_le hε0 hε_half
    linarith
  have htr : -(blochS s_idx F).trace ≤ 6 * ε / T := by
    rw [le_div_iff₀ hT]
    linarith
  exact ⟨htr, (l2OpNorm_blochS_le_neg_trace s_idx F).trans htr⟩

/-! ### Steps 4 & 5: Path-Length Lower and Upper Bounds -/

/-- Exact chord length between rotated unit vectors on the equator:
`|R_z(θ₂) e_x - R_z(θ₁) e_x| = 2 |sin((θ₂ - θ₁) / 2)|`. -/
private lemma eucNorm_rotZ_sub_eq (θ₁ θ₂ : ℝ) :
    ‖toEuc (rotZ θ₂ *ᵥ ![1, 0, 0] - rotZ θ₁ *ᵥ ![1, 0, 0])‖ =
      2 * |Real.sin ((θ₂ - θ₁) / 2)| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_toEuc_sq, mul_pow, sq_abs]
  have hdot :
      (rotZ θ₂ *ᵥ ![1, 0, 0] - rotZ θ₁ *ᵥ ![1, 0, 0]) ⬝ᵥ
        (rotZ θ₂ *ᵥ ![1, 0, 0] - rotZ θ₁ *ᵥ ![1, 0, 0]) =
      (Real.cos θ₂ - Real.cos θ₁) ^ 2 + (Real.sin θ₂ - Real.sin θ₁) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, Matrix.mulVec, rotZ, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
    ring
  rw [hdot]
  have hcos_sub : Real.cos (θ₂ - θ₁) =
      Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ := Real.cos_sub θ₂ θ₁
  have hdouble : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    have h2 : θ₂ - θ₁ = 2 * ((θ₂ - θ₁) / 2) := by ring
    have hc := Real.cos_two_mul' ((θ₂ - θ₁) / 2)
    rw [← h2] at hc
    nlinarith [Real.sin_sq_add_cos_sq ((θ₂ - θ₁) / 2)]
  nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]

/-- Fundamental theorem of calculus bound: endpoint Euclidean displacement is bounded by arc
length. -/
private lemma eucNorm_exp_mulVec_sub_le_integral (B : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Fin 3 → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    ‖toEuc (NormedSpace.exp (b • B) *ᵥ v₀ - NormedSpace.exp (a • B) *ᵥ v₀)‖ ≤
      ∫ τ in a..b, ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ v₀))‖ := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := realMat3NormedAlgebraRat
  let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.l2OpNormedAlgebraReal
  let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ toEuc (M *ᵥ v₀)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, toEuc_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, toEuc_smul] }
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ toEuc (NormedSpace.exp (u • B) *ᵥ v₀))
      (toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ v₀))) τ := fun τ ↦ by
    have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) B τ
    have hcomp := (ev.hasFDerivAt.comp τ hexp.hasFDerivAt).hasDerivAt
    have hcomm : NormedSpace.exp (τ • B) * B = B * NormedSpace.exp (τ • B) :=
      ((Commute.refl B).smul_left τ).exp_left
    have hval : ev (NormedSpace.exp (τ • B) * B) =
        toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ v₀)) := by
      simp only [ev, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcomm, Matrix.mulVec_mulVec]
    simpa [Function.comp_def, ev, hval] using hcomp
  have hcont : Continuous (fun τ : ℝ ↦ toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ v₀))) := by
    have hfn : (fun τ : ℝ ↦ toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ v₀))) =
        fun τ : ℝ ↦ ev (B * NormedSpace.exp (τ • B)) := by
      funext τ
      simp only [ev, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec_mulVec]
    rw [hfn]
    exact ev.continuous.comp
      (continuous_const.mul (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    (hcont.intervalIntegrable a b)
  rw [toEuc_sub, ← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm hab

private lemma abs_sin_eq_sin_abs (x : ℝ) (hx : 0 ≤ Real.sin |x|) :
    |Real.sin x| = Real.sin |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact abs_of_nonneg hx
  · rw [abs_of_nonpos h] at hx ⊢
    rw [← abs_neg, ← Real.sin_neg]
    exact abs_of_nonneg hx

/-- **Step 4** (Eq. `eq:pathlength_lower`, `main.tex:489`): uniform closeness on `[0, T]` to the
rotating Bloch orbit forces Euclidean arc length `L(v) ≥ Θ / 5`. -/
theorem pathLength_ge_of_uniform (B : Matrix (Fin 3) (Fin 3) ℝ) {ν t T ε : ℝ}
    (ht : 0 < t) (hT : 0 < T) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 / 100 : ℝ) * min 1 (|ν| * t))
    (hclose : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (τ • B) - rotZ ((ν * t / T) * τ)‖ ≤ ε) :
    (|ν| * t) / 5 ≤
      ∫ τ in (0 : ℝ)..T, ‖WithLp.toLp 2 (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ![1, 0, 0]))‖ := by
  change (|ν| * t) / 5 ≤
    ∫ τ in (0 : ℝ)..T, ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ![1, 0, 0]))‖
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := realMat3NormedAlgebraRat
  let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.l2OpNormedAlgebraReal
  let Θ : ℝ := |ν| * t
  let α : ℝ := ν * t / T
  let ex : Fin 3 → ℝ := ![1, 0, 0]
  have hex_norm : ‖toEuc ex‖ = 1 := by
    rw [norm_toEuc_eq_sqrt_dotProduct]
    simp [ex, dotProduct, Fin.sum_univ_three]
  have hΘ_pos : 0 < Θ := by
    have hmin : 0 < min 1 Θ := by linarith
    exact lt_of_lt_of_le hmin (min_le_right _ _)
  have hε_le_one : ε ≤ 1 / 100 := by linarith [min_le_left (1 : ℝ) Θ]
  have hε_le_Θ : ε ≤ Θ / 100 := by linarith [min_le_right (1 : ℝ) Θ]
  have hv_close : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖toEuc (NormedSpace.exp (τ • B) *ᵥ ex - rotZ (α * τ) *ᵥ ex)‖ ≤ ε := fun τ hτ ↦ by
    rw [← Matrix.sub_mulVec]
    calc ‖toEuc ((NormedSpace.exp (τ • B) - rotZ (α * τ)) *ᵥ ex)‖
        ≤ ‖NormedSpace.exp (τ • B) - rotZ (α * τ)‖ * ‖toEuc ex‖ := norm_toEuc_mulVec_le _ _
      _ ≤ ε * 1 := by rw [hex_norm]; gcongr; exact hclose τ hτ
      _ = ε := mul_one ε
  have hchord : ∀ {τ₁ τ₂ : ℝ}, τ₁ ∈ Set.Icc (0 : ℝ) T → τ₂ ∈ Set.Icc (0 : ℝ) T →
      2 * |Real.sin (α * (τ₂ - τ₁) / 2)| - 2 * ε ≤
        ‖toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - NormedSpace.exp (τ₁ • B) *ᵥ ex)‖ :=
    fun {τ₁ τ₂} h1 h2 ↦ by
      have htri :
          toEuc (rotZ (α * τ₂) *ᵥ ex - rotZ (α * τ₁) *ᵥ ex) =
          toEuc (rotZ (α * τ₂) *ᵥ ex - NormedSpace.exp (τ₂ • B) *ᵥ ex) +
            toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - NormedSpace.exp (τ₁ • B) *ᵥ ex) +
            toEuc (NormedSpace.exp (τ₁ • B) *ᵥ ex - rotZ (α * τ₁) *ᵥ ex) := by
        simp only [← toEuc_add]; congr 1; ext i; simp
      have hnorm_u : ‖toEuc (rotZ (α * τ₂) *ᵥ ex - rotZ (α * τ₁) *ᵥ ex)‖ =
          2 * |Real.sin (α * (τ₂ - τ₁) / 2)| := by
        rw [eucNorm_rotZ_sub_eq, show (α * τ₂ - α * τ₁) / 2 = α * (τ₂ - τ₁) / 2 by ring]
      have hsym : ‖toEuc (rotZ (α * τ₂) *ᵥ ex - NormedSpace.exp (τ₂ • B) *ᵥ ex)‖ =
          ‖toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - rotZ (α * τ₂) *ᵥ ex)‖ := by
        have : toEuc (rotZ (α * τ₂) *ᵥ ex - NormedSpace.exp (τ₂ • B) *ᵥ ex) =
            -toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - rotZ (α * τ₂) *ᵥ ex) := by
          ext i; simp [toEuc]
        rw [this, norm_neg]
      have h12 : ‖toEuc (rotZ (α * τ₂) *ᵥ ex - rotZ (α * τ₁) *ᵥ ex)‖ ≤
          ‖toEuc (rotZ (α * τ₂) *ᵥ ex - NormedSpace.exp (τ₂ • B) *ᵥ ex)‖ +
            ‖toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - NormedSpace.exp (τ₁ • B) *ᵥ ex)‖ +
            ‖toEuc (NormedSpace.exp (τ₁ • B) *ᵥ ex - rotZ (α * τ₁) *ᵥ ex)‖ := by
        rw [htri]
        linarith [
          norm_add_le
            (toEuc (rotZ (α * τ₂) *ᵥ ex - NormedSpace.exp (τ₂ • B) *ᵥ ex) +
              toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - NormedSpace.exp (τ₁ • B) *ᵥ ex))
            (toEuc (NormedSpace.exp (τ₁ • B) *ᵥ ex - rotZ (α * τ₁) *ᵥ ex)),
          norm_add_le
            (toEuc (rotZ (α * τ₂) *ᵥ ex - NormedSpace.exp (τ₂ • B) *ᵥ ex))
            (toEuc (NormedSpace.exp (τ₂ • B) *ᵥ ex - NormedSpace.exp (τ₁ • B) *ᵥ ex))]
      rw [hnorm_u, hsym] at h12
      linarith [hv_close τ₁ h1, hv_close τ₂ h2]
  by_cases hΘ_le1 : Θ ≤ 1
  · -- Case 1: 0 < Θ ≤ 1 (`main.tex:494-504`).
    have hαT : |α * (T - 0) / 2| = Θ / 2 := by
      have h1 : α * (T - 0) / 2 = ν * t / 2 := by simp only [α]; field_simp [hT.ne']; ring
      rw [h1, abs_div, abs_mul, abs_of_pos ht, abs_two]
    have hsin : Θ / 2 ≤ 2 * |Real.sin (α * (T - 0) / 2)| := by
      have hgt := Real.sin_gt_sub_cube (show (0 : ℝ) < Θ / 2 by positivity)
      have hsq : (Θ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have hcube : (Θ / 2) ^ 3 / 6 ≤ (Θ / 2) / 2 := by nlinarith
      have hsin_nn : 0 ≤ Real.sin |α * (T - 0) / 2| := by rw [hαT]; linarith
      have hsin_abs : |Real.sin (α * (T - 0) / 2)| = Real.sin (Θ / 2) := by
        rw [abs_sin_eq_sin_abs _ hsin_nn, hαT]
      rw [hsin_abs]
      linarith
    have hstep := hchord ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
    have hlen := eucNorm_exp_mulVec_sub_le_integral B ex hT.le
    linarith
  · -- Case 2: Θ > 1 (`main.tex:506-524`).
    push Not at hΘ_le1
    let N : ℕ := Nat.floor Θ
    have hN_ge1 : 1 ≤ N := Nat.le_floor (by simpa using hΘ_le1.le)
    have hN_le : (N : ℝ) ≤ Θ := Nat.floor_le hΘ_pos.le
    have hΘ_lt : Θ < (N : ℝ) + 1 := Nat.lt_floor_add_one Θ
    have hN_half : Θ / 2 ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith
    let τ : ℕ → ℝ := fun k ↦ (k : ℝ) * T / Θ
    have hτ_mem : ∀ k ≤ N, τ k ∈ Set.Icc (0 : ℝ) T := fun k hk ↦ by
      refine ⟨by positivity, ?_⟩
      have hk_le : (k : ℝ) ≤ Θ := (Nat.cast_le.mpr hk).trans hN_le
      rw [div_le_iff₀ hΘ_pos]
      nlinarith
    have hτ_mono : ∀ k : ℕ, τ k ≤ τ (k + 1) := fun k ↦ by
      simp only [τ, Nat.cast_add, Nat.cast_one]
      have hnum : (k : ℝ) * T ≤ ((k : ℝ) + 1) * T := by nlinarith
      exact div_le_div_of_nonneg_right hnum hΘ_pos.le
    have hcont : Continuous
        (fun u : ℝ ↦ ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖) := by
      let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ toEuc (M *ᵥ ex)
            map_add' := fun M N ↦ by rw [Matrix.add_mulVec, toEuc_add]
            map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, toEuc_smul] }
      have hfn : (fun u : ℝ ↦ ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖) =
          fun u : ℝ ↦ ‖ev (B * NormedSpace.exp (u • B))‖ := by
        funext u
        simp only [ev, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVec_mulVec]
      rw [hfn]
      exact continuous_norm.comp (ev.continuous.comp
        (continuous_const.mul
          (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))))
    have hsin_half : (23 / 24 : ℝ) < 2 * Real.sin (1 / 2) := by
      have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by positivity)
      linarith
    have hstep : ∀ k ∈ Finset.range N,
        (9 / 10 : ℝ) ≤
          ∫ u in τ k..τ (k + 1), ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ := fun k hk ↦ by
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hα_step : |α * (τ (k + 1) - τ k) / 2| = 1 / 2 := by
        have hdiff : τ (k + 1) - τ k = T / Θ := by
          simp only [τ, Nat.cast_add, Nat.cast_one]; ring
        rw [hdiff]
        have h1 : α * (T / Θ) / 2 = (ν * t) / (2 * Θ) := by
          simp only [α]; field_simp [hT.ne', hΘ_pos.ne']
        rw [h1, abs_div, abs_mul, abs_of_pos ht, abs_mul, abs_two, abs_of_pos hΘ_pos]
        field_simp [hΘ_pos.ne']
        rfl
      have hsin_nn : 0 ≤ Real.sin |α * (τ (k + 1) - τ k) / 2| := by
        rw [hα_step]; linarith
      have hsin_eq : |Real.sin (α * (τ (k + 1) - τ k) / 2)| = Real.sin (1 / 2) := by
        rw [abs_sin_eq_sin_abs _ hsin_nn, hα_step]
      have hch := hchord (hτ_mem k hk_lt.le) (hτ_mem (k + 1) hk_lt)
      rw [hsin_eq] at hch
      have hlen := eucNorm_exp_mulVec_sub_le_integral B ex (hτ_mono k)
      linarith
    have hsum_int :
        ∑ k ∈ Finset.range N,
          ∫ u in τ k..τ (k + 1), ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ =
        ∫ u in (0 : ℝ)..τ N, ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖)
        (a := τ) (n := N) (μ := MeasureTheory.volume)
        (fun k _ ↦ hcont.intervalIntegrable _ _)
      have hτ0 : τ 0 = 0 := by simp [τ]
      rwa [hτ0] at h
    have htail :
        ∫ u in (0 : ℝ)..τ N, ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ ≤
        ∫ u in (0 : ℝ)..T, ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := τ N) (c := T) (μ := MeasureTheory.volume)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have htail_nn : 0 ≤ ∫ u in τ N..T, ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ :=
        intervalIntegral.integral_nonneg (hτ_mem N le_rfl).2 fun u _ ↦ norm_nonneg _
      linarith
    have hsum_lb : (9 / 10 : ℝ) * (N : ℝ) ≤
        ∑ k ∈ Finset.range N,
          ∫ u in τ k..τ (k + 1), ‖toEuc (B *ᵥ (NormedSpace.exp (u • B) *ᵥ ex))‖ := by
      have h := Finset.sum_le_sum hstep
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
    linarith

/-- Cross-product norm bound `|ω × x| ≤ |ω| |x|` via Lagrange's identity. -/
private lemma eucNorm_cross_le (ω x : Fin 3 → ℝ) :
    ‖toEuc (ω ⨯₃ x)‖ ≤ ‖toEuc ω‖ * ‖toEuc x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_toEuc_sq, norm_toEuc_sq, norm_toEuc_sq]
  have hlag : (ω ⨯₃ x) ⬝ᵥ (ω ⨯₃ x) + (ω ⬝ᵥ x) ^ 2 = (ω ⬝ᵥ ω) * (x ⬝ᵥ x) := by
    rw [← TauCeti.crossProductMatrix_mulVec]
    simp only [dotProduct, Matrix.mulVec, TauCeti.crossProductMatrix_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
    ring
  nlinarith [sq_nonneg (ω ⬝ᵥ x)]

/-- **Step 5** (Eqs. `maine3`, `eq:pathlength_upper`, `eq:omega_lower`, `main.tex:526-545`):
converting the path-length lower bound into `|ω| ≥ Θ / (8 T)`. -/
theorem eucNorm_blochOmega_ge_of_uniform {α : Type*} (s_idx : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) {ν t T ε : ℝ}
    (ht : 0 < t) (hT : 0 < T) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 / 100 : ℝ) * min 1 (|ν| * t))
    (hclose : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (τ • blochB s_idx F) - rotZ ((ν * t / T) * τ)‖ ≤ ε) :
    (|ν| * t) / (8 * T) ≤ ‖WithLp.toLp 2 (blochOmega s_idx F)‖ := by
  change (|ν| * t) / (8 * T) ≤ ‖toEuc (blochOmega s_idx F)‖
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℝ) := realMat3NormedAlgebraRat
  let _ : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.l2OpNormedAlgebraReal
  let Θ : ℝ := |ν| * t
  let B : Matrix (Fin 3) (Fin 3) ℝ := blochB s_idx F
  let S : Matrix (Fin 3) (Fin 3) ℝ := blochS s_idx F
  let ω : Fin 3 → ℝ := blochOmega s_idx F
  let ex : Fin 3 → ℝ := ![1, 0, 0]
  have hex_norm : ‖toEuc ex‖ = 1 := by
    rw [norm_toEuc_eq_sqrt_dotProduct]; simp [ex, dotProduct, Fin.sum_univ_three]
  have hε_le_one : ε ≤ 1 / 100 := by linarith [min_le_left (1 : ℝ) Θ]
  have hε_le_Θ : ε ≤ Θ / 100 := by linarith [min_le_right (1 : ℝ) Θ]
  have hL_lb : Θ / 5 ≤ ∫ τ in (0 : ℝ)..T, ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ex))‖ :=
    pathLength_ge_of_uniform B ht hT hε_pos hε_le hclose
  have hS_ub : ‖S‖ ≤ 6 * ε / T := by
    have hTclose := hclose T ⟨hT.le, le_rfl⟩
    have hαT : (ν * t / T) * T = ν * t := div_mul_cancel₀ _ hT.ne'
    rw [hαT] at hTclose
    exact (neg_trace_blochS_le_of_uniform s_idx F hT hε_pos.le (by linarith) hTclose).2
  have hspeed : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ex))‖ ≤ (1 + ε) * (‖toEuc ω‖ + ‖S‖) := by
    intro τ hτ
    let v := NormedSpace.exp (τ • B) *ᵥ ex
    let u := rotZ ((ν * t / T) * τ) *ᵥ ex
    have hu_norm : ‖toEuc u‖ = 1 := by
      have hdot : u ⬝ᵥ u = 1 := by
        simp only [u, ex, rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
        nlinarith [Real.sin_sq_add_cos_sq ((ν * t / T) * τ)]
      rw [norm_toEuc_eq_sqrt_dotProduct, hdot, Real.sqrt_one]
    have hv_norm : ‖toEuc v‖ ≤ 1 + ε := by
      have hdiff : ‖toEuc (v - u)‖ ≤ ε := by
        have hsub : v - u = (NormedSpace.exp (τ • B) - rotZ ((ν * t / T) * τ)) *ᵥ ex := by
          simp [v, u, Matrix.sub_mulVec]
        rw [hsub]
        calc ‖toEuc ((NormedSpace.exp (τ • B) - rotZ ((ν * t / T) * τ)) *ᵥ ex)‖
            ≤ ‖NormedSpace.exp (τ • B) - rotZ ((ν * t / T) * τ)‖ * ‖toEuc ex‖ :=
              norm_toEuc_mulVec_le _ _
          _ ≤ ε * 1 := by rw [hex_norm]; gcongr; exact hclose τ hτ
          _ = ε := mul_one ε
      have hadd : toEuc v = toEuc u + toEuc (v - u) := by
        rw [← toEuc_add]; congr 1; ext i; simp
      calc ‖toEuc v‖ ≤ ‖toEuc u‖ + ‖toEuc (v - u)‖ := by rw [hadd]; exact norm_add_le _ _
        _ ≤ 1 + ε := by linarith
    have hBv : toEuc (B *ᵥ v) = toEuc (S *ᵥ v) + toEuc (ω ⨯₃ v) := by
      rw [← toEuc_add]; congr 1
      simp only [B, S, ω, blochB, Matrix.add_mulVec, TauCeti.crossProductMatrix_mulVec]
    calc ‖toEuc (B *ᵥ v)‖ ≤ ‖toEuc (S *ᵥ v)‖ + ‖toEuc (ω ⨯₃ v)‖ := by
          rw [hBv]; exact norm_add_le _ _
      _ ≤ ‖S‖ * ‖toEuc v‖ + ‖toEuc ω‖ * ‖toEuc v‖ :=
          add_le_add (norm_toEuc_mulVec_le S v) (eucNorm_cross_le ω v)
      _ = ‖toEuc v‖ * (‖toEuc ω‖ + ‖S‖) := by ring
      _ ≤ (1 + ε) * (‖toEuc ω‖ + ‖S‖) :=
          mul_le_mul_of_nonneg_right hv_norm (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcont : Continuous (fun τ : ℝ ↦ ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ex))‖) := by
    let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ toEuc (M *ᵥ ex)
          map_add' := fun M N ↦ by rw [Matrix.add_mulVec, toEuc_add]
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, toEuc_smul] }
    have hfn : (fun τ : ℝ ↦ ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ex))‖) =
        fun τ : ℝ ↦ ‖ev (B * NormedSpace.exp (τ • B))‖ := by
      funext τ
      simp only [ev, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec_mulVec]
    rw [hfn]
    exact continuous_norm.comp (ev.continuous.comp
      (continuous_const.mul
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))))
  have hL_ub : ∫ τ in (0 : ℝ)..T, ‖toEuc (B *ᵥ (NormedSpace.exp (τ • B) *ᵥ ex))‖ ≤
      (1 + ε) * T * (‖toEuc ω‖ + ‖S‖) := by
    have hmono := intervalIntegral.integral_mono_on hT.le (hcont.intervalIntegrable 0 T)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hspeed
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
  have hprod : Θ / 5 ≤ (1 + ε) * T * ‖toEuc ω‖ + (1 + ε) * (6 * ε) := by
    have hTS : T * ‖S‖ ≤ 6 * ε := by rwa [le_div_iff₀ hT, mul_comm] at hS_ub
    have hmul : (1 + ε) * T * (‖toEuc ω‖ + ‖S‖) =
        (1 + ε) * T * ‖toEuc ω‖ + (1 + ε) * (T * ‖S‖) := by ring
    nlinarith
  have hωT : Θ / 8 ≤ T * ‖toEuc ω‖ := by
    have hnn : 0 ≤ T * ‖toEuc ω‖ := mul_nonneg hT.le (norm_nonneg _)
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Step 6: Theorems 3 and 2 -/

/-- Auxiliary lemma: uniform-in-time simulation of `H = (ν / 2) σ_z` for `0 < ε ≤ (1/100) min 1 Θ`
forces strictly positive simulation time `0 < T`. -/
theorem pos_time_of_uniform_qubit {α : Type*} (s_idx : Finset α)
    (F : α → Matrix (Fin 2) (Fin 2) ℂ) {ν t T ε : ℝ}
    (ht : 0 ≤ t) (hT : 0 ≤ T) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (1 / 100 : ℝ) * min 1 (|ν| * t))
    (hUniform : ∀ s ∈ Set.Icc (0 : ℝ) t,
      diamondNorm
        (NormedSpace.exp (((T / t) * s) • pureDissipativeLindbladian s_idx F) -
          unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s) ≤ ε) :
    0 < t ∧ 0 < T := by
  let Θ : ℝ := |ν| * t
  have hΘ_pos : 0 < Θ := lt_of_lt_of_le (by linarith) (min_le_right 1 Θ)
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | h
    · simp [Θ] at hΘ_pos
    · exact h
  have hT_pos : 0 < T := by
    rcases eq_or_lt_of_le hT with rfl | h
    · exfalso
      have hε_le_one : ε ≤ 1 / 100 := by linarith [min_le_left (1 : ℝ) Θ]
      have hε_le_Θ : ε ≤ Θ / 100 := by linarith [min_le_right (1 : ℝ) Θ]
      let s₀ : ℝ := if Θ ≤ 1 then t else t / Θ
      have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) t := by
        by_cases h1 : Θ ≤ 1
        · simp [s₀, h1, ht_pos.le]
        · push Not at h1
          simp only [s₀, h1.not_ge, ↓reduceIte]
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hΘ_pos]; nlinarith
      have hclose := hUniform s₀ hs₀_mem
      have h0 : ((0 / t) * s₀) = 0 := by ring
      rw [h0] at hclose
      have hmat := l2OpNorm_exp_blochB_sub_rotZ_le s_idx F hε_pos.le hclose
      rw [zero_smul, NormedSpace.exp_zero] at hmat
      let ex : Fin 3 → ℝ := ![1, 0, 0]
      have hex_norm : ‖toEuc ex‖ = 1 := by
        rw [norm_toEuc_eq_sqrt_dotProduct]; simp [ex, dotProduct, Fin.sum_univ_three]
      have hdiff : ‖toEuc (rotZ (ν * s₀) *ᵥ ex - rotZ 0 *ᵥ ex)‖ ≤ ε := by
        have hrot0 : rotZ 0 = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]
        rw [hrot0]
        have hsym : ‖toEuc (rotZ (ν * s₀) *ᵥ ex - (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ex)‖ =
            ‖toEuc ((1 - rotZ (ν * s₀)) *ᵥ ex)‖ := by
          have : toEuc (rotZ (ν * s₀) *ᵥ ex - (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ex) =
              -toEuc ((1 - rotZ (ν * s₀)) *ᵥ ex) := by
            rw [Matrix.sub_mulVec]; ext i; simp [toEuc]
          rw [this, norm_neg]
        rw [hsym]
        calc ‖toEuc ((1 - rotZ (ν * s₀)) *ᵥ ex)‖
            ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) - rotZ (ν * s₀)‖ * ‖toEuc ex‖ :=
              norm_toEuc_mulVec_le _ _
          _ ≤ ε * 1 := by rw [hex_norm]; gcongr
          _ = ε := mul_one ε
      rw [eucNorm_rotZ_sub_eq, sub_zero] at hdiff
      by_cases h1 : Θ ≤ 1
      · have hs₀_eq : s₀ = t := by simp [s₀, h1]
        rw [hs₀_eq] at hdiff
        have habs : |ν * t / 2| = Θ / 2 := by
          rw [abs_div, abs_mul, abs_of_pos ht_pos, abs_two]
        have hgt := Real.sin_gt_sub_cube (show (0 : ℝ) < Θ / 2 by positivity)
        have hsq : (Θ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
        have hcube : (Θ / 2) ^ 3 / 6 ≤ (Θ / 2) / 2 := by nlinarith
        have hsin_nn : 0 ≤ Real.sin |ν * t / 2| := by rw [habs]; linarith
        have hsin_eq : |Real.sin (ν * t / 2)| = Real.sin (Θ / 2) := by
          rw [abs_sin_eq_sin_abs _ hsin_nn, habs]
        rw [hsin_eq] at hdiff
        linarith
      · push Not at h1
        have hs₀_eq : s₀ = t / Θ := by simp [s₀, h1.not_ge]
        rw [hs₀_eq] at hdiff
        have habs : |ν * (t / Θ) / 2| = 1 / 2 := by
          rw [abs_div, abs_mul, abs_div, abs_of_pos ht_pos, abs_of_pos hΘ_pos, abs_two]
          have hν : |ν| ≠ 0 := by intro h0; simp [Θ, h0] at hΘ_pos
          have : |ν| * (t / Θ) = 1 := by simp only [Θ]; field_simp [hΘ_pos.ne', hν]
          rw [this]
        have hgt := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by positivity)
        have hsin_nn : 0 ≤ Real.sin |ν * (t / Θ) / 2| := by rw [habs]; linarith
        have hsin_eq : |Real.sin (ν * (t / Θ) / 2)| = Real.sin (1 / 2) := by
          rw [abs_sin_eq_sin_abs _ hsin_nn, habs]
        rw [hsin_eq] at hdiff
        linarith
    · exact h
  exact ⟨ht_pos, hT_pos⟩

/-- **Theorem 3** (`thm:uniform_qubit_lb`, `main.tex:342-560`):
uniform-in-time lower bound for the hard qubit family `H = (ν / 2) σ_z` with `Θ = |ν| t`.
If a purely dissipative Lindbladian with `m` jump operators of operator norm at most `C`
uniformly approximates `e^{s ℒ_H}` on `[0, t]` within diamond distance `ε` where
`0 < ε ≤ (1/100) min(1, Θ)`, then `m > 0`, `C > 0`, `T > 0`, and
`T ≥ Θ² / (384 m C² ε) = ‖H‖_∞² t² / (96 m C² ε)`. -/
theorem theorem_uniform_qubit_lb {m : ℕ} (F : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    {ν t T C ε : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hF : ∀ j : Fin m, ‖F j‖ ≤ C)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (1 / 100 : ℝ) * min 1 (|ν| * t))
    (hUniform : ∀ s ∈ Set.Icc (0 : ℝ) t,
      diamondNorm
        (NormedSpace.exp (((T / t) * s) • pureDissipativeLindbladian Finset.univ F) -
          unitaryChannel (((ν / 2 : ℝ) : ℂ) • sigmaZ) s) ≤ ε) :
    0 < (m : ℝ) ∧ 0 < C ∧ 0 < T ∧
      (|ν| * t) ^ 2 / (384 * (m : ℝ) * C ^ 2 * ε) ≤ T ∧
      ‖((ν / 2 : ℝ) : ℂ) • sigmaZ‖ ^ 2 * t ^ 2 / (96 * (m : ℝ) * C ^ 2 * ε) ≤ T := by
  obtain ⟨ht_pos, hT_pos⟩ := pos_time_of_uniform_qubit Finset.univ F ht hT hε_pos hε_le hUniform
  let Θ : ℝ := |ν| * t
  have hΘ_pos : 0 < Θ := lt_of_lt_of_le (by linarith) (min_le_right 1 Θ)
  have hε_half : ε ≤ 1 / 2 := by linarith [min_le_left (1 : ℝ) Θ]
  have hclose_bloch : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (τ • blochB Finset.univ F) - rotZ ((ν * t / T) * τ)‖ ≤ ε := fun τ hτ ↦ by
    let s : ℝ := (t / T) * τ
    have hs_mem : s ∈ Set.Icc (0 : ℝ) t := by
      refine ⟨mul_nonneg (div_nonneg ht_pos.le hT_pos.le) hτ.1, ?_⟩
      have h1 : (t / T) * τ ≤ (t / T) * T := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
      rwa [div_mul_cancel₀ _ hT_pos.ne'] at h1
    have hscale : (T / t) * s = τ := by simp only [s]; field_simp [ht_pos.ne', hT_pos.ne']
    have hangle : ν * s = (ν * t / T) * τ := by simp only [s]; ring
    have hu := hUniform s hs_mem
    rw [hscale] at hu
    have hmat := l2OpNorm_exp_blochB_sub_rotZ_le Finset.univ F hε_pos.le hu
    rwa [hangle] at hmat
  have hω_lb : Θ / (8 * T) ≤ ‖toEuc (blochOmega Finset.univ F)‖ :=
    eucNorm_blochOmega_ge_of_uniform Finset.univ F ht_pos hT_pos hε_pos hε_le hclose_bloch
  have hTclose : ‖NormedSpace.exp (T • blochB Finset.univ F) - rotZ (ν * t)‖ ≤ ε := by
    have h := hclose_bloch T ⟨hT_pos.le, le_rfl⟩
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at h
  have htr_ub : -(blochS Finset.univ F).trace ≤ 6 * ε / T :=
    (neg_trace_blochS_le_of_uniform Finset.univ F hT_pos hε_pos.le hε_half hTclose).1
  have hm_pos : 0 < (m : ℝ) := by
    by_contra hm0
    have hm_eq : m = 0 := by
      have : (m : ℝ) = 0 := le_antisymm (not_lt.mp hm0) (Nat.cast_nonneg m)
      exact_mod_cast this
    subst hm_eq
    have hω0 : blochOmega Finset.univ F = 0 := by simp [blochOmega]
    have hto0 : ‖toEuc (blochOmega Finset.univ F)‖ = 0 := by
      rw [hω0, norm_toEuc_eq_sqrt_dotProduct]; simp
    have hpos : 0 < Θ / (8 * T) := by positivity
    linarith
  have hm_ne : m ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hC_nn : 0 ≤ C := (norm_nonneg (F ⟨0, Nat.pos_of_ne_zero hm_ne⟩)).trans
    (hF ⟨0, Nat.pos_of_ne_zero hm_ne⟩)
  have hω_sq := eucNorm_blochOmega_sq_le Finset.univ F hC_nn (fun j _ ↦ hF j)
  simp only [Finset.card_univ, Fintype.card_fin] at hω_sq
  have hchain : (Θ / (8 * T)) ^ 2 ≤ (m : ℝ) * C ^ 2 * (6 * ε / T) := by
    calc (Θ / (8 * T)) ^ 2
        ≤ ‖toEuc (blochOmega Finset.univ F)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hω_lb 2
      _ ≤ (m : ℝ) * C ^ 2 * (-(blochS Finset.univ F).trace) := hω_sq
      _ ≤ (m : ℝ) * C ^ 2 * (6 * ε / T) :=
          mul_le_mul_of_nonneg_left htr_ub (by positivity)
  have hC_pos : 0 < C := by
    rcases eq_or_lt_of_le hC_nn with rfl | h
    · have hpos : 0 < (Θ / (8 * T)) ^ 2 := by positivity
      have h0 : (m : ℝ) * (0 : ℝ) ^ 2 * (6 * ε / T) = 0 := by ring
      linarith
    · exact h
  have hbound1 : Θ ^ 2 / (384 * (m : ℝ) * C ^ 2 * ε) ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hchain (show (0 : ℝ) ≤ 64 * T ^ 2 by positivity)
    have hlhs : (Θ / (8 * T)) ^ 2 * (64 * T ^ 2) = Θ ^ 2 := by field_simp [hT_pos.ne']; ring
    have hrhs : (m : ℝ) * C ^ 2 * (6 * ε / T) * (64 * T ^ 2) =
        T * (384 * (m : ℝ) * C ^ 2 * ε) := by field_simp [hT_pos.ne']; ring
    linarith
  have hbound2 :
      ‖((ν / 2 : ℝ) : ℂ) • sigmaZ‖ ^ 2 * t ^ 2 / (96 * (m : ℝ) * C ^ 2 * ε) ≤ T := by
    rw [l2OpNorm_half_smul_sigmaZ]
    have heq : (|ν| / 2) ^ 2 * t ^ 2 / (96 * (m : ℝ) * C ^ 2 * ε) =
        Θ ^ 2 / (384 * (m : ℝ) * C ^ 2 * ε) := by
      simp only [Θ]; ring
    rwa [heq]
  exact ⟨hm_pos, hC_pos, hT_pos, hbound1, hbound2⟩

/-- **Theorem 2** (`the2`, `main.tex:144-159`):
there exist families of qubit Hamiltonians `H(h) ∈ ℂ^{2 × 2}` (with `‖H(h)‖_∞ = |h|`) and a
universal constant `c = 1 / 96 > 0` such that any purely dissipative Lindbladian `∑_{j=1}^m 𝒟_{F_j}`
with `‖F_j‖_∞ ≤ C` that uniformly simulates `e^{s ℒ_{H(h)}}` on `[0, t]` within diamond error
`0 < ε ≤ (1 / 100) min(1, 2 ‖H(h)‖_∞ t)` must satisfy `T ≥ c ‖H(h)‖_∞² t² / (m C² ε)`. -/
theorem theorem_2 :
    ∃ (c : ℝ) (H : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      0 < c ∧
      (∀ h : ℝ, (H h).IsHermitian ∧ ‖H h‖ = |h|) ∧
      ∀ {m : ℕ} (F : Fin m → Matrix (Fin 2) (Fin 2) ℂ) {h t T C ε : ℝ},
        0 ≤ t → 0 ≤ T → (∀ j : Fin m, ‖F j‖ ≤ C) →
        0 < ε → ε ≤ (1 / 100 : ℝ) * min 1 (2 * ‖H h‖ * t) →
        (∀ s ∈ Set.Icc (0 : ℝ) t,
          diamondNorm
            (NormedSpace.exp (((T / t) * s) • pureDissipativeLindbladian Finset.univ F) -
              NormedSpace.exp (s • hamiltonianSuperop (H h))) ≤ ε) →
        c * (‖H h‖ ^ 2 * t ^ 2 / ((m : ℝ) * C ^ 2 * ε)) ≤ T := by
  refine ⟨1 / 96, fun h ↦ (h : ℂ) • sigmaZ, by norm_num, fun h ↦ ?_, ?_⟩
  · constructor
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        isHermitian_sigmaZ.eq]
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, l2OpNorm_sigmaZ, mul_one]
  · intro m F h t T C ε ht hT hF hε_pos hε_le hUniform
    have hH_eq : (h : ℂ) • sigmaZ = (((2 * h) / 2 : ℝ) : ℂ) • sigmaZ := by
      congr 1; push_cast; ring
    have hnorm : 2 * ‖(h : ℂ) • sigmaZ‖ * t = |2 * h| * t := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, l2OpNorm_sigmaZ, mul_one,
        abs_mul, abs_two]
    rw [hnorm] at hε_le
    have hUniform' : ∀ s ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp (((T / t) * s) • pureDissipativeLindbladian Finset.univ F) -
            unitaryChannel (((2 * h / 2 : ℝ) : ℂ) • sigmaZ) s) ≤ ε := fun s hs ↦ by
      rw [← exp_hamiltonianSuperop_eq_unitaryChannel, ← hH_eq]
      exact hUniform s hs
    have hlb := (theorem_uniform_qubit_lb F ht hT hF hε_pos hε_le hUniform').2.2.2.2
    rw [← hH_eq] at hlb
    calc (1 / 96 : ℝ) * (‖(h : ℂ) • sigmaZ‖ ^ 2 * t ^ 2 / ((m : ℝ) * C ^ 2 * ε))
        = ‖(h : ℂ) • sigmaZ‖ ^ 2 * t ^ 2 / (96 * (m : ℝ) * C ^ 2 * ε) := by ring
      _ ≤ T := hlb

end Papers.arxiv_2604_18533

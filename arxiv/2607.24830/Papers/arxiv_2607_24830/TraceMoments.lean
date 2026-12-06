module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24830.FiniteElement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Trace Moments, Mediated Couplings, and Non-Commutativity Inequalities (Result R9)

Formalizes the trace-moment hierarchy of mass-normalized prime stiffness operators `R = M⁻¹ * δQ`
from Kim, Hong, Kim, Choi, Jang, and Kim (`arXiv:2607.24830v3`, Section 3.10, Result R9(a)–(f)),
proved under standard Lean axioms.

## Main declarations

* **First-order (`R9(a)`)**: `normalizedPrimeOp`, `traceMoment`, `centeredOp`,
  `traceMoment_one_add`, `traceMoment_one_sum`, `trace_centeredOp`.
* **Second-order (`R9(b)–(c)`)**: `mediatedCoupling`, `mediatedCoupling_symm`,
  `mul_normalizedPrimeOp_isSymm`, `mediatedCoupling_symm_of_mul_isSymm`,
  `zero_le_trace_sq_normalizedPrimeOp`, `trace_sq_normalizedPrimeOp_eq_zero_iff`.
* **Third-order (`R9(d)–(e)`)**: `unweightedTripleClosure`, `weightedTripleClosure`,
  `weightedTripleClosure_eq_zero_of_not_isPrimePow`, `weightedTripleClosure_prime_pow`,
  `weightedTripleClosure_prime_sq`.
* **Fourth-order (`R9(f)`)**: `fourthOrderAlternatingTrace`, `fourthOrderPairedTrace`,
  `fourthOrderAlternatingTrace_le_pairedTrace`, `fourthOrderAlternatingTrace_lt_pairedTrace_iff`.
* **Finite-element specialization**: `femNormalizedOp`, `mul_femNormalizedOp_isSymm`,
  `trace_centeredOp_femNormalizedOp`, `zero_le_trace_sq_femNormalizedOp`,
  `trace_sq_femNormalizedOp_eq_zero_iff`, `fourthOrderAlternatingTrace_femNormalizedOp_le`.

## Source correspondence (`arXiv:2607.24830v3`)

* Section 3.10, Result R9(a)–(f): `normalizedPrimeOp` through
  `fourthOrderAlternatingTrace_femNormalizedOp_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_24830

open Filter Matrix MeasureTheory Set
open scoped BigOperators Matrix

/-! ### Normalized Prime Stiffness Operator, Trace Moments, and Centering (R9(a)) -/
section FirstOrderMoments

/-- Mass-normalized stiffness perturbation `R = M⁻¹ * δQ`. -/
noncomputable def normalizedPrimeOp {m : ℕ} (M dQ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := M⁻¹ * dQ
/-- Definitional unfolding of `normalizedPrimeOp`. -/
theorem normalizedPrimeOp_def {m : ℕ} (M dQ : Matrix (Fin m) (Fin m) ℝ) :
    normalizedPrimeOp M dQ = M⁻¹ * dQ := by rfl
/-- Evaluation of `normalizedPrimeOp`. -/
@[simp, grind =] theorem normalizedPrimeOp_apply {m : ℕ} (M dQ : Matrix (Fin m) (Fin m) ℝ) :
    normalizedPrimeOp M dQ = M⁻¹ * dQ := by rfl

/-- `p`-th spectral trace moment `T_p(R) = Tr(R ^ p)` of an `m × m` real operator `R`. -/
def traceMoment {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) : ℝ := (R ^ p).trace
/-- Definitional unfolding of `traceMoment`. -/
theorem traceMoment_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) :
    traceMoment R p = (R ^ p).trace := by rfl
/-- Evaluation of `traceMoment`. -/
@[simp, grind =] theorem traceMoment_apply {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) :
    traceMoment R p = (R ^ p).trace := by rfl

/-- Zero-trace centering `W - (Tr(W) / m) • I` of an `m × m` real operator `W`. -/
noncomputable def centeredOp {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  W - (W.trace / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
/-- Definitional unfolding of `centeredOp`. -/
theorem centeredOp_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    centeredOp W = W - (W.trace / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl
/-- Evaluation of `centeredOp`. -/
@[simp, grind =] theorem centeredOp_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    centeredOp W = W - (W.trace / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- Channel additivity: the first trace moment is additive in `δQ`. -/
theorem traceMoment_one_add {m : ℕ} (M dQ₁ dQ₂ : Matrix (Fin m) (Fin m) ℝ) :
    traceMoment (normalizedPrimeOp M (dQ₁ + dQ₂)) 1 =
      traceMoment (normalizedPrimeOp M dQ₁) 1 + traceMoment (normalizedPrimeOp M dQ₂) 1 := by
  simp only [traceMoment_apply, normalizedPrimeOp_apply, pow_one, Matrix.mul_add,
    Matrix.trace_add]

/-- Linear superposition across prime-power channels:
`T_1(M⁻¹ * ∑ i ∈ s, w_i • δQ_i) = ∑ i ∈ s, w_i * T_1(M⁻¹ * δQ_i)`. -/
theorem traceMoment_one_sum {ι : Type*} (s : Finset ι) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (w : ι → ℝ) (dQ : ι → Matrix (Fin m) (Fin m) ℝ) :
    traceMoment (normalizedPrimeOp M (∑ i ∈ s, w i • dQ i)) 1 =
      ∑ i ∈ s, w i * traceMoment (normalizedPrimeOp M (dQ i)) 1 := by
  simp only [traceMoment_apply, normalizedPrimeOp_apply, pow_one, Matrix.mul_sum,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- Zero-trace centering: for `1 ≤ m`, `(W - (Tr(W) / m) • I).trace = 0`. -/
theorem trace_centeredOp {m : ℕ} (hm : 1 ≤ m) (W : Matrix (Fin m) (Fin m) ℝ) :
    (centeredOp W).trace = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [centeredOp_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  rw [div_mul_cancel₀ _ hm_ne, sub_self]

end FirstOrderMoments

/-! ### Second-Order Coupling, M-Self-Adjointness, and Self-Coupling Positivity (R9(b)–(c)) -/
section SecondOrderCoupling

/-- Background-mediated second-order trace coupling `Tr(R₁ * A * R₂)`. -/
def mediatedCoupling {m : ℕ} (R₁ A R₂ : Matrix (Fin m) (Fin m) ℝ) : ℝ := (R₁ * A * R₂).trace
/-- Definitional unfolding of `mediatedCoupling`. -/
theorem mediatedCoupling_def {m : ℕ} (R₁ A R₂ : Matrix (Fin m) (Fin m) ℝ) :
    mediatedCoupling R₁ A R₂ = (R₁ * A * R₂).trace := by rfl
/-- Evaluation of `mediatedCoupling`. -/
@[simp, grind =] theorem mediatedCoupling_apply {m : ℕ} (R₁ A R₂ : Matrix (Fin m) (Fin m) ℝ) :
    mediatedCoupling R₁ A R₂ = (R₁ * A * R₂).trace := by rfl

/-- Direct second-order coupling `Tr(R₁ * R₂)` is symmetric in `(R₁, R₂)`. -/
theorem mediatedCoupling_one_comm {m : ℕ} (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    mediatedCoupling R₁ 1 R₂ = mediatedCoupling R₂ 1 R₁ := by
  simp only [mediatedCoupling_apply, Matrix.mul_one]; exact Matrix.trace_mul_comm R₁ R₂

/-- For symmetric operators `R₁`, `A`, `R₂`, `Tr(R₁ * A * R₂) = Tr(R₂ * A * R₁)`. -/
theorem mediatedCoupling_symm {m : ℕ} {R₁ A R₂ : Matrix (Fin m) (Fin m) ℝ}
    (hR₁ : R₁.IsSymm) (hA : A.IsSymm) (hR₂ : R₂.IsSymm) :
    mediatedCoupling R₁ A R₂ = mediatedCoupling R₂ A R₁ := by
  rw [mediatedCoupling_apply, mediatedCoupling_apply, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, hR₁.eq, hA.eq, hR₂.eq, Matrix.mul_assoc]

/-- Left multiplication by positive-definite `M` cancels `M⁻¹` in `normalizedPrimeOp M dQ`. -/
theorem mul_normalizedPrimeOp_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (dQ : Matrix (Fin m) (Fin m) ℝ) : M * normalizedPrimeOp M dQ = dQ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [normalizedPrimeOp_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]

/-- `M`-self-adjointness: for positive-definite `M` and symmetric `δQ`,
`M * normalizedPrimeOp M δQ` is symmetric. -/
theorem mul_normalizedPrimeOp_isSymm {m : ℕ} {M dQ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hdQ : dQ.IsSymm) : (M * normalizedPrimeOp M dQ).IsSymm := by
  rwa [mul_normalizedPrimeOp_eq hM]

private lemma transpose_eq_mul_mul_inv_of_mul_isSymm {m : ℕ}
    {M R : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hR : (M * R).IsSymm) :
    Rᵀ = M * R * M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMsymm : Mᵀ = M := hM.isHermitian
  have hsym : Rᵀ * M = M * R := by rw [← hMsymm, ← Matrix.transpose_mul, hR.eq, hMsymm]
  rw [← Matrix.mul_one Rᵀ, ← Matrix.mul_nonsing_inv M hdet, ← Matrix.mul_assoc, hsym]

/-- Mediated-coupling symmetry in physical coordinates: for positive-definite `M` and
`M`-self-adjoint operators `R₁`, `A`, `R₂`, `Tr(R₁ * A * R₂) = Tr(R₂ * A * R₁)`. -/
theorem mediatedCoupling_symm_of_mul_isSymm {m : ℕ}
    {M R₁ A R₂ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (hR₁ : (M * R₁).IsSymm) (hA : (M * A).IsSymm) (hR₂ : (M * R₂).IsSymm) :
    mediatedCoupling R₁ A R₂ = mediatedCoupling R₂ A R₁ := by
  have hMinvM : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  rw [mediatedCoupling_apply, mediatedCoupling_apply, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, transpose_eq_mul_mul_inv_of_mul_isSymm hM hR₁,
    transpose_eq_mul_mul_inv_of_mul_isSymm hM hA, transpose_eq_mul_mul_inv_of_mul_isSymm hM hR₂,
    show (M * R₂ * M⁻¹) * ((M * A * M⁻¹) * (M * R₁ * M⁻¹)) =
        M * R₂ * (M⁻¹ * M) * A * (M⁻¹ * M) * R₁ * M⁻¹ by simp only [Matrix.mul_assoc],
    hMinvM, Matrix.mul_one, Matrix.mul_one,
    show M * R₂ * A * R₁ * M⁻¹ = M * (R₂ * A * R₁) * M⁻¹ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMinvM, Matrix.one_mul]

/-- Background-mediated coupling of normalized prime operators through `M⁻¹ * Q₀` is symmetric. -/
theorem mediatedCoupling_normalizedPrimeOp_symm {m : ℕ}
    {M dQ₁ Q₀ dQ₂ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (hdQ₁ : dQ₁.IsSymm) (hQ₀ : Q₀.IsSymm) (hdQ₂ : dQ₂.IsSymm) :
    mediatedCoupling (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M Q₀)
        (normalizedPrimeOp M dQ₂) =
      mediatedCoupling (normalizedPrimeOp M dQ₂) (normalizedPrimeOp M Q₀)
        (normalizedPrimeOp M dQ₁) :=
  mediatedCoupling_symm_of_mul_isSymm hM (mul_normalizedPrimeOp_isSymm hM hdQ₁)
    (mul_normalizedPrimeOp_isSymm hM hQ₀) (mul_normalizedPrimeOp_isSymm hM hdQ₂)

private lemma trace_transpose_mul_self_eq_sum_sq {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    (Kᵀ * K).trace = ∑ i : Fin m, ∑ j : Fin m, K i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm
private lemma trace_transpose_mul_self_nonneg {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ (Kᵀ * K).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma trace_transpose_mul_self_eq_zero_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) :
    (Kᵀ * K).trace = 0 ↔ K = 0 := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  refine ⟨fun hsum ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  have hi : ∑ b : Fin m, K i b ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (K a b)).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (K i b)).mp hi j (Finset.mem_univ j))
private lemma isSymm_conj_transpose_mul {m : ℕ} {C dQ : Matrix (Fin m) (Fin m) ℝ}
    (hdQ : dQ.IsSymm) : (Cᵀ * dQ * C).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hdQ.eq, Matrix.mul_assoc]
private lemma trace_sq_normalizedPrimeOp_eq_trace_sq_conj {m : ℕ}
    {M C dQ : Matrix (Fin m) (Fin m) ℝ} (hC : C * Cᵀ = M⁻¹) :
    traceMoment (normalizedPrimeOp M dQ) 2 = ((Cᵀ * dQ * C) * (Cᵀ * dQ * C)).trace := by
  rw [traceMoment_apply, sq, normalizedPrimeOp_apply, ← hC,
    show (C * Cᵀ * dQ) * (C * Cᵀ * dQ) = C * ((Cᵀ * dQ * C) * (Cᵀ * dQ)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm C]
  simp only [Matrix.mul_assoc]
private lemma gl_mul_inv_val {m : ℕ} (U : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ) * ((U⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) = 1 := by
  change ((U * U⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = 1
  rw [mul_inv_cancel, Units.val_one]
private lemma gl_inv_mul_val {m : ℕ} (U : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    ((U⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *
      (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  change ((U⁻¹ * U : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = 1
  rw [inv_mul_cancel, Units.val_one]

/-- Self-coupling nonnegativity: `0 ≤ T_2(M⁻¹ * dQ)` for `M.PosDef` and `dQ.IsSymm`. -/
theorem zero_le_trace_sq_normalizedPrimeOp {m : ℕ}
    {M dQ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hdQ : dQ.IsSymm) :
    0 ≤ traceMoment (normalizedPrimeOp M dQ) 2 := by
  obtain ⟨U, hU⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hM.inv
  set C : Matrix (Fin m) (Fin m) ℝ := (U : Matrix (Fin m) (Fin m) ℝ)
  set S : Matrix (Fin m) (Fin m) ℝ := Cᵀ * dQ * C
  have hS : Sᵀ = S := (isSymm_conj_transpose_mul (C := C) hdQ).eq
  have h0 := trace_transpose_mul_self_nonneg S
  rw [hS] at h0
  rw [trace_sq_normalizedPrimeOp_eq_trace_sq_conj hU]
  exact h0

/-- Self-coupling faithfulness: `T_2(M⁻¹ * δQ) = 0 ↔ δQ = 0`. -/
theorem trace_sq_normalizedPrimeOp_eq_zero_iff {m : ℕ}
    {M dQ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) (hdQ : dQ.IsSymm) :
    traceMoment (normalizedPrimeOp M dQ) 2 = 0 ↔ dQ = 0 := by
  refine ⟨fun htr ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨U, hU⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hM.inv
  set C : Matrix (Fin m) (Fin m) ℝ := (U : Matrix (Fin m) (Fin m) ℝ)
  set S : Matrix (Fin m) (Fin m) ℝ := Cᵀ * dQ * C
  have hS0 : S = 0 := (trace_transpose_mul_self_eq_zero_iff S).mp (by
    rw [(isSymm_conj_transpose_mul (C := C) hdQ).eq,
      ← trace_sq_normalizedPrimeOp_eq_trace_sq_conj hU]; exact htr)
  have hRC : normalizedPrimeOp M dQ * C = C * S := by
    rw [normalizedPrimeOp_apply, ← hU]; simp only [C, S, Matrix.mul_assoc]
  have hR0 : normalizedPrimeOp M dQ = 0 := by
    rw [← Matrix.mul_one (normalizedPrimeOp M dQ), ← gl_mul_inv_val U, ← Matrix.mul_assoc, hRC,
      hS0, Matrix.mul_zero, Matrix.zero_mul]
  rw [← mul_normalizedPrimeOp_eq hM dQ, hR0, Matrix.mul_zero]

end SecondOrderCoupling

/-! ### Third-Order Euler-Product Factorization and Triple-Closure Selection Rule (R9(d)–(e)) -/
section ThirdOrderClosures

/-- Unweighted third-order triple-closure trace `Tr(R_n * R_k * R_l)`. -/
def unweightedTripleClosure {m : ℕ} (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (n k l : ℕ) : ℝ :=
  (R n * R k * R l).trace
/-- Definitional unfolding of `unweightedTripleClosure`. -/
theorem unweightedTripleClosure_def {m : ℕ} (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (n k l : ℕ) :
    unweightedTripleClosure R n k l = (R n * R k * R l).trace := by rfl
/-- Evaluation of `unweightedTripleClosure`. -/
@[simp, grind =] theorem unweightedTripleClosure_apply {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (n k l : ℕ) :
    unweightedTripleClosure R n k l = (R n * R k * R l).trace := by rfl

/-- Von Mangoldt weighted third-order triple-closure trace
`(Λ(n) / √n) * (Λ(k) / √k) * (Λ(l) / √l) * Tr(R_n * R_k * R_l)`. -/
noncomputable def weightedTripleClosure {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (n k l : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
    (ArithmeticFunction.vonMangoldt k / Real.sqrt k) *
    (ArithmeticFunction.vonMangoldt l / Real.sqrt l) * unweightedTripleClosure R n k l
/-- Definitional unfolding of `weightedTripleClosure`. -/
theorem weightedTripleClosure_def {m : ℕ} (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (n k l : ℕ) :
    weightedTripleClosure R n k l =
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
        (ArithmeticFunction.vonMangoldt k / Real.sqrt k) *
        (ArithmeticFunction.vonMangoldt l / Real.sqrt l) *
        unweightedTripleClosure R n k l := by rfl
/-- Evaluation of `weightedTripleClosure` in simp-normal form. -/
@[simp, grind =] theorem weightedTripleClosure_apply {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (n k l : ℕ) :
    weightedTripleClosure R n k l =
      (ArithmeticFunction.vonMangoldt n / Real.sqrt n) *
        (ArithmeticFunction.vonMangoldt k / Real.sqrt k) *
        (ArithmeticFunction.vonMangoldt l / Real.sqrt l) * (R n * R k * R l).trace := by rfl

/-- Triple-closure selection rule: if any index in `(n, k, l)` is not a prime power, the
`Λ`-weighted triple closure vanishes identically. -/
theorem weightedTripleClosure_eq_zero_of_not_isPrimePow {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) {n k l : ℕ}
    (h : ¬ IsPrimePow n ∨ ¬ IsPrimePow k ∨ ¬ IsPrimePow l) :
    weightedTripleClosure R n k l = 0 := by
  rw [weightedTripleClosure_def]
  rcases h with hn | hk | hl
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, zero_div, zero_mul, zero_mul, zero_mul]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hk, zero_div, mul_zero, zero_mul, zero_mul]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hl, zero_div, mul_zero, zero_mul]

/-- Composite control `(2, 3, 6)`: `weightedTripleClosure R 2 3 6 = 0`. -/
theorem weightedTripleClosure_two_three_six_eq_zero {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) : weightedTripleClosure R 2 3 6 = 0 :=
  weightedTripleClosure_eq_zero_of_not_isPrimePow R (Or.inr (Or.inr (by decide)))

/-- Composite control `(4, 5, 20)`: `weightedTripleClosure R 4 5 20 = 0`. -/
theorem weightedTripleClosure_four_five_twenty_eq_zero {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) : weightedTripleClosure R 4 5 20 = 0 :=
  weightedTripleClosure_eq_zero_of_not_isPrimePow R (Or.inr (Or.inr (by decide)))

/-- Euler-product factorization on prime powers: for prime `p` and `1 ≤ a, b, c`,
`weightedTripleClosure R (p ^ a) (p ^ b) (p ^ c)` factors into scalar weight times closure. -/
theorem weightedTripleClosure_prime_pow {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) {p a b c : ℕ} (hp : Nat.Prime p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    weightedTripleClosure R (p ^ a) (p ^ b) (p ^ c) =
      ((Real.log p) ^ 3 / Real.sqrt (p ^ (a + b + c))) *
        unweightedTripleClosure R (p ^ a) (p ^ b) (p ^ c) := by
  have hsqrt :
      Real.sqrt ((p ^ a : ℕ) : ℝ) * Real.sqrt ((p ^ b : ℕ) : ℝ) *
          Real.sqrt ((p ^ c : ℕ) : ℝ) = Real.sqrt ((p : ℝ) ^ (a + b + c)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    push_cast; rw [← pow_add, ← pow_add]
  rw [weightedTripleClosure_def, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp, div_mul_div_comm, div_mul_div_comm, hsqrt,
    show Real.log p * Real.log p * Real.log p = (Real.log p) ^ 3 by ring]

/-- Specialized `(p ^ 2, p, p)` Euler-product factorization. -/
theorem weightedTripleClosure_prime_sq {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) {p : ℕ} (hp : Nat.Prime p) :
    weightedTripleClosure R (p ^ 2) p p =
      ((Real.log p) ^ 3 / (p : ℝ) ^ 2) * unweightedTripleClosure R (p ^ 2) p p := by
  have h := weightedTripleClosure_prime_pow R hp (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 1)
  have hsq : Real.sqrt ((p : ℝ) ^ (2 + 1 + 1)) = (p : ℝ) ^ 2 := by
    rw [show (p : ℝ) ^ (2 + 1 + 1) = ((p : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  simpa only [pow_one, hsq] using h

/-- Specialized `(p, p, p ^ 2)` Euler-product factorization. -/
theorem weightedTripleClosure_prime_prime_sq {m : ℕ}
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) {p : ℕ} (hp : Nat.Prime p) :
    weightedTripleClosure R p p (p ^ 2) =
      ((Real.log p) ^ 3 / (p : ℝ) ^ 2) * unweightedTripleClosure R p p (p ^ 2) := by
  have h := weightedTripleClosure_prime_pow R hp (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 2)
  have hsq : Real.sqrt ((p : ℝ) ^ (1 + 1 + 2)) = (p : ℝ) ^ 2 := by
    rw [show (p : ℝ) ^ (1 + 1 + 2) = ((p : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  simpa only [pow_one, hsq] using h

end ThirdOrderClosures

/-! ### Fourth-Order Non-Commutativity and Level-Repulsion Inequality (R9(f)) -/
section FourthOrderInequality

/-- Fourth-order alternating trace `Tr(R₁ * R₂ * R₁ * R₂)`. -/
def fourthOrderAlternatingTrace {m : ℕ} (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (R₁ * R₂ * R₁ * R₂).trace
/-- Definitional unfolding of `fourthOrderAlternatingTrace`. -/
theorem fourthOrderAlternatingTrace_def {m : ℕ} (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    fourthOrderAlternatingTrace R₁ R₂ = (R₁ * R₂ * R₁ * R₂).trace := by rfl
/-- Evaluation of `fourthOrderAlternatingTrace`. -/
@[simp, grind =] theorem fourthOrderAlternatingTrace_apply {m : ℕ}
    (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    fourthOrderAlternatingTrace R₁ R₂ = (R₁ * R₂ * R₁ * R₂).trace := by rfl

/-- Fourth-order paired trace `Tr(R₁ * R₁ * R₂ * R₂)`. -/
def fourthOrderPairedTrace {m : ℕ} (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (R₁ * R₁ * R₂ * R₂).trace
/-- Definitional unfolding of `fourthOrderPairedTrace`. -/
theorem fourthOrderPairedTrace_def {m : ℕ} (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    fourthOrderPairedTrace R₁ R₂ = (R₁ * R₁ * R₂ * R₂).trace := by rfl
/-- Evaluation of `fourthOrderPairedTrace`. -/
@[simp, grind =] theorem fourthOrderPairedTrace_apply {m : ℕ} (R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    fourthOrderPairedTrace R₁ R₂ = (R₁ * R₁ * R₂ * R₂).trace := by rfl

/-- Commutator Frobenius-norm identity for symmetric matrices `S₁, S₂`:
`Tr(S₁² S₂²) - Tr(S₁ S₂ S₁ S₂) = (1 / 2) * Tr([S₁, S₂]ᵀ * [S₁, S₂])`. -/
theorem fourthOrderPairedTrace_sub_alternatingTrace_of_isSymm {m : ℕ}
    {S₁ S₂ : Matrix (Fin m) (Fin m) ℝ} (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) :
    fourthOrderPairedTrace S₁ S₂ - fourthOrderAlternatingTrace S₁ S₂ =
      (1 / 2 : ℝ) * ((S₁ * S₂ - S₂ * S₁)ᵀ * (S₁ * S₂ - S₂ * S₁)).trace := by
  have hKtr : (S₁ * S₂ - S₂ * S₁)ᵀ = S₂ * S₁ - S₁ * S₂ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hS₁.eq, hS₂.eq]
  have h14 : ((S₁ * S₂) * (S₂ * S₁)).trace = fourthOrderPairedTrace S₁ S₂ := by
    rw [fourthOrderPairedTrace_apply,
      show (S₁ * S₂) * (S₂ * S₁) = (S₁ * S₂ * S₂) * S₁ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (S₁ * S₂ * S₂) S₁]; simp only [Matrix.mul_assoc]
  have h1 : ((S₂ * S₁) * (S₁ * S₂)).trace = fourthOrderPairedTrace S₁ S₂ := by
    rw [Matrix.trace_mul_comm (S₂ * S₁) (S₁ * S₂), h14]
  have h2 : ((S₂ * S₁) * (S₂ * S₁)).trace = fourthOrderAlternatingTrace S₁ S₂ := by
    rw [fourthOrderAlternatingTrace_apply,
      show (S₂ * S₁) * (S₂ * S₁) = S₂ * (S₁ * S₂ * S₁) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm S₂ (S₁ * S₂ * S₁)]
  have h3 : ((S₁ * S₂) * (S₁ * S₂)).trace = fourthOrderAlternatingTrace S₁ S₂ := by
    rw [fourthOrderAlternatingTrace_apply]; simp only [Matrix.mul_assoc]
  rw [hKtr, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3, h14]
  ring

private lemma fourthOrderAlternatingTrace_normalizedPrimeOp_eq {m : ℕ}
    {M C dQ₁ dQ₂ : Matrix (Fin m) (Fin m) ℝ} (hC : C * Cᵀ = M⁻¹) :
    fourthOrderAlternatingTrace (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M dQ₂) =
       fourthOrderAlternatingTrace (Cᵀ * dQ₁ * C) (Cᵀ * dQ₂ * C) := by
  rw [fourthOrderAlternatingTrace_apply, fourthOrderAlternatingTrace_apply,
    normalizedPrimeOp_apply, normalizedPrimeOp_apply, ← hC,
    show (C * Cᵀ * dQ₁) * (C * Cᵀ * dQ₂) * (C * Cᵀ * dQ₁) * (C * Cᵀ * dQ₂) =
      C * ((Cᵀ * dQ₁ * C) * (Cᵀ * dQ₂ * C) * (Cᵀ * dQ₁ * C) * (Cᵀ * dQ₂)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm C]
  simp only [Matrix.mul_assoc]
private lemma fourthOrderPairedTrace_normalizedPrimeOp_eq {m : ℕ}
    {M C dQ₁ dQ₂ : Matrix (Fin m) (Fin m) ℝ} (hC : C * Cᵀ = M⁻¹) :
    fourthOrderPairedTrace (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M dQ₂) =
      fourthOrderPairedTrace (Cᵀ * dQ₁ * C) (Cᵀ * dQ₂ * C) := by
  rw [fourthOrderPairedTrace_apply, fourthOrderPairedTrace_apply,
    normalizedPrimeOp_apply, normalizedPrimeOp_apply, ← hC,
    show (C * Cᵀ * dQ₁) * (C * Cᵀ * dQ₁) * (C * Cᵀ * dQ₂) * (C * Cᵀ * dQ₂) =
      C * ((Cᵀ * dQ₁ * C) * (Cᵀ * dQ₁ * C) * (Cᵀ * dQ₂ * C) * (Cᵀ * dQ₂)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm C]
  simp only [Matrix.mul_assoc]

/-- Fourth-order level-repulsion trace inequality: for positive-definite `M` and symmetric
`δQ₁, δQ₂`, `Tr(R₁ * R₂ * R₁ * R₂) ≤ Tr(R₁ * R₁ * R₂ * R₂)`. -/
theorem fourthOrderAlternatingTrace_le_pairedTrace {m : ℕ} {M dQ₁ dQ₂ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hdQ₁ : dQ₁.IsSymm) (hdQ₂ : dQ₂.IsSymm) :
    fourthOrderAlternatingTrace (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M dQ₂) ≤
      fourthOrderPairedTrace (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M dQ₂) := by
  obtain ⟨U, hU⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hM.inv
  set C : Matrix (Fin m) (Fin m) ℝ := (U : Matrix (Fin m) (Fin m) ℝ)
  have hsub := fourthOrderPairedTrace_sub_alternatingTrace_of_isSymm
    (isSymm_conj_transpose_mul (C := C) hdQ₁) (isSymm_conj_transpose_mul (C := C) hdQ₂)
  have hnonneg := trace_transpose_mul_self_nonneg
    ((Cᵀ * dQ₁ * C) * (Cᵀ * dQ₂ * C) - (Cᵀ * dQ₂ * C) * (Cᵀ * dQ₁ * C))
  rw [fourthOrderAlternatingTrace_normalizedPrimeOp_eq hU,
    fourthOrderPairedTrace_normalizedPrimeOp_eq hU]
  linarith

/-- Strict fourth-order non-commutativity equivalence: for positive-definite `M` and symmetric
`δQ₁, δQ₂`, `Tr(R₁ * R₂ * R₁ * R₂) < Tr(R₁ * R₁ * R₂ * R₂)` iff `R₁ * R₂ ≠ R₂ * R₁`. -/
theorem fourthOrderAlternatingTrace_lt_pairedTrace_iff {m : ℕ}
    {M dQ₁ dQ₂ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hdQ₁ : dQ₁.IsSymm) (hdQ₂ : dQ₂.IsSymm) :
    fourthOrderAlternatingTrace (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M dQ₂) <
        fourthOrderPairedTrace (normalizedPrimeOp M dQ₁) (normalizedPrimeOp M dQ₂) ↔
      normalizedPrimeOp M dQ₁ * normalizedPrimeOp M dQ₂ ≠
        normalizedPrimeOp M dQ₂ * normalizedPrimeOp M dQ₁ := by
  obtain ⟨U, hU⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hM.inv
  set C : Matrix (Fin m) (Fin m) ℝ := (U : Matrix (Fin m) (Fin m) ℝ)
  set S₁ : Matrix (Fin m) (Fin m) ℝ := Cᵀ * dQ₁ * C
  set S₂ : Matrix (Fin m) (Fin m) ℝ := Cᵀ * dQ₂ * C
  have h12 : C * (S₁ * S₂) = (normalizedPrimeOp M dQ₁ * normalizedPrimeOp M dQ₂) * C := by
    rw [normalizedPrimeOp_apply, normalizedPrimeOp_apply, ← hU]
    simp only [C, S₁, S₂, Matrix.mul_assoc]
  have h21 : C * (S₂ * S₁) = (normalizedPrimeOp M dQ₂ * normalizedPrimeOp M dQ₁) * C := by
    rw [normalizedPrimeOp_apply, normalizedPrimeOp_apply, ← hU]
    simp only [C, S₁, S₂, Matrix.mul_assoc]
  have hcomm_iff : S₁ * S₂ = S₂ * S₁ ↔
      normalizedPrimeOp M dQ₁ * normalizedPrimeOp M dQ₂ =
        normalizedPrimeOp M dQ₂ * normalizedPrimeOp M dQ₁ := by
    refine ⟨fun hS ↦ ?_, fun hR ↦ ?_⟩
    · rw [← Matrix.mul_one (normalizedPrimeOp M dQ₁ * normalizedPrimeOp M dQ₂),
        ← gl_mul_inv_val U, ← Matrix.mul_assoc, ← h12, hS, h21, Matrix.mul_assoc,
        gl_mul_inv_val U, Matrix.mul_one]
    · rw [← Matrix.one_mul (S₁ * S₂), ← gl_inv_mul_val U, Matrix.mul_assoc, h12, hR, ← h21,
        ← Matrix.mul_assoc, gl_inv_mul_val U, Matrix.one_mul]
  have hsub := fourthOrderPairedTrace_sub_alternatingTrace_of_isSymm
    (isSymm_conj_transpose_mul (C := C) hdQ₁) (isSymm_conj_transpose_mul (C := C) hdQ₂)
  have hnonneg := trace_transpose_mul_self_nonneg (S₁ * S₂ - S₂ * S₁)
  have hzero := trace_transpose_mul_self_eq_zero_iff (S₁ * S₂ - S₂ * S₁)
  rw [sub_eq_zero] at hzero
  rw [fourthOrderAlternatingTrace_normalizedPrimeOp_eq hU,
    fourthOrderPairedTrace_normalizedPrimeOp_eq hU]
  change fourthOrderAlternatingTrace S₁ S₂ < fourthOrderPairedTrace S₁ S₂ ↔
    normalizedPrimeOp M dQ₁ * normalizedPrimeOp M dQ₂ ≠
      normalizedPrimeOp M dQ₂ * normalizedPrimeOp M dQ₁
  rw [ne_eq, ← hcomm_iff]
  refine ⟨fun hlt heq ↦ ?_, fun hne ↦ ?_⟩
  · have htr0 : ((S₁ * S₂ - S₂ * S₁)ᵀ * (S₁ * S₂ - S₂ * S₁)).trace = 0 := hzero.mpr heq; linarith
  · have := lt_of_le_of_ne hnonneg (Ne.symm (mt hzero.mp hne)); linarith

end FourthOrderInequality

/-! ### Specialization to `P₁` Finite-Element Weil Operators -/
section FiniteElementSpecialization

/-- Mass-normalized `P₁` finite-element Weil operator `M⁻¹ * Q` on `(-a, a)`. -/
noncomputable def femNormalizedOp (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  normalizedPrimeOp (femMassMatrix a N) (femStiffnessMatrix g a N)
/-- Definitional unfolding of `femNormalizedOp`. -/
theorem femNormalizedOp_def (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    femNormalizedOp g a N =
      normalizedPrimeOp (femMassMatrix a N) (femStiffnessMatrix g a N) := by rfl
/-- Evaluation of `femNormalizedOp` in simp-normal form. -/
@[simp, grind =] theorem femNormalizedOp_apply (g : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    femNormalizedOp g a N = (femMassMatrix a N)⁻¹ * femStiffnessMatrix g a N := by
  rw [femNormalizedOp_def, normalizedPrimeOp_apply]

/-- `M`-self-adjointness of `femNormalizedOp g a N` for continuous even `g`, `0 < a`, `2 ≤ N`. -/
theorem mul_femNormalizedOp_isSymm {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N) :
    (femMassMatrix a N * femNormalizedOp g a N).IsSymm :=
  mul_normalizedPrimeOp_isSymm (posDef_femMassMatrix ha hN)
    (isSymm_femStiffnessMatrix ha hg hgeven hN)
/-- Zero-trace centering of `femNormalizedOp g a N` for `2 ≤ N`. -/
theorem trace_centeredOp_femNormalizedOp (g : ℝ → ℝ) (a : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (centeredOp (femNormalizedOp g a N)).trace = 0 :=
  trace_centeredOp (by omega : 1 ≤ N - 1) (femNormalizedOp g a N)
/-- Nonnegativity of `T_2(M⁻¹ * Q)` for continuous even `g`, `0 < a`, and `2 ≤ N`. -/
theorem zero_le_trace_sq_femNormalizedOp {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ traceMoment (femNormalizedOp g a N) 2 :=
  zero_le_trace_sq_normalizedPrimeOp (posDef_femMassMatrix ha hN)
    (isSymm_femStiffnessMatrix ha hg hgeven hN)
/-- Faithfulness of `T_2(M⁻¹ * Q)` for continuous even `g`, `0 < a`, and `2 ≤ N`. -/
theorem trace_sq_femNormalizedOp_eq_zero_iff {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Continuous g)
    (hgeven : ∀ t, g (-t) = g t) {N : ℕ} (hN : 2 ≤ N) :
    traceMoment (femNormalizedOp g a N) 2 = 0 ↔ femStiffnessMatrix g a N = 0 :=
  trace_sq_normalizedPrimeOp_eq_zero_iff (posDef_femMassMatrix ha hN)
    (isSymm_femStiffnessMatrix ha hg hgeven hN)
/-- Fourth-order trace inequality for continuous even kernels `g₁, g₂` with `0 < a`, `2 ≤ N`. -/
theorem fourthOrderAlternatingTrace_femNormalizedOp_le {g₁ g₂ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hg₁ : Continuous g₁) (hgeven₁ : ∀ t, g₁ (-t) = g₁ t)
    (hg₂ : Continuous g₂) (hgeven₂ : ∀ t, g₂ (-t) = g₂ t) {N : ℕ} (hN : 2 ≤ N) :
    fourthOrderAlternatingTrace (femNormalizedOp g₁ a N) (femNormalizedOp g₂ a N) ≤
      fourthOrderPairedTrace (femNormalizedOp g₁ a N) (femNormalizedOp g₂ a N) :=
  fourthOrderAlternatingTrace_le_pairedTrace (posDef_femMassMatrix ha hN)
    (isSymm_femStiffnessMatrix ha hg₁ hgeven₁ hN)
    (isSymm_femStiffnessMatrix ha hg₂ hgeven₂ hN)

end FiniteElementSpecialization

end Papers.arxiv_2607_24830

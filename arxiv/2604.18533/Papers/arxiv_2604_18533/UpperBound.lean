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

public import Papers.arxiv_2604_18533.Contraction

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructive Upper Bounds (Theorem 1, Variants, and Implications)

Formalizes Theorem 1 (`the1`, `main.tex:86-91`), its general single-jump (`gen1`, both exact
`F = I - δ A` from Appendix A and general `F = I - δ A + O(δ²)` from `main.tex:94-97`),
unitary-jump (`F = e^{-i δ H}`), multi-jump local decomposition (`main.tex:100-103`,
`main.tex:290-302`), and general-Lindbladian (`main.tex:136-140`, `main.tex:304-317`) variants
from `arXiv:2604.18533`, together with the Zeno-adjacent freezing mechanism (Implication 2,
`main.tex:191-195`) and Lindblad gauge invariance (Implication 4, `main.tex:201-206`, plus the
counterexample for literal `main.tex:204` missing the leading `H` term).

All results are proved unconditionally under standard Lean axioms.

## Main results

- `Papers.arxiv_2604_18533.theorem_1_general_jump`: uniform-in-time approximation of `ℒ_H`
  (where `H = (A - Aᴴ)/(2i)`) by `𝒟_{I - δ A}` in total time `T ≤ 2 ‖A‖² t² / ε` (App. A,
  Eq. `gen1`).
- `Papers.arxiv_2604_18533.theorem_1_general_jump_order_two`: main-text `F = I - δ A + O(δ²)`
  generalization (`main.tex:94-97`, Eq. `gen1`).
- `Papers.arxiv_2604_18533.theorem_1`: **Theorem 1**, single-jump purely
  dissipative approximation of `e^{s ℒ_H}` using `F = I - i δ H` in total time
  `T ≤ 2 ‖H‖² t² / ε` (matching Appendix A's choice `δ ≤ ε / (t ‖𝒟_H‖_◇)`).
- `Papers.arxiv_2604_18533.theorem_1_unitary_jump`: unitary-jump variant `F = e^{-i δ H}`
  (`main.tex:98`).
- `Papers.arxiv_2604_18533.theorem_1_multi_jump`: local multi-jump variant for `H = ∑ H_j`
  with `F_j = I - i δ H_j` and total time `T ≤ 2 (∑ ‖H_j‖²) t² / ε` (`main.tex:100-103`).
- `Papers.arxiv_2604_18533.corollary_general_lindbladian`: purely dissipative simulation of any
  GKSL Lindbladian in total time `T ≤ max t (2 ‖H‖² t² / ε)` (`main.tex:136-140`).
- `Papers.arxiv_2604_18533.implication_zeno_freezing`: state-independent Zeno-adjacent freezing
  (`main.tex:191-195`).
- `Papers.arxiv_2604_18533.implication_gauge_invariance`: GKSL gauge invariance under unitary
  jump mixing and scalar shifts (`main.tex:201-206`), together with
  `implication_gauge_invariance_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2604_18533

open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[instance_reducible]
private noncomputable def superopNormedAlgebraRatU : NormedAlgebra ℚ (Superop ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Superop ι)

omit [Fintype ι] [DecidableEq ι] in
/-- The anti-Hermitian part `(A - Aᴴ) / (2i)` of any complex matrix is Hermitian. -/
theorem isHermitian_antiHermitianPart (A : Matrix ι ι ℂ) :
    (((2 * I : ℂ)⁻¹) • (A - Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, map_inv₀, map_mul, Complex.conj_ofNat,
    Complex.conj_I, mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]

/-- Explicit pointwise error bound for `F = I - δ A` at any step `δ > 0` (`main.tex:273`). -/
theorem general_jump_error_le (A : Matrix ι ι ℂ) {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) :
    diamondNorm
      (NormedSpace.exp ((s / δ) • dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)) -
        NormedSpace.exp (s • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (A - Aᴴ)))) ≤
      s * δ * diamondNorm (dissipator A) := by
  let H : Matrix ι ι ℂ := ((2 * I : ℂ)⁻¹) • (A - Aᴴ)
  let L₁ : Superop ι := δ⁻¹ • dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)
  let L₂ : Superop ι := hamiltonianSuperop H
  have hL₁_eq : L₁ = L₂ + δ • dissipator A := by
    simp only [L₁, L₂, H, dissipator_one_sub_smul, smul_add, smul_smul,
      inv_mul_cancel₀ hδ.ne', one_smul]
    congr 1
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  have hL₁_lind : IsLindbladian L₁ :=
    isLindbladian_smul (isPurelyDissipative_dissipator _).isLindbladian (inv_nonneg.mpr hδ.le)
  have hL₂_lind : IsLindbladian L₂ :=
    isLindbladian_hamiltonianSuperop (isHermitian_antiHermitianPart A)
  have hsmul : (s / δ) • dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A) = s • L₁ := by
    simp only [L₁, smul_smul, div_eq_mul_inv]
  rw [hsmul]
  calc diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • L₂))
      ≤ s * diamondNorm (L₁ - L₂) := lemma_daml hL₁_lind hL₂_lind hs
    _ = s * diamondNorm (δ • dissipator A) := by rw [hL₁_eq, add_sub_cancel_left]
    _ = s * (|δ| * diamondNorm (dissipator A)) := by rw [diamondNorm_real_smul]
    _ = s * δ * diamondNorm (dissipator A) := by rw [abs_of_pos hδ, mul_assoc]

/-- General single-jump approximation (Eq. `gen1`, `main.tex:94-97`, `main.tex:271-288`):
for any `A`, `t > 0`, `ε > 0`, setting `H = (A - Aᴴ) / (2i)` yields `δ > 0` and
`0 ≤ T ≤ 2 ‖A‖² t² / ε` such that `F = I - δ A` simulates `e^{s ℒ_H}` uniformly on `[0, t]`
within diamond distance `ε`. -/
theorem theorem_1_general_jump (A : Matrix ι ι ℂ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * ‖A‖ ^ 2 * t ^ 2 / ε ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp (((T / t) * s) • dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)) -
            unitaryChannel (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) s) ≤ ε := by
  by_cases hA : A = 0
  · refine ⟨1, zero_lt_one, 0, le_rfl, by positivity, fun s _ ↦ ?_⟩
    subst hA
    have hH0 : (((2 * I : ℂ)⁻¹) • ((0 : Matrix ι ι ℂ) - (0 : Matrix ι ι ℂ)ᴴ)) = 0 := by simp
    rw [hH0, ← exp_hamiltonianSuperop_eq_unitaryChannel, hamiltonianSuperop_zero]
    simp [diamondNorm_zero, hε.le]
  · have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
    let δ : ℝ := ε / (2 * ‖A‖ ^ 2 * t)
    let T : ℝ := t / δ
    have hδ : 0 < δ := by positivity
    have hT_eq : T = 2 * ‖A‖ ^ 2 * t ^ 2 / ε := by
      simp only [T, δ]
      field_simp
    have hT_nonneg : 0 ≤ T := by rw [hT_eq]; positivity
    refine ⟨δ, hδ, T, hT_nonneg, hT_eq.le, fun s hs ↦ ?_⟩
    rw [← exp_hamiltonianSuperop_eq_unitaryChannel]
    have htime : (T / t) * s = s / δ := by
      simp only [T]
      field_simp [ht.ne', hδ.ne']
    rw [htime]
    calc diamondNorm
          (NormedSpace.exp ((s / δ) • dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)) -
            NormedSpace.exp (s • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (A - Aᴴ))))
        ≤ s * δ * diamondNorm (dissipator A) := general_jump_error_le A hδ hs.1
      _ ≤ t * δ * (2 * ‖A‖ ^ 2) := by
          have hs_le : s * δ ≤ t * δ := mul_le_mul_of_nonneg_right hs.2 hδ.le
          exact mul_le_mul hs_le (diamondNorm_dissipator_le A) (diamondNorm_nonneg _)
            (by positivity)
      _ = ε := by
          simp only [δ]
          field_simp [hAnorm.ne', ht.ne']

/-- **Theorem 1** (`the1`, `main.tex:86-91`, Appendix A `main.tex:277-288`, pointwise form):
for any Hermitian `H`, `t > 0`, `ε > 0`, there exist `δ > 0` and `0 ≤ T ≤ 2 ‖H‖² t² / ε` such that
the single-jump purely dissipative Lindbladian `𝒟_{I - i δ H}` approximates `e^{s ℒ_H}` within
diamond distance `ε` uniformly for all `s ∈ [0, t]`. -/
theorem theorem_1_pointwise {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * ‖H‖ ^ 2 * t ^ 2 / ε ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp (((T / t) * s) • dissipator ((1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H)) -
            unitaryChannel H s) ≤ ε := by
  obtain ⟨δ, hδ, T, hT, hT_le, hbound⟩ := theorem_1_general_jump (I • H) ht hε
  have hnorm : ‖I • H‖ = ‖H‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hanti : ((2 * I : ℂ)⁻¹) • (I • H - (I • H)ᴴ) = H := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hcoeff : (2 * I : ℂ)⁻¹ * 2 * I = 1 := by
      rw [mul_assoc]
      exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
    rw [hcoeff, one_smul]
  have hjump : (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H = (1 : Matrix ι ι ℂ) - (δ : ℂ) • (I • H) := by
    rw [mul_smul]
  refine ⟨δ, hδ, T, hT, by simpa only [hnorm] using hT_le, fun s hs ↦ ?_⟩
  rw [hjump]
  simpa only [hanti] using hbound s hs

/-- **Theorem 1** (`the1`, `main.tex:86-91`, supremum form):
uniform-in-time supremum diamond-norm error `sup_{0 ≤ s ≤ t} ‖e^{(T/t) s 𝒟_F} - e^{s ℒ_H}‖_◇ ≤ ε`
with `F = I - i δ H` and `T ≤ 2 ‖H‖² t² / ε`. -/
theorem theorem_1 {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * ‖H‖ ^ 2 * t ^ 2 / ε ∧
      sSup { r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t,
        r = diamondNorm
          (NormedSpace.exp (((T / t) * s) • dissipator ((1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H)) -
            unitaryChannel H s) } ≤ ε := by
  obtain ⟨δ, hδ, T, hT, hT_le, hbound⟩ := theorem_1_pointwise hH ht hε
  refine ⟨δ, hδ, T, hT, hT_le, ?_⟩
  refine csSup_le ⟨0, ⟨0, ⟨le_rfl, ht.le⟩, ?_⟩⟩ ?_
  · rw [← exp_hamiltonianSuperop_eq_unitaryChannel]
    simp [diamondNorm_zero]
  · rintro r ⟨s, hs, rfl⟩
    exact hbound s hs

/-- Diamond-norm bound `‖ℒ_H‖_◇ ≤ 2 ‖H‖` for a coherent Hamiltonian generator. -/
theorem diamondNorm_hamiltonianSuperop_le (H : Matrix ι ι ℂ) :
    diamondNorm (hamiltonianSuperop H) ≤ 2 * ‖H‖ := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  rw [stabilize_hamiltonianSuperop, hamiltonianSuperop_apply, Matrix.traceNorm_smul]
  set B : Matrix (ι × ι) (ι × ι) ℂ := H ⊗ₖ (1 : Matrix ι ι ℂ)
  have hB : ‖B‖ ≤ ‖H‖ := l2OpNorm_kronecker_one_le H
  have hX0 : 0 ≤ X.traceNorm := Matrix.traceNorm_nonneg X
  have hnorm_I : ‖(-I : ℂ)‖ = 1 := by simp
  rw [hnorm_I, one_mul, sub_eq_add_neg]
  calc (B * X + -(X * B)).traceNorm
      ≤ (B * X).traceNorm + (-(X * B)).traceNorm := Matrix.traceNorm_add_le _ _
    _ = (B * X).traceNorm + (X * B).traceNorm := by rw [Matrix.traceNorm_neg]
    _ ≤ ‖B‖ * X.traceNorm + X.traceNorm * ‖B‖ :=
        add_le_add (traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _)
          (traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _)
    _ ≤ ‖H‖ * 1 + 1 * ‖H‖ := by gcongr
    _ = 2 * ‖H‖ := by ring

private lemma diamondNorm_dissipator_sub_le_ub (A B : Matrix ι ι ℂ) :
    diamondNorm (dissipator A - dissipator B) ≤ 2 * (‖A‖ + ‖B‖) * ‖A - B‖ := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  have hX0 : 0 ≤ X.traceNorm := Matrix.traceNorm_nonneg X
  rw [stabilize_sub, stabilize_dissipator, stabilize_dissipator]
  change (dissipator (A ⊗ₖ (1 : Matrix ι ι ℂ)) X -
      dissipator (B ⊗ₖ (1 : Matrix ι ι ℂ)) X).traceNorm ≤ 2 * (‖A‖ + ‖B‖) * ‖A - B‖
  set P : Matrix (ι × ι) (ι × ι) ℂ := A ⊗ₖ (1 : Matrix ι ι ℂ)
  set Q : Matrix (ι × ι) (ι × ι) ℂ := B ⊗ₖ (1 : Matrix ι ι ℂ)
  have hP : ‖P‖ ≤ ‖A‖ := l2OpNorm_kronecker_one_le A
  have hQ : ‖Q‖ ≤ ‖B‖ := l2OpNorm_kronecker_one_le B
  have hPQ : ‖P - Q‖ ≤ ‖A - B‖ := by
    have hsub : P - Q = (A - B) ⊗ₖ (1 : Matrix ι ι ℂ) := by
      ext p q; simp [P, Q, Matrix.kroneckerMap_apply, sub_mul]
    rw [hsub]
    exact l2OpNorm_kronecker_one_le (A - B)
  have hsplit1 : P * X * Pᴴ - Q * X * Qᴴ = (P - Q) * X * Pᴴ + Q * X * (P - Q)ᴴ := by
    simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub]; abel
  have hsplit2 : Pᴴ * P - Qᴴ * Q = (P - Q)ᴴ * P + Qᴴ * (P - Q) := by
    simp only [sub_mul, mul_sub, Matrix.conjTranspose_sub]; abel
  have hPQ_tr : (P * X * Pᴴ - Q * X * Qᴴ).traceNorm ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
    rw [hsplit1]
    have ht1 : ((P - Q) * X * Pᴴ).traceNorm ≤ ‖A - B‖ * ‖A‖ := by
      calc ((P - Q) * X * Pᴴ).traceNorm
          ≤ ((P - Q) * X).traceNorm * ‖Pᴴ‖ := traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
        _ ≤ (‖P - Q‖ * X.traceNorm) * ‖Pᴴ‖ :=
            mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _) (norm_nonneg _)
        _ ≤ (‖A - B‖ * 1) * ‖A‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = ‖A - B‖ * ‖A‖ := by ring
    have ht2 : (Q * X * (P - Q)ᴴ).traceNorm ≤ ‖B‖ * ‖A - B‖ := by
      calc (Q * X * (P - Q)ᴴ).traceNorm
          ≤ (Q * X).traceNorm * ‖(P - Q)ᴴ‖ := traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
        _ ≤ (‖Q‖ * X.traceNorm) * ‖(P - Q)ᴴ‖ :=
            mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _) (norm_nonneg _)
        _ ≤ (‖B‖ * 1) * ‖A - B‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = ‖B‖ * ‖A - B‖ := by ring
    calc ((P - Q) * X * Pᴴ + Q * X * (P - Q)ᴴ).traceNorm
        ≤ ((P - Q) * X * Pᴴ).traceNorm + (Q * X * (P - Q)ᴴ).traceNorm := Matrix.traceNorm_add_le _ _
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := add_le_add ht1 ht2
      _ = (‖A‖ + ‖B‖) * ‖A - B‖ := by ring
  have hnorm_sq : ‖Pᴴ * P - Qᴴ * Q‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
    rw [hsplit2]
    calc ‖(P - Q)ᴴ * P + Qᴴ * (P - Q)‖
        ≤ ‖(P - Q)ᴴ * P‖ + ‖Qᴴ * (P - Q)‖ := norm_add_le _ _
      _ ≤ ‖(P - Q)ᴴ‖ * ‖P‖ + ‖Qᴴ‖ * ‖P - Q‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = ‖P - Q‖ * ‖P‖ + ‖Q‖ * ‖P - Q‖ := by
          rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := by gcongr
      _ = (‖A‖ + ‖B‖) * ‖A - B‖ := by ring
  have hdiff_eq : dissipator P X - dissipator Q X =
      (P * X * Pᴴ - Q * X * Qᴴ) +
        -((2⁻¹ : ℂ) • ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q))) := by
    simp only [dissipator_apply, sub_mul, mul_sub, smul_add, smul_sub]
    abel
  rw [hdiff_eq]
  have hhalf : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by simp
  calc ((P * X * Pᴴ - Q * X * Qᴴ) +
          -((2⁻¹ : ℂ) • ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q)))).traceNorm
      ≤ (P * X * Pᴴ - Q * X * Qᴴ).traceNorm +
          (-((2⁻¹ : ℂ) • ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q)))).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = (P * X * Pᴴ - Q * X * Qᴴ).traceNorm +
          2⁻¹ * ((Pᴴ * P - Qᴴ * Q) * X + X * (Pᴴ * P - Qᴴ * Q)).traceNorm := by
        rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul, hhalf]
    _ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ +
          2⁻¹ * (((Pᴴ * P - Qᴴ * Q) * X).traceNorm + (X * (Pᴴ * P - Qᴴ * Q)).traceNorm) := by
        gcongr
        exact Matrix.traceNorm_add_le _ _
    _ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ +
          2⁻¹ * (‖Pᴴ * P - Qᴴ * Q‖ * X.traceNorm + X.traceNorm * ‖Pᴴ * P - Qᴴ * Q‖) := by
        gcongr
        · exact traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _
        · exact traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
    _ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ +
          2⁻¹ * (((‖A‖ + ‖B‖) * ‖A - B‖) * 1 + 1 * ((‖A‖ + ‖B‖) * ‖A - B‖)) := by
        gcongr
    _ = 2 * (‖A‖ + ‖B‖) * ‖A - B‖ := by ring

private lemma dissipator_one_sub_add_rem (A R : Matrix ι ι ℂ) (δ : ℝ) :
    dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A + R) -
      δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) =
      (δ ^ 2) • dissipator A +
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R)) +
      (dissipator (-(δ : ℂ) • A + R) - dissipator (-(δ : ℂ) • A)) := by
  have hD_neg : dissipator (-(δ : ℂ) • A) = (δ ^ 2) • dissipator A := by
    rw [dissipator_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdecomp : dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A + R) =
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • ((-(δ : ℂ) • A + R)ᴴ - (-(δ : ℂ) • A + R))) +
        dissipator (-(δ : ℂ) • A + R) := by
    have hsplit : (1 : Matrix ι ι ℂ) - (δ : ℂ) • A + R =
        (1 : Matrix ι ι ℂ) + (-(δ : ℂ) • A + R) := by
      rw [sub_eq_add_neg, add_assoc, neg_smul]
    rw [hsplit]
    ext ρ a b
    change dissipator ((1 : Matrix ι ι ℂ) + (-(δ : ℂ) • A + R)) ρ a b =
      (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • ((-(δ : ℂ) • A + R)ᴴ - (-(δ : ℂ) • A + R))) ρ +
        dissipator (-(δ : ℂ) • A + R) ρ) a b
    simp only [dissipator_apply, hamiltonianSuperop_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hI : ∀ z : ℂ, (-I : ℂ) * ((2 * I : ℂ)⁻¹ * z) = -(2⁻¹ : ℂ) * z := fun z ↦ by
      rw [← mul_assoc]
      have hne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hc : (-I : ℂ) * (2 * I)⁻¹ = -(2⁻¹ : ℂ) := by field_simp
      rw [hc]
    simp only [hI]
    ring
  have hlin :
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • ((-(δ : ℂ) • A + R)ᴴ - (-(δ : ℂ) • A + R))) =
      δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) +
      hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R)) := by
    have hmat :
        ((2 * I : ℂ)⁻¹) • ((-(δ : ℂ) • A + R)ᴴ - (-(δ : ℂ) • A + R)) =
        (δ : ℂ) • (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) + ((2 * I : ℂ)⁻¹) • (Rᴴ - R) := by
      ext a b
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, map_neg,
        Complex.conj_ofReal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmat, hamiltonianSuperop_add, hamiltonianSuperop_real_smul]
  rw [hdecomp, hlin, hD_neg]
  abel

/-- General single-jump approximation with `O(δ²)` remainder (`gen1`, `main.tex:94-97`):
for any family `F : ℝ → Matrix ι ι ℂ` satisfying `‖F δ - (I - δ A)‖ ≤ C δ²` on `[0, δ₀)`,
setting `H = (A - Aᴴ) / (2i)` yields `0 < δ < δ₀` and
`0 ≤ T ≤ max (2 t / δ₀) (max (t * (‖A‖ + C + 1)) ((2 ‖A‖² + 8 C) t² / ε))`
such that `F δ` simulates `e^{s ℒ_H}` uniformly on `[0, t]` within diamond distance `ε`.
(For fixed `F`, `A`, `t`, the bound scales as `O_{A,C}(t² / ε)` as `ε → 0⁺`; when `C ≤ K ‖A‖²`,
this recovers the `O(‖A‖² t² / ε)` scaling of Eq. `gen1`.) -/
theorem theorem_1_general_jump_order_two (F : ℝ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
    (hF : ∀ δ ∈ Set.Ico (0 : ℝ) δ₀, ‖F δ - ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)‖ ≤ C * δ ^ 2)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, δ ∈ Set.Ioo 0 δ₀ ∧ ∃ T : ℝ, 0 ≤ T ∧
      T ≤ max (2 * t / δ₀) (max (t * (‖A‖ + C + 1)) ((2 * ‖A‖ ^ 2 + 8 * C) * t ^ 2 / ε)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp (((T / t) * s) • dissipator (F δ)) -
            unitaryChannel (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) s) ≤ ε := by
  let H : Matrix ι ι ℂ := ((2 * I : ℂ)⁻¹) • (A - Aᴴ)
  let M : ℝ := 2 * ‖A‖ ^ 2 + 8 * C
  by_cases hM : M = 0
  · have hA0 : A = 0 := by
      have hAnorm_sq : ‖A‖ ^ 2 = 0 := by
        have h1 : 0 ≤ 2 * ‖A‖ ^ 2 := by positivity
        have h2 : 0 ≤ 8 * C := by positivity
        nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hAnorm_sq)
    have hC0 : C = 0 := by
      have h1 : 0 ≤ 2 * ‖A‖ ^ 2 := by positivity
      linarith
    have hδ_mem : δ₀ / 2 ∈ Set.Ioo (0 : ℝ) δ₀ := ⟨half_pos hδ₀, half_lt_self hδ₀⟩
    refine ⟨δ₀ / 2, hδ_mem, 0, le_rfl, ?_, fun s _ ↦ ?_⟩
    · exact le_max_of_le_left (by positivity)
    · have hH0 : H = 0 := by simp [H, hA0]
      change diamondNorm (NormedSpace.exp (((0 / t) * s) • dissipator (F (δ₀ / 2))) -
        unitaryChannel H s) ≤ ε
      rw [hH0, ← exp_hamiltonianSuperop_eq_unitaryChannel, hamiltonianSuperop_zero]
      simp [diamondNorm_zero, hε.le]
  · have hM_pos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM)
    let b₁ : ℝ := δ₀ / 2
    let b₂ : ℝ := (‖A‖ + C + 1)⁻¹
    let b₃ : ℝ := ε / (M * t)
    let δ : ℝ := min b₁ (min b₂ b₃)
    have hb₁ : 0 < b₁ := half_pos hδ₀
    have hb₂ : 0 < b₂ := by positivity
    have hb₃ : 0 < b₃ := by positivity
    have hδ_pos : 0 < δ := lt_min hb₁ (lt_min hb₂ hb₃)
    have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    have hδ_le_b₂ : δ ≤ b₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_b₃ : δ ≤ b₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_le_one : δ ≤ 1 := by
      refine hδ_le_b₂.trans ?_
      rw [inv_le_one_iff₀]
      right
      linarith [norm_nonneg A]
    have hδA : δ * ‖A‖ ≤ 1 := by
      calc δ * ‖A‖ ≤ b₂ * ‖A‖ := mul_le_mul_of_nonneg_right hδ_le_b₂ (norm_nonneg A)
        _ = ‖A‖ / (‖A‖ + C + 1) := by simp only [b₂]; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
    have hδC : δ * C ≤ 1 := by
      calc δ * C ≤ b₂ * C := mul_le_mul_of_nonneg_right hδ_le_b₂ hC
        _ = C / (‖A‖ + C + 1) := by simp only [b₂]; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [norm_nonneg A]
    let T : ℝ := t / δ
    have hT_nn : 0 ≤ T := by positivity
    have hT_le :
        T ≤ max (2 * t / δ₀) (max (t * (‖A‖ + C + 1)) (M * t ^ 2 / ε)) := by
      rcases le_total b₁ (min b₂ b₃) with h1 | h1
      · have hδ_eq : δ = b₁ := min_eq_left h1
        refine le_max_of_le_left ?_
        simp only [T, hδ_eq, b₁]
        rw [div_div_eq_mul_div, mul_comm t 2]
      · have hδ_eq : δ = min b₂ b₃ := min_eq_right h1
        rcases le_total b₂ b₃ with h2 | h2
        · have hδ_eq2 : δ = b₂ := hδ_eq.trans (min_eq_left h2)
          refine le_max_of_le_right (le_max_of_le_left ?_)
          simp only [T, hδ_eq2, b₂, div_inv_eq_mul, le_rfl]
        · have hδ_eq2 : δ = b₃ := hδ_eq.trans (min_eq_right h2)
          refine le_max_of_le_right (le_max_of_le_right ?_)
          simp only [T, hδ_eq2, b₃, div_div_eq_mul_div]
          have hmul : t * (M * t) = M * t ^ 2 := by ring
          rw [hmul]
    refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, T, hT_nn, hT_le, fun s hs ↦ ?_⟩
    let R : Matrix ι ι ℂ := F δ - ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A)
    have hR_norm : ‖R‖ ≤ C * δ ^ 2 := hF δ ⟨hδ_pos.le, hδ_lt⟩
    have hF_eq : F δ = (1 : Matrix ι ι ℂ) - (δ : ℂ) • A + R := by
      simp only [R]; abel
    have hgen_diff : diamondNorm (dissipator (F δ) - δ • hamiltonianSuperop H) ≤ M * δ ^ 2 := by
      rw [hF_eq, dissipator_one_sub_add_rem A R δ]
      have ht1 : diamondNorm ((δ ^ 2) • dissipator A) ≤ (2 * ‖A‖ ^ 2) * δ ^ 2 := by
        rw [diamondNorm_real_smul, abs_of_nonneg (sq_nonneg δ)]
        calc δ ^ 2 * diamondNorm (dissipator A)
            ≤ δ ^ 2 * (2 * ‖A‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (diamondNorm_dissipator_le A) (sq_nonneg δ)
          _ = (2 * ‖A‖ ^ 2) * δ ^ 2 := mul_comm _ _
      have ht2 : diamondNorm (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R))) ≤
          2 * C * δ ^ 2 := by
        have hhalf : ‖((2 * I : ℂ)⁻¹)‖ = 2⁻¹ := by simp
        have hmat : ‖((2 * I : ℂ)⁻¹) • (Rᴴ - R)‖ ≤ C * δ ^ 2 := by
          rw [norm_smul, hhalf]
          have hsub : ‖Rᴴ - R‖ ≤ 2 * (C * δ ^ 2) := by
            calc ‖Rᴴ - R‖ ≤ ‖Rᴴ‖ + ‖R‖ := norm_sub_le _ _
              _ = ‖R‖ + ‖R‖ := by rw [Matrix.l2_opNorm_conjTranspose]
              _ ≤ C * δ ^ 2 + C * δ ^ 2 := add_le_add hR_norm hR_norm
              _ = 2 * (C * δ ^ 2) := by ring
          linarith
        calc diamondNorm (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R)))
            ≤ 2 * ‖((2 * I : ℂ)⁻¹) • (Rᴴ - R)‖ := diamondNorm_hamiltonianSuperop_le _
          _ ≤ 2 * (C * δ ^ 2) := mul_le_mul_of_nonneg_left hmat (by norm_num)
          _ = 2 * C * δ ^ 2 := by ring
      have ht3 : diamondNorm (dissipator (-(δ : ℂ) • A + R) - dissipator (-(δ : ℂ) • A)) ≤
          6 * C * δ ^ 2 := by
        have hnorm_dA : ‖-(δ : ℂ) • A‖ ≤ 1 := by
          rw [neg_smul, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
          exact hδA
        have hnorm_R1 : ‖R‖ ≤ 1 := by
          calc ‖R‖ ≤ C * δ ^ 2 := hR_norm
            _ = (δ * C) * δ := by ring
            _ ≤ 1 * 1 := mul_le_mul hδC hδ_le_one hδ_pos.le (by norm_num)
            _ = 1 := by norm_num
        have hsum_bd : ‖-(δ : ℂ) • A + R‖ + ‖-(δ : ℂ) • A‖ ≤ 3 := by
          linarith [norm_add_le (-(δ : ℂ) • A) R]
        have hdiff_R : (-(δ : ℂ) • A + R) - (-(δ : ℂ) • A) = R := add_sub_cancel_left _ _
        calc diamondNorm (dissipator (-(δ : ℂ) • A + R) - dissipator (-(δ : ℂ) • A))
            ≤ 2 * (‖-(δ : ℂ) • A + R‖ + ‖-(δ : ℂ) • A‖) *
                ‖(-(δ : ℂ) • A + R) - (-(δ : ℂ) • A)‖ :=
              diamondNorm_dissipator_sub_le_ub _ _
          _ = 2 * (‖-(δ : ℂ) • A + R‖ + ‖-(δ : ℂ) • A‖) * ‖R‖ := by rw [hdiff_R]
          _ ≤ 2 * 3 * (C * δ ^ 2) := by gcongr
          _ = 6 * C * δ ^ 2 := by ring
      calc diamondNorm
            ((δ ^ 2) • dissipator A + hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R)) +
              (dissipator (-(δ : ℂ) • A + R) - dissipator (-(δ : ℂ) • A)))
          ≤ diamondNorm ((δ ^ 2) • dissipator A +
                hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R))) +
              diamondNorm (dissipator (-(δ : ℂ) • A + R) - dissipator (-(δ : ℂ) • A)) :=
            diamondNorm_add_le _ _
        _ ≤ (diamondNorm ((δ ^ 2) • dissipator A) +
                diamondNorm (hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (Rᴴ - R)))) +
              diamondNorm (dissipator (-(δ : ℂ) • A + R) - dissipator (-(δ : ℂ) • A)) := by
            gcongr; exact diamondNorm_add_le _ _
        _ ≤ ((2 * ‖A‖ ^ 2) * δ ^ 2 + 2 * C * δ ^ 2) + 6 * C * δ ^ 2 := by gcongr
        _ = M * δ ^ 2 := by simp only [M]; ring
    rw [← exp_hamiltonianSuperop_eq_unitaryChannel]
    let L₁ : Superop ι := δ⁻¹ • dissipator (F δ)
    have hL₁_lind : IsLindbladian L₁ :=
      isLindbladian_smul (isPurelyDissipative_dissipator _).isLindbladian (inv_nonneg.mpr hδ_pos.le)
    have hL₂_lind : IsLindbladian (hamiltonianSuperop H) :=
      isLindbladian_hamiltonianSuperop (isHermitian_antiHermitianPart A)
    have htime : ((T / t) * s) • dissipator (F δ) = s • L₁ := by
      simp only [L₁, T, smul_smul]
      congr 1
      field_simp [ht.ne', hδ_pos.ne']
    have hdiff_eq : L₁ - hamiltonianSuperop H =
        δ⁻¹ • (dissipator (F δ) - δ • hamiltonianSuperop H) := by
      simp only [L₁, smul_sub, smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
    rw [htime]
    calc diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • hamiltonianSuperop H))
        ≤ s * diamondNorm (L₁ - hamiltonianSuperop H) := lemma_daml hL₁_lind hL₂_lind hs.1
      _ = s * (δ⁻¹ * diamondNorm (dissipator (F δ) - δ • hamiltonianSuperop H)) := by
          rw [hdiff_eq, diamondNorm_real_smul, abs_of_pos (inv_pos.mpr hδ_pos)]
      _ ≤ t * (δ⁻¹ * (M * δ ^ 2)) := by
          have h1 : δ⁻¹ * diamondNorm (dissipator (F δ) - δ • hamiltonianSuperop H) ≤
              δ⁻¹ * (M * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hgen_diff (inv_nonneg.mpr hδ_pos.le)
          exact mul_le_mul hs.2 h1 (mul_nonneg (inv_nonneg.mpr hδ_pos.le) (diamondNorm_nonneg _))
            ht.le
      _ = M * t * δ := by
          field_simp [hδ_pos.ne']
      _ ≤ M * t * b₃ := mul_le_mul_of_nonneg_left hδ_le_b₃ (by positivity)
      _ = ε := by
          simp only [b₃]
          field_simp [hM_pos.ne', ht.ne']

/-- Unitary-jump variant (`main.tex:98`): setting `F = e^{-i δ H}` (`H` Hermitian) yields a
single-jump purely dissipative Lindbladian with `𝒟_F = e^{δ ℒ_H} - 1` that simulates `e^{s ℒ_H}`
uniformly on `[0, t]` within diamond distance `ε` in total time `T ≤ 2 ‖H‖² t² / ε`. -/
theorem theorem_1_unitary_jump {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * ‖H‖ ^ 2 * t ^ 2 / ε ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp
              (((T / t) * s) • dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H))) -
            unitaryChannel H s) ≤ ε := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRatU
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  by_cases hH0 : H = 0
  · refine ⟨1, zero_lt_one, 0, le_rfl, by positivity, fun s _ ↦ ?_⟩
    subst hH0
    rw [← exp_hamiltonianSuperop_eq_unitaryChannel, hamiltonianSuperop_zero]
    simp [diamondNorm_zero, hε.le]
  · have hHnorm : 0 < ‖H‖ := norm_pos_iff.mpr hH0
    let δ : ℝ := ε / (2 * ‖H‖ ^ 2 * t)
    let T : ℝ := t / δ
    have hδ : 0 < δ := by positivity
    have hT_eq : T = 2 * ‖H‖ ^ 2 * t ^ 2 / ε := by
      simp only [T, δ]
      field_simp
    have hF_conj : (NormedSpace.exp ((-(δ : ℂ) * I) • H))ᴴ =
        NormedSpace.exp (((δ : ℂ) * I) • H) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def, map_mul,
        map_neg, Complex.conj_ofReal, Complex.conj_I, hH.eq, neg_mul, mul_neg, neg_neg]
    have hF_unit : (NormedSpace.exp ((-(δ : ℂ) * I) • H))ᴴ *
        NormedSpace.exp ((-(δ : ℂ) * I) • H) = 1 := by
      rw [hF_conj]
      have hcomm : Commute (((δ : ℂ) * I) • H) ((-(δ : ℂ) * I) • H) := by
        change (((δ : ℂ) * I) • H) * ((-(δ : ℂ) * I) • H) =
          ((-(δ : ℂ) * I) • H) * (((δ : ℂ) * I) • H)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
      rw [← NormedSpace.exp_add_of_commute hcomm]
      have hzero : ((δ : ℂ) * I) • H + (-(δ : ℂ) * I) • H = 0 := by
        rw [← add_smul]
        simp
      rw [hzero, NormedSpace.exp_zero]
    have hD_eq : dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) =
        NormedSpace.exp (δ • hamiltonianSuperop H) - 1 := by
      rw [exp_hamiltonianSuperop_eq_unitaryChannel]
      ext ρ i j
      change dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) ρ i j =
        (unitaryChannel H δ ρ - ρ) i j
      rw [dissipator_apply, unitaryChannel_apply, hF_unit, Matrix.one_mul, Matrix.mul_one, hF_conj]
      have hhalf : (2⁻¹ : ℂ) • (ρ + ρ) = ρ := by
        rw [← two_smul ℂ, smul_smul]
        norm_num
      rw [hhalf]
    have hgen_diff :
        diamondNorm (dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) -
          δ • hamiltonianSuperop H) ≤ 2 * δ ^ 2 * ‖H‖ ^ 2 := by
      let LH : Superop ι := hamiltonianSuperop H
      have hLH_lind : IsLindbladian LH := isLindbladian_hamiltonianSuperop hH
      have h0_lind : IsLindbladian (0 : Superop ι) := by
        rw [← hamiltonianSuperop_zero]
        exact isLindbladian_hamiltonianSuperop Matrix.isHermitian_zero
      have hrep : NormedSpace.exp (δ • LH) - 1 - δ • LH =
          ∫ u in (0 : ℝ)..δ, (NormedSpace.exp (u • LH) - 1) * LH := by
        have h1 : NormedSpace.exp (δ • LH) - 1 =
            ∫ u in (0 : ℝ)..δ, NormedSpace.exp (u • LH) * LH := by
          have hd := duhamel_exp_sub LH 0 δ
          have hcomm : ∀ u : ℝ, LH * NormedSpace.exp (u • LH) = NormedSpace.exp (u • LH) * LH :=
            fun u ↦ ((Commute.refl LH).smul_right u).exp_right
          simpa [hcomm] using hd
        have hconst : ∫ _ in (0 : ℝ)..δ, LH = δ • LH := by simp
        rw [h1, ← hconst]
        have hc : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • LH) * LH) :=
          (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
            continuous_const
        rw [← intervalIntegral.integral_sub (hc.intervalIntegrable 0 δ) intervalIntegrable_const]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp [sub_mul]
      rw [hD_eq, hrep]
      have hc : Continuous (fun u : ℝ ↦ (NormedSpace.exp (u • LH) - 1) * LH) :=
        ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).sub
          continuous_const).mul continuous_const
      refine (diamondNorm_intervalIntegral_le hδ.le hc.continuousOn).trans ?_
      have hint1 : IntervalIntegrable
          (fun u : ℝ ↦ diamondNorm ((NormedSpace.exp (u • LH) - 1) * LH))
          MeasureTheory.volume 0 δ :=
        (continuous_diamondNorm.comp hc).intervalIntegrable 0 δ
      have hint2 : IntervalIntegrable
          (fun u : ℝ ↦ u * diamondNorm LH ^ 2) MeasureTheory.volume 0 δ :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 δ
      have hmono :
          ∫ u in (0 : ℝ)..δ, diamondNorm ((NormedSpace.exp (u • LH) - 1) * LH) ≤
            ∫ u in (0 : ℝ)..δ, u * diamondNorm LH ^ 2 := by
        refine intervalIntegral.integral_mono_on hδ.le hint1 hint2 fun u hu ↦ ?_
        have hstep : diamondNorm (NormedSpace.exp (u • LH) - 1) ≤ u * diamondNorm LH := by
          simpa using lemma_daml hLH_lind h0_lind hu.1
        calc diamondNorm ((NormedSpace.exp (u • LH) - 1) * LH)
            ≤ diamondNorm (NormedSpace.exp (u • LH) - 1) * diamondNorm LH :=
              diamondNorm_mul_le _ _
          _ ≤ (u * diamondNorm LH) * diamondNorm LH :=
              mul_le_mul_of_nonneg_right hstep (diamondNorm_nonneg _)
          _ = u * diamondNorm LH ^ 2 := by ring
      have heval : ∫ u in (0 : ℝ)..δ, u * diamondNorm LH ^ 2 =
          (δ ^ 2 / 2) * diamondNorm LH ^ 2 := by
        rw [intervalIntegral.integral_mul_const]
        have hid : ∫ u in (0 : ℝ)..δ, u = δ ^ 2 / 2 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ ↦ u ^ 2 / 2) (f' := fun u : ℝ ↦ u)
            (fun u _ ↦ by
              have hd := ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2
              convert hd using 1
              · funext x; simp [sq]
              · simp)
            (continuous_id.intervalIntegrable 0 δ)
          simpa using hftc
        rw [hid]
      have hLH_bd : diamondNorm LH ^ 2 ≤ (2 * ‖H‖) ^ 2 :=
        pow_le_pow_left₀ (diamondNorm_nonneg _) (diamondNorm_hamiltonianSuperop_le H) 2
      calc ∫ u in (0 : ℝ)..δ, diamondNorm ((NormedSpace.exp (u • LH) - 1) * LH)
          ≤ (δ ^ 2 / 2) * diamondNorm LH ^ 2 := hmono.trans heval.le
        _ ≤ (δ ^ 2 / 2) * (2 * ‖H‖) ^ 2 := mul_le_mul_of_nonneg_left hLH_bd (by positivity)
        _ = 2 * δ ^ 2 * ‖H‖ ^ 2 := by ring
    refine ⟨δ, hδ, T, by rw [hT_eq]; positivity, hT_eq.le, fun s hs ↦ ?_⟩
    rw [← exp_hamiltonianSuperop_eq_unitaryChannel]
    let L₁ : Superop ι := δ⁻¹ • dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H))
    have hL₁_lind : IsLindbladian L₁ :=
      isLindbladian_smul (isPurelyDissipative_dissipator _).isLindbladian (inv_nonneg.mpr hδ.le)
    have htime : ((T / t) * s) • dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) = s • L₁ := by
      simp only [L₁, T, smul_smul]
      congr 1
      field_simp [ht.ne', hδ.ne']
    rw [htime]
    have hdiff_eq : L₁ - hamiltonianSuperop H =
        δ⁻¹ • (dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) - δ • hamiltonianSuperop H) := by
      simp only [L₁, smul_sub, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    calc diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • hamiltonianSuperop H))
        ≤ s * diamondNorm (L₁ - hamiltonianSuperop H) :=
          lemma_daml hL₁_lind (isLindbladian_hamiltonianSuperop hH) hs.1
      _ = s * (δ⁻¹ * diamondNorm
            (dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) - δ • hamiltonianSuperop H)) := by
          rw [hdiff_eq, diamondNorm_real_smul, abs_of_pos (inv_pos.mpr hδ)]
      _ ≤ t * (δ⁻¹ * (2 * δ ^ 2 * ‖H‖ ^ 2)) := by
          have hs_le : s ≤ t := hs.2
          have h1 : δ⁻¹ * diamondNorm
              (dissipator (NormedSpace.exp ((-(δ : ℂ) * I) • H)) - δ • hamiltonianSuperop H) ≤
              δ⁻¹ * (2 * δ ^ 2 * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgen_diff (inv_nonneg.mpr hδ.le)
          exact mul_le_mul hs_le h1 (mul_nonneg (inv_nonneg.mpr hδ.le) (diamondNorm_nonneg _))
            ht.le
      _ = ε := by
          simp only [δ]
          field_simp [hHnorm.ne', ht.ne']

/-- Multi-jump local decomposition variant (`main.tex:100-103`, Appendix A `main.tex:290-302`):
for `H = ∑ j ∈ s, H_j` with Hermitian `H_j`, assigning `F_j = I - i δ H_j` yields a purely
dissipative multi-jump Lindbladian approximating `e^{u ℒ_H}` uniformly on `[0, t]` within diamond
distance `ε` in total time `T ≤ 2 (∑ j ∈ s, ‖H_j‖²) t² / ε`. -/
theorem theorem_1_multi_jump {α : Type*} (s : Finset α) (Hj : α → Matrix ι ι ℂ)
    (hHj : ∀ j ∈ s, (Hj j).IsHermitian) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, 0 ≤ T ∧ T ≤ 2 * (∑ j ∈ s, ‖Hj j‖ ^ 2) * t ^ 2 / ε ∧
      ∀ u ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp
              (((T / t) * u) •
                pureDissipativeLindbladian s (fun j ↦ (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • Hj j)) -
            unitaryChannel (∑ j ∈ s, Hj j) u) ≤ ε := by
  let H : Matrix ι ι ℂ := ∑ j ∈ s, Hj j
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j hj ↦ (hHj j hj).eq
  let S : ℝ := ∑ j ∈ s, ‖Hj j‖ ^ 2
  by_cases hS : S = 0
  · have hzero : ∀ j ∈ s, Hj j = 0 := fun j hj ↦ by
      have hle : ‖Hj j‖ ^ 2 ≤ S :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖Hj k‖) hj
      have hsq : ‖Hj j‖ ^ 2 = 0 := le_antisymm (hS ▸ hle) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hH0 : H = 0 := Finset.sum_eq_zero hzero
    refine ⟨1, zero_lt_one, 0, le_rfl, by simp [S, hS], fun u _ ↦ ?_⟩
    rw [show ∑ j ∈ s, Hj j = H from rfl, hH0, ← exp_hamiltonianSuperop_eq_unitaryChannel,
      hamiltonianSuperop_zero]
    simp [diamondNorm_zero, hε.le]
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hS)
    let δ : ℝ := ε / (2 * S * t)
    let T : ℝ := t / δ
    have hδ : 0 < δ := by positivity
    have hT_eq : T = 2 * S * t ^ 2 / ε := by
      simp only [T, δ]
      field_simp
    refine ⟨δ, hδ, T, by rw [hT_eq]; positivity, hT_eq.le, fun u hu ↦ ?_⟩
    rw [← exp_hamiltonianSuperop_eq_unitaryChannel]
    let F : α → Matrix ι ι ℂ := fun j ↦ (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • Hj j
    let LD : Superop ι := pureDissipativeLindbladian s F
    have hLD_eq : LD = δ • hamiltonianSuperop H + (δ ^ 2) • ∑ j ∈ s, dissipator (Hj j) := by
      simp only [LD, pureDissipativeLindbladian_eq_sum, F, H, hamiltonianSuperop_sum,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ dissipator_one_sub_I_smul (hHj j hj) δ
    let L₁ : Superop ι := δ⁻¹ • LD
    have hL₁_eq : L₁ = hamiltonianSuperop H + δ • ∑ j ∈ s, dissipator (Hj j) := by
      simp only [L₁, hLD_eq, smul_add, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      congr 1
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    have hLD_lind : IsLindbladian LD := by
      rw [show LD = gkslLindbladian 0 s F from (gkslLindbladian_zero_eq s F).symm]
      exact isLindbladian_gksl Matrix.isHermitian_zero s F
    have hL₁_lind : IsLindbladian L₁ := isLindbladian_smul hLD_lind (inv_nonneg.mpr hδ.le)
    have htime : ((T / t) * u) • LD = u • L₁ := by
      simp only [L₁, T, smul_smul]
      congr 1
      field_simp [ht.ne', hδ.ne']
    rw [show pureDissipativeLindbladian s F = LD from rfl, htime]
    have hsum_bd : diamondNorm (∑ j ∈ s, dissipator (Hj j)) ≤ 2 * S := by
      calc diamondNorm (∑ j ∈ s, dissipator (Hj j))
          ≤ ∑ j ∈ s, diamondNorm (dissipator (Hj j)) := diamondNorm_sum_le s _
        _ ≤ ∑ j ∈ s, 2 * ‖Hj j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ diamondNorm_dissipator_le (Hj j)
        _ = 2 * S := by simp only [S, Finset.mul_sum]
    calc diamondNorm (NormedSpace.exp (u • L₁) - NormedSpace.exp (u • hamiltonianSuperop H))
        ≤ u * diamondNorm (L₁ - hamiltonianSuperop H) :=
          lemma_daml hL₁_lind (isLindbladian_hamiltonianSuperop hH) hu.1
      _ = u * (δ * diamondNorm (∑ j ∈ s, dissipator (Hj j))) := by
          rw [hL₁_eq, add_sub_cancel_left, diamondNorm_real_smul, abs_of_pos hδ]
      _ ≤ t * (δ * (2 * S)) := by
          have h1 : δ * diamondNorm (∑ j ∈ s, dissipator (Hj j)) ≤ δ * (2 * S) :=
            mul_le_mul_of_nonneg_left hsum_bd hδ.le
          exact mul_le_mul hu.2 h1 (mul_nonneg hδ.le (diamondNorm_nonneg _)) ht.le
      _ = ε := by
          simp only [δ]
          field_simp [hS_pos.ne', ht.ne']

/-- Corollary of Theorem 1 (`main.tex:136-140`, Appendix A `main.tex:304-317`):
any general GKSL Lindbladian `ℒ = ℒ_H + ∑ j, 𝒟_{F j}` can be simulated uniformly on `[0, t]`
within diamond distance `ε` by a purely dissipative Lindbladian with jumps
`F'₀ = I - i δ H` and `F'_j = √δ F_j` (`0 < δ ≤ 1`, so `‖F'_j‖ ≤ ‖F_j‖`), in total evolution time
`T ≤ max t (2 ‖H‖² t² / ε)` (with `T = 2 ‖H‖² t² / ε` whenever `H ≠ 0` and
`ε ≤ 2 ‖H‖² t`). -/
theorem corollary_general_lindbladian {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {m : ℕ} (F : Fin m → Matrix ι ι ℂ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ T : ℝ, 0 ≤ T ∧ T ≤ max t (2 * ‖H‖ ^ 2 * t ^ 2 / ε) ∧
      let F' : Option (Fin m) → Matrix ι ι ℂ := fun a ↦
        match a with
        | none => (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H
        | some j => (Real.sqrt δ : ℂ) • F j
      (∀ j : Fin m, ‖F' (some j)‖ ≤ ‖F j‖) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        diamondNorm
          (NormedSpace.exp (((T / t) * s) • pureDissipativeLindbladian Finset.univ F') -
            NormedSpace.exp (s • gkslLindbladian H Finset.univ F)) ≤ ε := by
  let L : Superop ι := gkslLindbladian H Finset.univ F
  have hL_lind : IsLindbladian L := isLindbladian_gksl hH Finset.univ F
  by_cases hH0 : H = 0
  · refine ⟨1, zero_lt_one, le_rfl, t, ht.le, le_max_left _ _, fun j ↦ by simp, fun s _ ↦ ?_⟩
    subst hH0
    have htime : (t / t) * s = s := by field_simp [ht.ne']
    rw [htime]
    have hEq : pureDissipativeLindbladian Finset.univ
        (fun a : Option (Fin m) ↦
          match a with
          | none => (1 : Matrix ι ι ℂ) - ((1 : ℝ) * I) • (0 : Matrix ι ι ℂ)
          | some j => (Real.sqrt 1 : ℂ) • F j) =
        gkslLindbladian (0 : Matrix ι ι ℂ) Finset.univ F := by
      rw [gkslLindbladian_zero_eq, pureDissipativeLindbladian_eq_sum,
        pureDissipativeLindbladian_eq_sum, Fintype.sum_option]
      have hnone : dissipator (1 : Matrix ι ι ℂ) = 0 := by
        simpa using dissipator_scalar_mul_one (ι := ι) 1
      simp [hnone]
    rw [hEq, sub_self, diamondNorm_zero]
    exact hε.le
  · have hHnorm : 0 < ‖H‖ := norm_pos_iff.mpr hH0
    let δ₀ : ℝ := ε / (2 * ‖H‖ ^ 2 * t)
    let δ : ℝ := min 1 δ₀
    let T : ℝ := t / δ
    have hδ₀ : 0 < δ₀ := by positivity
    have hδ : 0 < δ := lt_min zero_lt_one hδ₀
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ_le : δ ≤ δ₀ := min_le_right _ _
    have hT_le : T ≤ max t (2 * ‖H‖ ^ 2 * t ^ 2 / ε) := by
      rcases le_total (1 : ℝ) δ₀ with h1 | h1
      · have hδ_eq : δ = 1 := min_eq_left h1
        exact le_max_of_le_left (by simp [T, hδ_eq])
      · have hδ_eq : δ = δ₀ := min_eq_right h1
        refine le_max_of_le_right ?_
        have hT_eq : T = 2 * ‖H‖ ^ 2 * t ^ 2 / ε := by
          simp only [T, hδ_eq, δ₀]
          field_simp
        exact hT_eq.le
    refine ⟨δ, hδ, hδ_le_one, T, by positivity, hT_le, fun j ↦ ?_, fun s hs ↦ ?_⟩
    · dsimp only
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hδ_le_one)
    let F' : Option (Fin m) → Matrix ι ι ℂ := fun a ↦
      match a with
      | none => (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H
      | some j => (Real.sqrt δ : ℂ) • F j
    let L' : Superop ι := pureDissipativeLindbladian Finset.univ F'
    have hL'_eq : L' = δ • L + (δ ^ 2) • dissipator H := by
      simp only [L', pureDissipativeLindbladian_eq_sum, Fintype.sum_option, F',
        dissipator_one_sub_I_smul hH δ, L, gkslLindbladian_eq_add, smul_add, Finset.smul_sum]
      have hsum :
          ∑ j : Fin m, dissipator ((Real.sqrt δ : ℂ) • F j) =
            ∑ j : Fin m, δ • dissipator (F j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dissipator_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ),
          Real.sq_sqrt hδ.le]
      rw [hsum]
      abel
    have hL'_lind : IsLindbladian L' := by
      rw [show L' = gkslLindbladian 0 Finset.univ F' from
        (gkslLindbladian_zero_eq Finset.univ F').symm]
      exact isLindbladian_gksl Matrix.isHermitian_zero Finset.univ F'
    let L₁ : Superop ι := δ⁻¹ • L'
    have hL₁_eq : L₁ = L + δ • dissipator H := by
      simp only [L₁, hL'_eq, smul_add, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      congr 1
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    have hL₁_lind : IsLindbladian L₁ := isLindbladian_smul hL'_lind (inv_nonneg.mpr hδ.le)
    have htime : ((T / t) * s) • L' = s • L₁ := by
      simp only [L₁, T, smul_smul]
      congr 1
      field_simp [ht.ne', hδ.ne']
    rw [show pureDissipativeLindbladian Finset.univ F' = L' from rfl, htime]
    calc diamondNorm (NormedSpace.exp (s • L₁) - NormedSpace.exp (s • L))
        ≤ s * diamondNorm (L₁ - L) := lemma_daml hL₁_lind hL_lind hs.1
      _ = s * (δ * diamondNorm (dissipator H)) := by
          rw [hL₁_eq, add_sub_cancel_left, diamondNorm_real_smul, abs_of_pos hδ]
      _ ≤ t * (δ * (2 * ‖H‖ ^ 2)) := by
          have h1 : δ * diamondNorm (dissipator H) ≤ δ * (2 * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (diamondNorm_dissipator_le H) hδ.le
          exact mul_le_mul hs.2 h1 (mul_nonneg hδ.le (diamondNorm_nonneg _)) ht.le
      _ ≤ t * (δ₀ * (2 * ‖H‖ ^ 2)) := by
          have h1 : δ * (2 * ‖H‖ ^ 2) ≤ δ₀ * (2 * ‖H‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hδ_le (by positivity)
          exact mul_le_mul_of_nonneg_left h1 ht.le
      _ = ε := by
          simp only [δ₀]
          field_simp [hHnorm.ne', ht.ne']

/-- Implication 2: State-independent Zeno-adjacent freezing (`main.tex:191-195`).
Adding the jump operator `F = δ^{-1/2} (I + i δ H)` cancels `-i [H, ·]` leaving `δ 𝒟_H`, so
for any `t > 0`, `ε > 0`, choosing `δ = ε / (2 ‖H‖² t)` freezes every state within `ε`. -/
theorem implication_zeno_freezing {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ) :
    hamiltonianSuperop H +
      dissipator ((Real.sqrt δ⁻¹ : ℂ) • ((1 : Matrix ι ι ℂ) + ((δ : ℂ) * I) • H)) =
      δ • dissipator H := by
  have h1 : (1 : Matrix ι ι ℂ) + ((δ : ℂ) * I) • H =
      (1 : Matrix ι ι ℂ) - (((-δ : ℝ) : ℂ) * I) • H := by
    simp [sub_neg_eq_add]
  rw [dissipator_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (inv_nonneg.mpr hδ.le), h1, dissipator_one_sub_I_smul hH (-δ)]
  simp only [neg_sq, smul_add, smul_smul, neg_smul, smul_neg, inv_mul_cancel₀ hδ.ne', one_smul]
  have hsq : δ⁻¹ * δ ^ 2 = δ := by field_simp [hδ.ne']
  rw [hsq]
  abel

/-- Quantitative Zeno-adjacent freezing error bound (`main.tex:195`): for `t ≥ 0` and `δ > 0`,
`‖e^{t (ℒ_H + 𝒟_F)} - id‖_◇ ≤ 2 t δ ‖H‖²`, hence `‖ρ(t) - ρ‖₁ ≤ 2 t δ ‖H‖²` for every density
matrix `ρ`. -/
theorem implication_zeno_freezing_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    diamondNorm
      (NormedSpace.exp
          (t • (hamiltonianSuperop H +
            dissipator ((Real.sqrt δ⁻¹ : ℂ) • ((1 : Matrix ι ι ℂ) + ((δ : ℂ) * I) • H)))) -
        1) ≤ 2 * t * δ * ‖H‖ ^ 2 := by
  rw [implication_zeno_freezing hH hδ]
  have hL₁ : IsLindbladian (δ • dissipator H) :=
    isLindbladian_smul (isPurelyDissipative_dissipator H).isLindbladian hδ.le
  have hL₂ : IsLindbladian (0 : Superop ι) := by
    rw [← hamiltonianSuperop_zero]
    exact isLindbladian_hamiltonianSuperop Matrix.isHermitian_zero
  have h := lemma_daml hL₁ hL₂ ht
  simp only [smul_zero, NormedSpace.exp_zero, sub_zero, diamondNorm_real_smul, abs_of_pos hδ] at h
  calc diamondNorm (NormedSpace.exp (t • (δ • dissipator H)) - 1)
      ≤ t * (δ * diamondNorm (dissipator H)) := h
    _ ≤ t * (δ * (2 * ‖H‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (diamondNorm_dissipator_le H) hδ.le) ht
    _ = 2 * t * δ * ‖H‖ ^ 2 := by ring

/-- Implication 4: GKSL gauge invariance (`main.tex:201-206`).
For any unitary matrix `U ∈ U(m)` and complex shifts `c : Fin m → ℂ`, setting
`F'_i = ∑_j U_{ij} F_j + c_i I` and `H' = H - (i/2) ∑_i (c_i^* F'_i - c_i (F'_i)ᴴ)`
preserves the GKSL Lindbladian identically. -/
theorem implication_gauge_invariance {m : ℕ} (H : Matrix ι ι ℂ) (F : Fin m → Matrix ι ι ℂ)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (c : Fin m → ℂ) :
    let F' : Fin m → Matrix ι ι ℂ := fun i ↦ (∑ j : Fin m, U i j • F j) + c i • 1
    let H' : Matrix ι ι ℂ :=
      H - (I * (2⁻¹ : ℂ)) • ∑ i : Fin m, (star (c i) • F' i - c i • (F' i)ᴴ)
    gkslLindbladian H' Finset.univ F' = gkslLindbladian H Finset.univ F := by
  intro F' H'
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hU_orth : ∀ j k : Fin m, ∑ i : Fin m, star (U i k) * U i j = if k = j then 1 else 0 := by
    intro j k
    have h := congrFun (congrFun hU_mul k) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  let G : Fin m → Matrix ι ι ℂ := fun i ↦ ∑ j : Fin m, U i j • F j
  have hF'_eq : ∀ i, F' i = G i + c i • 1 := fun _ ↦ rfl
  have hsum_G_mul : ∀ ρ : Matrix ι ι ℂ,
      ∑ i : Fin m, G i * ρ * (G i)ᴴ = ∑ j : Fin m, F j * ρ * (F j)ᴴ := fun ρ ↦ by
    ext a b
    simp only [G, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul]
    calc ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m,
            star (U i k) * (U i j * (F j * ρ * (F k)ᴴ) a b)
        = ∑ k : Fin m, ∑ j : Fin m,
            (∑ i : Fin m, star (U i k) * U i j) * (F j * ρ * (F k)ᴴ) a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ k : Fin m, ∑ j : Fin m,
            (if k = j then (1 : ℂ) else 0) * (F j * ρ * (F k)ᴴ) a b := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hU_orth j k]
      _ = ∑ j : Fin m, (F j * ρ * (F j)ᴴ) a b := by
          simp
  have hsum_GG : ∑ i : Fin m, (G i)ᴴ * G i = ∑ j : Fin m, (F j)ᴴ * F j := by
    ext a b
    simp only [G, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
      Finset.mul_sum, Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
            U i j * (star (U i k) * ((F k)ᴴ * F j) a b)
        = ∑ j : Fin m, ∑ k : Fin m,
            (∑ i : Fin m, star (U i k) * U i j) * ((F k)ᴴ * F j) a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ j : Fin m, ∑ k : Fin m,
            (if k = j then (1 : ℂ) else 0) * ((F k)ᴴ * F j) a b := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hU_orth j k]
      _ = ∑ j : Fin m, ((F j)ᴴ * F j) a b := by
          simp
  ext ρ a b
  have hshift_one : ∀ i : Fin m,
      star (c i) • F' i - c i • (F' i)ᴴ = star (c i) • G i - c i • (G i)ᴴ := fun i ↦ by
    simp only [hF'_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, smul_add, smul_smul, mul_comm (c i) (star (c i))]
    abel
  have hD_shift : ∀ i : Fin m,
      dissipator (F' i) ρ =
        dissipator (G i) ρ +
          (2⁻¹ : ℂ) • ((star (c i) • G i - c i • (G i)ᴴ) * ρ -
            ρ * (star (c i) • G i - c i • (G i)ᴴ)) := fun i ↦ by
    ext x y
    simp only [hF'_eq, dissipator_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hH'_apply :
      hamiltonianSuperop H' ρ =
        hamiltonianSuperop H ρ -
          (2⁻¹ : ℂ) • ∑ i : Fin m,
            ((star (c i) • G i - c i • (G i)ᴴ) * ρ - ρ * (star (c i) • G i - c i • (G i)ᴴ)) := by
    simp only [H', hamiltonianSuperop_apply, hshift_one]
    ext x y
    have hI2 : ∀ z : ℂ, -I * (I * (2⁻¹ : ℂ) * z) = (2⁻¹ : ℂ) * z := fun z ↦ by
      have : I * I = -1 := Complex.I_mul_I
      linear_combination -(2⁻¹ : ℂ) * z * this
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hI2,
      Finset.sum_sub_distrib]
    ring
  have hsum_F' :
      ∑ i : Fin m, dissipator (F' i) ρ =
        ∑ j : Fin m, dissipator (F j) ρ +
          (2⁻¹ : ℂ) • ∑ i : Fin m,
            ((star (c i) • G i - c i • (G i)ᴴ) * ρ - ρ * (star (c i) • G i - c i • (G i)ᴴ)) := by
    have h1 : ∑ i : Fin m, dissipator (F' i) ρ =
        (∑ i : Fin m, dissipator (G i) ρ) +
          (2⁻¹ : ℂ) • ∑ i : Fin m,
            ((star (c i) • G i - c i • (G i)ᴴ) * ρ - ρ * (star (c i) • G i - c i • (G i)ᴴ)) := by
      simp only [hD_shift, Finset.sum_add_distrib, Finset.smul_sum]
    have h2 : ∑ i : Fin m, dissipator (G i) ρ = ∑ j : Fin m, dissipator (F j) ρ := by
      simp only [dissipator_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_G_mul, hsum_GG]
    rw [h1, h2]
  have htotal : gkslLindbladian H' Finset.univ F' ρ = gkslLindbladian H Finset.univ F ρ := by
    rw [gkslLindbladian_apply, gkslLindbladian_apply, hH'_apply, hsum_F']
    abel
  exact congrFun (congrFun htotal a) b

/-- **Counterexample for literal `main.tex:204` (Implication 4)**:
`main.tex:204` writes `H' = -(i/2) ∑_i (c_i^* F'_i - c_i (F'_i)ᴴ)`, omitting the leading `H` term
(which vanishes only when `H = 0`, as in `main.tex:206`). For `H = diag(1, -1)` (`σ_z`), `F = 0`,
`U = I`, and `c = 0`, literal `main.tex:204` gives `H'_lit = 0` and `F' = 0`, failing to preserve
`gkslLindbladian`. `implication_gauge_invariance` restores the leading `H`. -/
theorem implication_gauge_invariance_literal_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let U : Matrix (Fin 1) (Fin 1) ℂ := 1
    let c : Fin 1 → ℂ := 0
    let F' : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ (∑ j : Fin 1, U i j • F j) + c i • 1
    let H'_lit : Matrix (Fin 2) (Fin 2) ℂ :=
      -(I * (2⁻¹ : ℂ)) • ∑ i : Fin 1, (star (c i) • F' i - c i • (F' i)ᴴ)
    H.IsHermitian ∧ U ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      gkslLindbladian H'_lit Finset.univ F' ≠ gkslLindbladian H Finset.univ F := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  let F : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
  let U : Matrix (Fin 1) (Fin 1) ℂ := 1
  let c : Fin 1 → ℂ := 0
  let F' : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ (∑ j : Fin 1, U i j • F j) + c i • 1
  let H'_lit : Matrix (Fin 2) (Fin 2) ℂ :=
    -(I * (2⁻¹ : ℂ)) • ∑ i : Fin 1, (star (c i) • F' i - c i • (F' i)ᴴ)
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hU : U ∈ Matrix.unitaryGroup (Fin 1) ℂ := Submonoid.one_mem _
  refine ⟨hH, hU, fun heq ↦ ?_⟩
  have hF' : F' = 0 := by ext i a b; simp [F', F, c]
  have hH' : H'_lit = 0 := by simp [H'_lit, c]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have h01 := congrFun (congrFun (congrArg (fun L : Superop (Fin 2) ↦ L ρ) heq) 0) 1
  have hlhs : gkslLindbladian H'_lit Finset.univ F' ρ 0 1 = 0 := by
    simp [gkslLindbladian_apply, hH', hF', hamiltonianSuperop_apply, dissipator_apply]
  have hrhs : gkslLindbladian H Finset.univ F ρ 0 1 = -2 * I := by
    rw [gkslLindbladian_apply, hamiltonianSuperop_apply]
    have hD0 : ∑ j : Fin 1, dissipator (F j) ρ = 0 := by simp [F, dissipator_apply]
    rw [hD0, add_zero]
    simp only [H, ρ, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, smul_eq_mul]
    norm_num
    ring
  rw [hlhs, hrhs] at h01
  have hI : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact hI h01.symm

/-- Specialization of `implication_gauge_invariance` (`main.tex:206`): starting from `H = 0` and
`F₀ = I - i δ H₀` (`H₀` Hermitian) with `U = I` and `c = -1`, the gauge transform produces
`F'₀ = -i δ H₀` and `H' = δ H₀`, recovering `𝒟_{I - i δ H₀} = δ ℒ_{H₀} + δ² 𝒟_{H₀}`. -/
theorem implication_gauge_invariance_pure_dissipation {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (δ : ℝ) :
    let F : Fin 1 → Matrix ι ι ℂ := fun _ ↦ (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H₀
    let U : Matrix (Fin 1) (Fin 1) ℂ := 1
    let c : Fin 1 → ℂ := fun _ ↦ -1
    let F' : Fin 1 → Matrix ι ι ℂ := fun i ↦ (∑ j : Fin 1, U i j • F j) + c i • 1
    let H' : Matrix ι ι ℂ :=
      (0 : Matrix ι ι ℂ) - (I * (2⁻¹ : ℂ)) • ∑ i : Fin 1, (star (c i) • F' i - c i • (F' i)ᴴ)
    F' = (fun _ ↦ -(((δ : ℂ) * I) • H₀)) ∧
    H' = (δ : ℂ) • H₀ ∧
    gkslLindbladian H' Finset.univ F' = gkslLindbladian 0 Finset.univ F := by
  intro F U c F' H'
  have hF' : F' = (fun _ ↦ -(((δ : ℂ) * I) • H₀)) := by
    ext i a b
    fin_cases i
    simp [F', U, F, c]
    ring
  have hH' : H' = (δ : ℂ) • H₀ := by
    have hconj : (-(((δ : ℂ) * I) • H₀))ᴴ = ((δ : ℂ) * I) • H₀ := by
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Complex.star_def, map_mul,
        Complex.conj_ofReal, Complex.conj_I, hH₀.eq, mul_neg, neg_smul, neg_neg]
    simp only [H', hF', Fin.sum_univ_one, c, star_neg, star_one, neg_smul, one_smul, sub_neg_eq_add,
      hconj, zero_sub]
    ext a b
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination -((δ : ℂ) * H₀ a b) * hI2
  exact ⟨hF', hH', implication_gauge_invariance 0 F (Submonoid.one_mem _) c⟩

end Papers.arxiv_2604_18533

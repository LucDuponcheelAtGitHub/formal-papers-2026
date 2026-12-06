module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_10926.PositivityPreservers
public import Papers.arxiv_2602_10926.SequenceFrechet
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Properties of $K$-Positivity Preservers, Fréchet Closedness, and Convolutions

This module formalizes Chapter 5, Sections 5.3–5.4 (*Properties of $K$-Positivity Preservers* and
*Positivity Preserver with Constant Coefficients and the Convolution of Sequences*) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».isMvMomentMeasure_dirac`,
  `Papers.«arxiv-2602.10926».isPositivityPreserver_polyPow_momentSeq`: non-constant-coefficient
  positivity preservers from powers of polynomials and moment sequences.
- `Papers.«arxiv-2602.10926».uniDiffOp`,
  `Papers.«arxiv-2602.10926».exists_positivityPreserver_unbounded_coeff_degree`: existence of
  univariate positivity preservers with arbitrarily fast growing coefficient degrees via inductive
  Hankel determinant bounds.
- `Papers.«arxiv-2602.10926».DegPreservingDiffSeries`,
  `Papers.«arxiv-2602.10926».degPreservingDiffSeriesEquiv`,
  `Papers.«arxiv-2602.10926».isFrechetSpace_degPreservingDiffSeries`,
  `Papers.«arxiv-2602.10926».isFrechetSpace_formalDiffSeries`,
  `Papers.«arxiv-2602.10926».isClosed_kPositivityPreserver_degPreserving`,
  `Papers.«arxiv-2602.10926».isClosed_kPositivityPreserver_degPreserving_complex`: Fréchet space
  structures on degree-preserving and formal differential series, and closedness of the set of
  degree-preserving $K$-positivity preservers.
- `Papers.«arxiv-2602.10926».constDiffOp`, `Papers.«arxiv-2602.10926».seqBinomialConv`,
  `Papers.«arxiv-2602.10926».seqBinomialConvPow`, `Papers.«arxiv-2602.10926».constDiffOp_comp`,
  `Papers.«arxiv-2602.10926».constDiffOp_comm`: constant-coefficient differential operators $D(s)$
  and binomial sequence convolution $s * t$.
- `Papers.«arxiv-2602.10926».translationOp`, `Papers.«arxiv-2602.10926».eval_translationOp`,
  `Papers.«arxiv-2602.10926».heatOp`, `Papers.«arxiv-2602.10926».heatMomentSeq`,
  `Papers.«arxiv-2602.10926».isMvMomentMeasure_heatMomentSeq_gaussianReal`,
  `Papers.«arxiv-2602.10926».isPositivityPreserver_heatOp`,
  `Papers.«arxiv-2602.10926».not_isPositivityPreserver_heatOp_of_neg`,
  `Papers.«arxiv-2602.10926».expPowDerivOp`,
  `Papers.«arxiv-2602.10926».not_isPositivityPreserver_expPowDerivOp`: translation, heat, and
  higher-order exponential differential operator examples and counterexamples.
- `Papers.«arxiv-2602.10926».conv_dirac_dirac`,
  `Papers.«arxiv-2602.10926».isMvMomentMeasure_conv`,
  `Papers.«arxiv-2602.10926».isMvMomentSeq_seqBinomialConv`,
  `Papers.«arxiv-2602.10926».isMvMomentMeasure_convolutionPower`: additive convolution of
  representing measures and binomial convolution of moment sequences.

## Source correspondence

Corresponds to Chapter 5, Sections 5.3–5.4 (lines 2532–2891) and related
Problems (Ch. 5, Problem 3, Ch. 5, Problem 4, Ch. 5, Problem 5,
Ch. 5, Problem 6, and lines 4487–4501) of `arXiv:2602.10926v1`:
- Non-constant coefficient example (lines 2540–2558): `isPositivityPreserver_polyPow_momentSeq`.
- Unbounded coefficient-degree proposition (lines 2570–2622):
  `exists_positivityPreserver_unbounded_coeff_degree`.
- Definition 60, Lemma 61, Remark (lines
  2625–2672): `DegPreservingDiffSeries`, `isFrechetSpace_degPreservingDiffSeries`,
  `isFrechetSpace_formalDiffSeries`.
- Lemma 63 (lines 2676–2707): `isClosed_kPositivityPreserver_degPreserving`,
  `isClosed_kPositivityPreserver_degPreserving_complex`.
- Example 64 and Ch. 5, Problem 3 (lines 2719–2731, 2860–2866):
  `translationOp`, `eval_translationOp`, `isPositivityPreserver_translationOp`.
- Example 65, Ch. 5, Problem 4, and negative-$t$ problem (lines 2734–2746, 2869–2875,
  4487–4493): `heatOp`, `isMvMomentMeasure_heatMomentSeq_gaussianReal`,
  `isPositivityPreserver_heatOp`, `not_isPositivityPreserver_heatOp_of_neg`.
- Example 66 (lines 2752–2764): `expPowDerivOp`,
  `not_isPositivityPreserver_expPowDerivOp`.
- Definition 67, Eq. (24), Lemma 69 (lines
  2779–2813): `constDiffOp`, `seqBinomialConv`, `constDiffOp_comp`, `constDiffOp_comm`.
- Definition 70, Theorem 71, and Dirac problem (lines 2816–2840,
  4496–4501): `conv_dirac_dirac`, `isMvMomentMeasure_conv`, `isMvMomentSeq_seqBinomialConv`,
  `isMvMomentMeasure_convolutionPower`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10926

open MeasureTheory MvPolynomial Polynomial Set Topology
open scoped Matrix MeasureTheory NNReal Nat

private lemma isMvMomentMeasure_of_monomials {n : ℕ} {s : (Fin n →₀ ℕ) → ℝ}
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (hmom : ∀ α : Fin n →₀ ℕ,
      Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ ∧
        ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ = s α) :
    ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) Set.univ μ := by
  rw [ProbabilityTheory.isMvMomentMeasure_iff]
  refine ⟨inferInstance, inferInstance, inferInstance, by simp, fun p ↦ ?_⟩
  have hsum : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) =
      fun x : Fin n → ℝ ↦ ∑ α ∈ p.support, p.coeff α * ∏ i : Fin n, x i ^ α i :=
    funext fun x ↦ by rw [MvPolynomial.eval_eq']
  refine ⟨hsum ▸ integrable_finsetSum p.support fun α _ ↦ (hmom α).1.const_mul (p.coeff α), ?_⟩
  rw [hsum, integral_finsetSum p.support fun α _ ↦ (hmom α).1.const_mul (p.coeff α),
    mvRieszFunctional_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [integral_const_mul, (hmom α).2]

private lemma monomial_moment_of_isMvMomentMeasure {n : ℕ} {s : (Fin n →₀ ℕ) → ℝ}
    {μ : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) Set.univ μ)
    (α : Fin n →₀ ℕ) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μ ∧
      ∫ x : Fin n → ℝ, (∏ i : Fin n, x i ^ α i) ∂μ = s α := by
  obtain ⟨_, _, _, _, hrep⟩ := (ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ
  let pα : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (MvPolynomial.X i) ^ α i
  have hev : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x pα) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i := funext fun x ↦ by simp [pα]
  obtain ⟨hint, heq⟩ := hrep pα
  rw [hev] at hint heq
  exact ⟨hint, heq.symm.trans (mvRieszFunctional_X_pow_prod s α)⟩

/-! ### 1. Non-Constant Coefficients and Arbitrary Degree Growth -/

section NonConstantAndDegreeGrowth

/-- The Dirac measure $\delta_a$ on $\mathbb{R}^n$ represents the monomial evaluation moment
sequence $(a^\alpha)_{\alpha \in \mathbb{N}_0^n}$. -/
theorem isMvMomentMeasure_dirac {n : ℕ} (a : Fin n → ℝ) :
    ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (fun α ↦ ∏ i : Fin n, a i ^ α i)) Set.univ (Measure.dirac a) := by
  rw [ProbabilityTheory.isMvMomentMeasure_iff]
  refine ⟨inferInstance, inferInstance, inferInstance, by simp, fun p ↦ ?_⟩
  exact ⟨integrable_dirac (by simp), by rw [integral_dirac, mvRieszFunctional_def, eval_eq']⟩

/-- For every point $a \in \mathbb{R}^n$, the sequence $(a^\alpha)_{\alpha \in \mathbb{N}_0^n}$
is an $\mathbb{R}^n$-moment sequence. -/
theorem isMvMomentSeq_dirac {n : ℕ} (a : Fin n → ℝ) :
    IsMvMomentSeq Set.univ (fun α ↦ ∏ i : Fin n, a i ^ α i) :=
  ⟨Measure.dirac a, isMvMomentMeasure_dirac a⟩

/-- If $p = (p_1, \dots, p_n) \in \mathbb{R}[x_1,\dots,x_n]^n$ and $s$ is an $\mathbb{R}^n$-moment
sequence, then $\sum_{\alpha} \frac{s_\alpha}{\alpha!} p^\alpha \partial^\alpha$ is a positivity
preserver. -/
theorem isPositivityPreserver_polyPow_momentSeq {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) ℝ) {s : (Fin n →₀ ℕ) → ℝ}
    (hs : IsMvMomentSeq Set.univ s) :
    IsPositivityPreserver
      (diffOpOfCoeffs (fun α ↦ (s α / (multiFactorial α : ℝ)) • ∏ i : Fin n, p i ^ α i)) := by
  rw [isPositivityPreserver_diffOpOfCoeffs_iff]
  intro y
  have hseq :
      (fun α : Fin n →₀ ℕ ↦
          (multiFactorial α : ℝ) *
            MvPolynomial.eval y ((s α / (multiFactorial α : ℝ)) • ∏ i : Fin n, p i ^ α i)) =
        fun α ↦ (∏ i : Fin n, (MvPolynomial.eval y (p i)) ^ α i) * s α := by
    funext α
    have hne : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_prod]
    simp_rw [map_pow]; field_simp [hne]
  rw [hseq]
  exact isMvMomentSeq_mul (isMvMomentSeq_dirac (fun i ↦ MvPolynomial.eval y (p i))) hs

/-- Univariate polynomial differential operator
$f \mapsto \sum_{j=0}^{\deg f} q_j \cdot f^{(j)}$ on $\mathbb{R}[X]$. -/
@[nolint defsWithUnderscore]
def uniDiffOp (q : ℕ → ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun f := ∑ j ∈ Finset.range (f.natDegree + 1), q j * (Polynomial.derivative^[j] f)
  map_add' f g := by
    let d := max f.natDegree g.natDegree
    have hsub : ∀ p : ℝ[X], p.natDegree ≤ d →
        (∑ j ∈ Finset.range (p.natDegree + 1), q j * (Polynomial.derivative^[j] p)) =
          ∑ j ∈ Finset.range (d + 1), q j * (Polynomial.derivative^[j] p) := fun p hp ↦
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun j _ hj ↦ by
        rw [Polynomial.iterate_derivative_eq_zero (not_lt.mp (Finset.mem_range.not.mp hj)),
          mul_zero]
    rw [hsub (f + g) (Polynomial.natDegree_add_le f g), hsub f (le_max_left _ _),
      hsub g (le_max_right _ _), ← Finset.sum_add_distrib]
    have hiter : ∀ j : ℕ, Polynomial.derivative^[j] (f + g) =
        Polynomial.derivative^[j] f + Polynomial.derivative^[j] g := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hiter j, mul_add]
  map_smul' r f := by
    have hsub :
        (∑ j ∈ Finset.range ((r • f).natDegree + 1), q j * (Polynomial.derivative^[j] (r • f))) =
          ∑ j ∈ Finset.range (f.natDegree + 1), q j * (Polynomial.derivative^[j] (r • f)) :=
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Polynomial.natDegree_smul_le r f)))
        fun j _ hj ↦ by
          rw [Polynomial.iterate_derivative_eq_zero (not_lt.mp (Finset.mem_range.not.mp hj)),
            mul_zero]
    rw [hsub, RingHom.id_apply, Finset.smul_sum]
    have hiter : ∀ j : ℕ, Polynomial.derivative^[j] (r • f) = r • Polynomial.derivative^[j] f :=
      fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ih => simp only [Function.iterate_succ_apply', ih, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hiter j, mul_smul_comm]

/-- Definitional formula for `uniDiffOp`. -/
theorem uniDiffOp_def (q : ℕ → ℝ[X]) (f : ℝ[X]) :
    uniDiffOp q f = ∑ j ∈ Finset.range (f.natDegree + 1), q j * (Polynomial.derivative^[j] f) :=
  by rfl

/-- Application formula for `uniDiffOp`. -/
theorem uniDiffOp_apply (q : ℕ → ℝ[X]) (f : ℝ[X]) :
    uniDiffOp q f = ∑ j ∈ Finset.range (f.natDegree + 1), q j * (Polynomial.derivative^[j] f) :=
  by rfl

private lemma posDef_of_schur_extend {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    {d : ℝ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosDef) (hschur : 0 < d - dotProduct b (A⁻¹ *ᵥ b))
    (hAA : ∀ i j : Fin m, M i.castSucc j.castSucc = A i j)
    (hAb : ∀ i : Fin m, M i.castSucc (Fin.last m) = b i)
    (hbA : ∀ j : Fin m, M (Fin.last m) j.castSucc = b j)
    (hMd : M (Fin.last m) (Fin.last m) = d) : M.PosDef := by
  have hAsymm : Aᵀ = A := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq i) j
  have hM_herm : M.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rfl
    · rw [hAb j', hbA j']
    · rw [hbA i', hAb i']
    · rw [hAA j' i', hAA i' j', ← Matrix.transpose_apply A i' j', hAsymm]
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
  let v : Fin m → ℝ := fun i ↦ x i.castSucc
  let t : ℝ := x (Fin.last m)
  let u : Fin m → ℝ := A⁻¹ *ᵥ b
  let w : Fin m → ℝ := v + t • u
  have hAu : A *ᵥ u = b := by rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hquad_M : dotProduct (star x) (M *ᵥ x) =
      dotProduct v (A *ᵥ v) + 2 * t * dotProduct b v + d * t ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin m,
        x i.castSucc * ((∑ j : Fin m, M i.castSucc j.castSucc * x j.castSucc) +
          M i.castSucc (Fin.last m) * x (Fin.last m)) =
        v i * (∑ j : Fin m, A i j * v j) + t * (b i * v i) := fun i ↦ by
      simp_rw [hAA i, hAb i]; dsimp only [v, t]; ring
    have h2 : x (Fin.last m) * ((∑ j : Fin m, M (Fin.last m) j.castSucc * x j.castSucc) +
          M (Fin.last m) (Fin.last m) * x (Fin.last m)) =
        t * (∑ j : Fin m, b j * v j) + d * t ^ 2 := by
      simp_rw [hbA, hMd]; dsimp only [v, t]; ring
    simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hquad_w : dotProduct w (A *ᵥ w) =
      dotProduct v (A *ᵥ v) + 2 * t * dotProduct b v + t ^ 2 * dotProduct b u := by
    have hAw : A *ᵥ w = A *ᵥ v + t • b := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAu]
    have huAv : dotProduct u (A *ᵥ v) = dotProduct b v := by
      rw [Matrix.dotProduct_mulVec, ← hAsymm, Matrix.vecMul_transpose, hAu]
    rw [hAw, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, huAv, dotProduct_comm v b, dotProduct_comm u b]
    simp only [smul_eq_mul]; ring
  have hsplit : dotProduct (star x) (M *ᵥ x) =
      dotProduct w (A *ᵥ w) + (d - dotProduct b u) * t ^ 2 := by linarith [hquad_M, hquad_w]
  rw [hsplit]
  by_cases ht : t = 0
  · have hv : v ≠ 0 := fun hv0 ↦ hx (funext fun i ↦ Fin.lastCases ht (fun j ↦ congrFun hv0 j) i)
    have hw : w = v := by simp [w, ht]
    rw [hw, ht, sq, mul_zero, mul_zero, add_zero]
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hv
  · have hw_nn : 0 ≤ dotProduct w (A *ᵥ w) := by
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact (show (0 : ℝ) < dotProduct w (A *ᵥ w) by
          simpa [star_trivial] using hA.dotProduct_mulVec_pos hw0).le
    linarith [mul_pos hschur (sq_pos_of_ne_zero ht)]

private lemma det_extend_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    {d : ℝ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hdet : A.det ≠ 0)
    (hAA : ∀ i j : Fin m, M i.castSucc j.castSucc = A i j)
    (hAb : ∀ i : Fin m, M i.castSucc (Fin.last m) = b i)
    (hbA : ∀ j : Fin m, M (Fin.last m) j.castSucc = b j)
    (hMd : M (Fin.last m) (Fin.last m) = d) :
    M.det = d * A.det - dotProduct b (Matrix.mulVec A.adjugate b) ∧
      d - dotProduct b (A⁻¹ *ᵥ b) = M.det / A.det := by
  let e : Fin m ⊕ Unit ≃ Fin (m + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun s ↦ by cases s with | inl i => simp | inr u => cases u; simp
      right_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
  let B : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ ↦ b i
  let C : Matrix Unit (Fin m) ℝ := Matrix.of fun _ j ↦ b j
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ d
  have hsub : M.submatrix e e = Matrix.fromBlocks A B C D := by
    ext i j
    cases i with
    | inl i' => cases j with
      | inl j' => simpa [e, B, C, D] using hAA i' j'
      | inr u => cases u; simpa [e, B, C, D] using hAb i'
    | inr u => cases u; cases j with
      | inl j' => simpa [e, B, C, D] using hbA j'
      | inr v => cases v; simpa [e, B, C, D] using hMd
  have : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  have hMdet : M.det = A.det * (D - C * ⅟A * B).det := by
    rw [← Matrix.det_submatrix_equiv_self e M, hsub, Matrix.det_fromBlocks₁₁]
  have hCAB : (C * A⁻¹ * B) () () = dotProduct b (A⁻¹ *ᵥ b) := by
    calc (C * A⁻¹ * B) () ()
        = ∑ j : Fin m, (∑ i : Fin m, b i * A⁻¹ i j) * b j := by
          simp only [Matrix.mul_apply, C, B, Matrix.of_apply]
      _ = ∑ j : Fin m, ∑ i : Fin m, b i * (A⁻¹ i j * b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, ∑ j : Fin m, b i * (A⁻¹ i j * b j) := Finset.sum_comm
      _ = dotProduct b (A⁻¹ *ᵥ b) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hDdet : (D - C * ⅟A * B).det = d - dotProduct b (A⁻¹ *ᵥ b) := by
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.invOf_eq_nonsing_inv A, hCAB]; rfl
  have hinv_adj :
      dotProduct b (A⁻¹ *ᵥ b) = (A.det)⁻¹ * dotProduct b (Matrix.mulVec A.adjugate b) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨?_, by rw [hMdet, hDdet, mul_div_cancel_left₀ _ hdet]⟩
  rw [hMdet, hDdet, hinv_adj, mul_sub, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul, mul_comm A.det d]

private def polyBoundC (Q : ℝ[X]) : ℝ :=
  2 + (∑ d ∈ Q.support, |Q.coeff d|) * (2 : ℝ) ^ Q.natDegree

private def polyBoundK (Q : ℝ[X]) : ℕ :=
  Q.natDegree + Nat.ceil (∑ d ∈ Q.support, |Q.coeff d|) + 1

private lemma polyBoundC_pos (Q : ℝ[X]) : 0 < polyBoundC Q := by
  have : 0 ≤ ∑ d ∈ Q.support, |Q.coeff d| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp only [polyBoundC]; positivity

private lemma polyBoundK_pos (Q : ℝ[X]) : 0 < polyBoundK Q := by
  dsimp only [polyBoundK]; omega

private lemma one_add_abs_eval_le_polyBound (Q : ℝ[X]) {r : ℕ} (hr : 0 < r) (y : ℝ) :
    1 + |Q.eval y| ≤ polyBoundC Q + y ^ (2 * polyBoundK Q * r) := by
  set M : ℝ := ∑ d ∈ Q.support, |Q.coeff d|
  set D : ℕ := Q.natDegree
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQ_bound : |Q.eval y| ≤ M * (max 1 |y|) ^ D := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg y) (le_max_right 1 |y|) d).trans
        (pow_le_pow_right₀ (le_max_left 1 |y|) (Polynomial.le_natDegree_of_mem_supp d hd)))
      (abs_nonneg _)
  have heven : y ^ (2 * polyBoundK Q * r) = |y| ^ (2 * polyBoundK Q * r) := by
    have hmul : 2 * polyBoundK Q * r = 2 * (polyBoundK Q * r) := by ring
    rw [hmul, pow_mul y 2, pow_mul |y| 2, sq_abs]
  have hpow_nn : 0 ≤ y ^ (2 * polyBoundK Q * r) := by rw [heven]; positivity
  by_cases hy : |y| ≤ 2
  · have h1 : |Q.eval y| ≤ M * (2 : ℝ) ^ D :=
      hQ_bound.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (max_le (by norm_num) hy) D) hM_nn)
    dsimp only [polyBoundC]; linarith
  · push Not at hy
    have h1y : 1 ≤ |y| := by linarith
    have hM_le : M ≤ |y| ^ Nat.ceil M :=
      (Nat.le_ceil M).trans ((by exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil M)).le :
        (Nat.ceil M : ℝ) ≤ (2 : ℝ) ^ Nat.ceil M).trans (pow_le_pow_left₀ (by norm_num) hy.le _))
    have hexp : Nat.ceil M + D ≤ 2 * polyBoundK Q * r := by
      have hk : Nat.ceil M + D ≤ polyBoundK Q := by
        change Nat.ceil M + D ≤ D + Nat.ceil M + 1; omega
      calc Nat.ceil M + D ≤ polyBoundK Q := hk
        _ ≤ polyBoundK Q * r := Nat.le_mul_of_pos_right _ hr
        _ ≤ 2 * (polyBoundK Q * r) := by omega
        _ = 2 * polyBoundK Q * r := by ring
    rw [max_eq_right h1y] at hQ_bound
    have h2 : |Q.eval y| ≤ y ^ (2 * polyBoundK Q * r) := by
      calc |Q.eval y| ≤ M * |y| ^ D := hQ_bound
        _ ≤ |y| ^ Nat.ceil M * |y| ^ D :=
            mul_le_mul_of_nonneg_right hM_le (pow_nonneg (abs_nonneg y) D)
        _ = |y| ^ (Nat.ceil M + D) := (pow_add |y| _ _).symm
        _ ≤ |y| ^ (2 * polyBoundK Q * r) := pow_le_pow_right₀ h1y hexp
        _ = y ^ (2 * polyBoundK Q * r) := heven.symm
    have hc1 : 1 ≤ polyBoundC Q := by
      change 1 ≤ 2 + M * (2 : ℝ) ^ D
      have : 0 ≤ M * (2 : ℝ) ^ D := by positivity
      linarith
    linarith

private def prop32Poly (r : ℕ → ℕ) (ck : ℕ → ℝ × ℕ) (j : ℕ) : ℝ[X] :=
  if Even j then
    Polynomial.C (ck (j / 2)).1 + Polynomial.X ^ (2 * (ck (j / 2)).2 * r (j / 2))
  else 0

private def prop32Next (r : ℕ → ℕ) (ck : ℕ → ℝ × ℕ) (m : ℕ) : ℝ × ℕ :=
  let Ap : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] :=
    Matrix.of fun i j ↦ prop32Poly r ck ((i : ℕ) + (j : ℕ))
  let bp : Fin (m + 1) → ℝ[X] := fun i ↦ prop32Poly r ck ((i : ℕ) + (m + 1))
  let Q : ℝ[X] := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), bp i * Ap.adjugate i j * bp j
  (polyBoundC Q, polyBoundK Q)

private def prop32Step (r : ℕ → ℕ) : ℕ → (ℕ → ℝ × ℕ)
  | 0 => fun _ ↦ (1, 1)
  | m + 1 => Function.update (prop32Step r m) (m + 1) (prop32Next r (prop32Step r m) m)

private lemma prop32Step_eq_of_le (r : ℕ → ℕ) {m₁ m₂ j : ℕ} (hm : m₁ ≤ m₂) (hj : j ≤ m₁) :
    prop32Step r m₂ j = prop32Step r m₁ j := by
  induction m₂, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [prop32Step, Function.update_of_ne (by omega), ih]

private lemma prop32Poly_step_eq (r : ℕ → ℕ) {m₁ m₂ t : ℕ} (hm : m₁ ≤ m₂) (ht : t ≤ 2 * m₁ + 1) :
    prop32Poly r (prop32Step r m₂) t = prop32Poly r (prop32Step r m₁) t := by
  dsimp only [prop32Poly]
  split_ifs with hev
  · rw [prop32Step_eq_of_le r hm (by omega)]
  · rfl

private lemma prop32Step_invariant (r : ℕ → ℕ) (hr : ∀ i, 0 < r i) (m : ℕ) :
    (∀ j ≤ m, 0 < (prop32Step r m j).1 ∧ 0 < (prop32Step r m j).2) ∧
      ∀ y : ℝ,
        (hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r m) j).eval y) (m + 1)).PosDef ∧
          1 ≤ (hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r m) j).eval y) (m + 1)).det := by
  induction m with
  | zero =>
    refine ⟨fun j _ ↦ by simp [prop32Step], fun y ↦ ?_⟩
    have hp0 : (prop32Poly r (prop32Step r 0) 0).eval y = 1 + y ^ (2 * r 0) := by
      simp [prop32Poly, prop32Step]
    have h1le : 1 ≤ (prop32Poly r (prop32Step r 0) 0).eval y := by
      rw [hp0, pow_mul]; linarith [pow_nonneg (sq_nonneg y) (r 0)]
    have hdet : (hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r 0) j).eval y) 1).det =
        (prop32Poly r (prop32Step r 0) 0).eval y := by
      rw [Matrix.det_unique, hankelMatrix_apply]; rfl
    change (hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r 0) j).eval y) 1).PosDef ∧
      1 ≤ (hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r 0) j).eval y) 1).det
    refine ⟨?_, hdet.symm ▸ h1le⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hankelMatrix _ 1) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
    have hsum : dotProduct (star x)
        (hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r 0) j).eval y) 1 *ᵥ x) =
        (prop32Poly r (prop32Step r 0) 0).eval y * (x 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, hankelMatrix_apply,
        Fin.val_zero, add_zero]; ring
    rw [hsum]
    exact mul_pos (by linarith) (sq_pos_of_ne_zero hx0)
  | succ m ih =>
    obtain ⟨ih_pos, ih_mat⟩ := ih
    let Ap : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] :=
      Matrix.of fun i j ↦ prop32Poly r (prop32Step r m) ((i : ℕ) + (j : ℕ))
    let bp : Fin (m + 1) → ℝ[X] := fun i ↦ prop32Poly r (prop32Step r m) ((i : ℕ) + (m + 1))
    let Q : ℝ[X] := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), bp i * Ap.adjugate i j * bp j
    have hnext : prop32Step r (m + 1) (m + 1) = (polyBoundC Q, polyBoundK Q) := by
      simp [prop32Step, prop32Next, Ap, bp, Q]
    refine ⟨fun j hj ↦ ?_, fun y ↦ ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [hnext]; exact ⟨polyBoundC_pos Q, polyBoundK_pos Q⟩
      · rw [prop32Step_eq_of_le r (Nat.le_succ m) (Nat.lt_succ_iff.mp hlt)]
        exact ih_pos j (Nat.lt_succ_iff.mp hlt)
    · obtain ⟨hA_pd, hA_det⟩ := ih_mat y
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r m) j).eval y) (m + 1)
      let b : Fin (m + 1) → ℝ := fun i ↦ (bp i).eval y
      let d : ℝ := (prop32Poly r (prop32Step r (m + 1)) (2 * (m + 1))).eval y
      let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r (m + 1)) j).eval y) (m + 2)
      have hAA : ∀ i j : Fin (m + 1), M i.castSucc j.castSucc = A i j := fun i j ↦ by
        simp only [M, A, hankelMatrix_apply, Fin.val_castSucc]
        rw [prop32Poly_step_eq r (Nat.le_succ m) (by omega)]
      have hAb : ∀ i : Fin (m + 1), M i.castSucc (Fin.last (m + 1)) = b i := fun i ↦ by
        simp only [M, b, bp, hankelMatrix_apply, Fin.val_castSucc, Fin.val_last]
        rw [prop32Poly_step_eq r (Nat.le_succ m) (by omega)]
      have hbA : ∀ j : Fin (m + 1), M (Fin.last (m + 1)) j.castSucc = b j := fun j ↦ by
        simp only [M, b, bp, hankelMatrix_apply, Fin.val_castSucc, Fin.val_last, add_comm]
        rw [prop32Poly_step_eq r (Nat.le_succ m) (by omega)]
      have hMd : M (Fin.last (m + 1)) (Fin.last (m + 1)) = d := by
        simp only [M, d, hankelMatrix_apply, Fin.val_last, two_mul]
      have hA_map : (Polynomial.evalRingHom y).mapMatrix Ap = A := by
        ext i j; simp [Ap, A, hankelMatrix_apply]
      have hQ_eval : Q.eval y = dotProduct b (Matrix.mulVec A.adjugate b) := by
        have hadj : ∀ i j : Fin (m + 1), (Ap.adjugate i j).eval y = A.adjugate i j := fun i j ↦ by
          have h := congrFun (congrFun ((Polynomial.evalRingHom y).map_adjugate Ap) i) j
          rwa [hA_map] at h
        change (Polynomial.evalRingHom y) Q = _
        simp only [Q, map_sum, map_mul, Polynomial.coe_evalRingHom, dotProduct, Matrix.mulVec,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hadj i j]; dsimp only [b]; ring
      have hd_ge : 1 + |Q.eval y| ≤ d := by
        have hev : Even (2 * (m + 1)) := ⟨m + 1, two_mul _⟩
        have hdiv : 2 * (m + 1) / 2 = m + 1 := Nat.mul_div_right (m + 1) two_pos
        have hd_val : d = polyBoundC Q + y ^ (2 * polyBoundK Q * r (m + 1)) := by
          simp [d, prop32Poly, hev, hdiv, hnext]
        exact hd_val ▸ one_add_abs_eval_le_polyBound Q (hr (m + 1)) y
      obtain ⟨hMdet, hschur_eq⟩ := det_extend_eq (by linarith : A.det ≠ 0) hAA hAb hbA hMd
      have hMdet_ge : 1 ≤ M.det := by
        rw [hMdet, ← hQ_eval]
        have h1 : 1 + |Q.eval y| ≤ d * A.det :=
          (by linarith : 1 + |Q.eval y| ≤ d * 1).trans
            (mul_le_mul_of_nonneg_left hA_det (by linarith [abs_nonneg (Q.eval y)]))
        linarith [le_abs_self (Q.eval y)]
      have hschur_pos : 0 < d - dotProduct b (A⁻¹ *ᵥ b) :=
        hschur_eq.symm ▸ div_pos (by linarith) (by linarith)
      exact ⟨posDef_of_schur_extend hA_pd hschur_pos hAA hAb hbA hMd, hMdet_ge⟩

private lemma eval_aeval_X_zero (x : Fin 1 → ℝ) (g : ℝ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) g) =
      g.eval (x 0) := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial m c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private lemma aeval_X_zero_iterate_derivative (j : ℕ) (f : ℝ[X]) :
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
        (Polynomial.derivative^[j] f) =
      iterPDeriv (Finsupp.single (0 : Fin 1) j)
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', iterPDeriv_single, pow_succ', mul_apply_eq_comp,
      ← iterPDeriv_single, ← ih]
    set g := Polynomial.derivative^[j] f
    induction g using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial k a =>
      cases k with
      | zero =>
        simp [← Polynomial.C_mul_X_pow_eq_monomial]
      | succ k =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X_pow]
        simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq, map_natCast]
        change MvPolynomial.C a * ((↑(k + 1) : MvPolynomial (Fin 1) ℝ) *
            MvPolynomial.X (0 : Fin 1) ^ k) =
          MvPolynomial.pderiv (0 : Fin 1)
            (MvPolynomial.C a * MvPolynomial.X (0 : Fin 1) ^ (k + 1))
        rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
          Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
        simp [smul_eq_mul, nsmul_eq_mul]

private lemma aeval_X_zero_uniDiffOp (q : ℕ → ℝ[X]) (f : ℝ[X]) :
    Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) (uniDiffOp q f) =
      diffOpOfCoeffs
        (fun α : Fin 1 →₀ ℕ ↦
          Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) (q (α 0)))
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) f) := by
  let emb : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 1) ℝ := Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  have hdeg : (emb f).totalDegree ≤ f.natDegree := by
    nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow f]
    rw [map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    simp only [emb, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((MvPolynomial.totalDegree_pow _ _).trans (by simp)).trans
      (Polynomial.le_natDegree_of_mem_supp k hk)
  rw [diffOpOfCoeffs_eq_sum_le _ _ hdeg, uniDiffOp_apply, map_sum]
  refine Finset.sum_bij (fun j _ ↦ Finsupp.single (0 : Fin 1) j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_multiIndexLe, multiDeg_single]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · intro j₁ _ j₂ _ h; simpa using congrArg (fun α : Fin 1 →₀ ℕ ↦ α 0) h
  · intro α hα
    refine ⟨α 0, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_), by ext; simp⟩
    have hle := mem_multiIndexLe.mp hα
    rwa [multiDeg_eq_sum, Fin.sum_univ_one] at hle
  · intro j _; rw [map_mul, aeval_X_zero_iterate_derivative]; simp [emb]

/-- **Unbounded Coefficient-Degree Positivity Preserver**: for every sequence $(r_i)_{i \in
\mathbb{N}_0}$ of positive integers, there exist sequences $c_i > 0$ and $k_i > 0$ such that
defining $p_{2i}(x) = c_i + x^{2 k_i r_i}$ and $p_{2i+1}(x) = 0$, the differential operator
$T = \sum_{j \in \mathbb{N}_0} \frac{p_j}{j!} \partial_x^j$ is a positivity preserver both on
`MvPolynomial (Fin 1) ℝ` and on `ℝ[X]`. -/
theorem exists_positivityPreserver_unbounded_coeff_degree (r : ℕ → ℕ) (hr : ∀ i, 0 < r i) :
    ∃ (c : ℕ → ℝ) (k : ℕ → ℕ), (∀ i, 0 < c i) ∧ (∀ i, 0 < k i) ∧
      let p : ℕ → ℝ[X] := fun j ↦
        if Even j then Polynomial.C (c (j / 2)) + Polynomial.X ^ (2 * k (j / 2) * r (j / 2))
        else 0
      (∀ i, p (2 * i) = Polynomial.C (c i) + Polynomial.X ^ (2 * k i * r i)) ∧
      (∀ i, p (2 * i + 1) = 0) ∧
      IsPositivityPreserver
        (diffOpOfCoeffs fun α : Fin 1 →₀ ℕ ↦
          ((multiFactorial α : ℝ)⁻¹) •
            Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) (p (α 0))) ∧
      ∀ f ∈ uniPosCone Set.univ,
        uniDiffOp (fun j ↦ Polynomial.C ((j.factorial : ℝ)⁻¹) * p j) f ∈ uniPosCone Set.univ := by
  let ck : ℕ → ℝ × ℕ := fun i ↦ prop32Step r i i
  refine ⟨fun i ↦ (ck i).1, fun i ↦ (ck i).2,
    fun i ↦ ((prop32Step_invariant r hr i).1 i le_rfl).1,
    fun i ↦ ((prop32Step_invariant r hr i).1 i le_rfl).2, ?_⟩
  dsimp only
  let p : ℕ → ℝ[X] := fun j ↦
    if Even j then Polynomial.C (ck (j / 2)).1 + Polynomial.X ^ (2 * (ck (j / 2)).2 * r (j / 2))
    else 0
  have hp_even : ∀ i, p (2 * i) =
      Polynomial.C (ck i).1 + Polynomial.X ^ (2 * (ck i).2 * r i) := fun i ↦ by
    have hev : Even (2 * i) := ⟨i, two_mul i⟩
    simp [p, hev, Nat.mul_div_right i two_pos]
  have hp_odd : ∀ i, p (2 * i + 1) = 0 := fun i ↦ by
    simp [p, Nat.not_even_iff_odd.mpr ⟨i, rfl⟩]
  have hpres : IsPositivityPreserver
      (diffOpOfCoeffs fun α : Fin 1 →₀ ℕ ↦
        ((multiFactorial α : ℝ)⁻¹) •
          Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) (p (α 0))) := by
    rw [isPositivityPreserver_diffOpOfCoeffs_iff]
    intro y
    have hseq :
        (fun α : Fin 1 →₀ ℕ ↦
            (multiFactorial α : ℝ) *
              MvPolynomial.eval y
                (((multiFactorial α : ℝ)⁻¹) •
                  Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)
                    (p (α 0)))) =
          fun α : Fin 1 →₀ ℕ ↦ (p (α 0)).eval (y 0) := by
      funext α
      have hne : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_aeval_X_zero,
        ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hseq]
    have hhankel : IsHankelPosSemidef (fun j ↦ (p j).eval (y 0)) := by
      rw [isHankelPosSemidef_iff_posSemidef_hankelMatrix]
      intro N
      cases N with
      | zero =>
        exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hankelMatrix _ 0)
          fun _ ↦ by simp
      | succ m =>
        have hmat : hankelMatrix (fun j ↦ (p j).eval (y 0)) (m + 1) =
            hankelMatrix (fun j ↦ (prop32Poly r (prop32Step r m) j).eval (y 0)) (m + 1) := by
          ext i j
          simp only [hankelMatrix_apply]
          have hpoly : p ((i : ℕ) + (j : ℕ)) =
              prop32Poly r (prop32Step r m) ((i : ℕ) + (j : ℕ)) := by
            dsimp only [p, prop32Poly, ck]
            split_ifs with hev
            · rw [(prop32Step_eq_of_le r (by omega : ((i : ℕ) + (j : ℕ)) / 2 ≤ m) le_rfl).symm]
            · rfl
          rw [hpoly]
        rw [hmat]
        exact ((prop32Step_invariant r hr m).2 (y 0)).1.posSemidef
    obtain ⟨μ, _, hfin, _, hmom⟩ :=
      (isUniMomentSeq_univ_iff_isHamburgerMomentSeq _).mpr
        (isHamburgerMomentSeq_iff_isHankelPosSemidef.mpr hhankel)
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    rw [isMvMomentSeq_iff_exists_monomial_measure]
    refine ⟨μ.map e.symm, inferInstance, Measure.isFiniteMeasure_map μ e.symm, by simp, fun α ↦ ?_⟩
    have hcomp : (fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ α i) ∘ e.symm =
        fun u : ℝ ↦ u ^ α 0 := by ext u; simp [e]
    refine ⟨e.symm.measurableEmbedding.integrable_map_iff.mpr (hcomp ▸ (hmom (α 0)).1), ?_⟩
    rw [integral_map e.symm.measurable.aemeasurable
      (by fun_prop : Continuous fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ α i).aestronglyMeasurable]
    simpa [e] using (hmom (α 0)).2
  refine ⟨hp_even, hp_odd, hpres, fun f hf u _ ↦ ?_⟩
  let emb : ℝ[X] →ₐ[ℝ] MvPolynomial (Fin 1) ℝ := Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
  have hcoeff_eq :
      (fun α : Fin 1 →₀ ℕ ↦ emb (Polynomial.C ((α 0).factorial : ℝ)⁻¹ * p (α 0))) =
        fun α : Fin 1 →₀ ℕ ↦ ((multiFactorial α : ℝ)⁻¹) • emb (p (α 0)) := by
    funext α
    rw [show multiFactorial α = (α 0).factorial from by rw [multiFactorial_def, Fin.prod_univ_one],
      map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul]
  have hnonneg : 0 ≤ MvPolynomial.eval (fun _ : Fin 1 ↦ u)
      (emb (uniDiffOp (fun j ↦ Polynomial.C ((j.factorial : ℝ)⁻¹) * p j) f)) := by
    rw [aeval_X_zero_uniDiffOp, hcoeff_eq]
    exact hpres (emb f) (fun x _ ↦ (eval_aeval_X_zero x f).symm ▸ hf (x 0) trivial)
      (fun _ ↦ u) trivial
  rwa [eval_aeval_X_zero] at hnonneg

end NonConstantAndDegreeGrowth

/-! ### 2. Degree-Preserving Differential Series Fréchet Space and Closedness -/

section DegreePreservingFrechet

/-- Index set $\{(\alpha, \beta) \in \mathbb{N}_0^n \times \mathbb{N}_0^n : |\beta| \le |\alpha|\}$
parameterizing coefficients of degree-preserving differential series. -/
@[nolint defsWithUnderscore]
abbrev DegPreservingIndex (n : ℕ) : Type :=
  {ab : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) // multiDeg ab.2 ≤ multiDeg ab.1}

/-- The space $\mathbb{K}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$ of formal
differential operator coefficient families $(p_\alpha)_{\alpha \in \mathbb{N}_0^n}$ satisfying
$\deg(p_\alpha) \le |\alpha|$ for every $\alpha \in \mathbb{N}_0^n$. -/
@[ext]
structure DegPreservingDiffSeries (n : ℕ) (𝕜 : Type*) [CommSemiring 𝕜] where
  /-- The polynomial coefficient family $p_\alpha$ indexed by multi-indices $\alpha$. -/
  coeffs : (Fin n →₀ ℕ) → MvPolynomial (Fin n) 𝕜
  /-- Degree bound $\deg(p_\alpha) \le |\alpha|$ for every multi-index $\alpha$. -/
  totalDegree_le : ∀ α : Fin n →₀ ℕ, (coeffs α).totalDegree ≤ multiDeg α

attribute [nolint defsWithUnderscore] DegPreservingDiffSeries.coeffs

section DegPreservingAlgebra

variable {n : ℕ} {𝕜 : Type*}

@[nolint defsWithUnderscore]
instance instZeroDegPreservingDiffSeries [CommSemiring 𝕜] :
    Zero (DegPreservingDiffSeries n 𝕜) := ⟨⟨0, fun _ ↦ by simp⟩⟩

@[nolint defsWithUnderscore]
instance instAddDegPreservingDiffSeries [CommSemiring 𝕜] :
    Add (DegPreservingDiffSeries n 𝕜) :=
  ⟨fun p q ↦ ⟨p.coeffs + q.coeffs, fun α ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le (p.totalDegree_le α) (q.totalDegree_le α))⟩⟩

@[nolint defsWithUnderscore]
instance instNegDegPreservingDiffSeries [CommRing 𝕜] :
    Neg (DegPreservingDiffSeries n 𝕜) :=
  ⟨fun p ↦ ⟨-p.coeffs, fun α ↦ by
    have h : (-p.coeffs α).totalDegree ≤ (p.coeffs α).totalDegree := by
      rw [show -p.coeffs α = (-1 : 𝕜) • p.coeffs α by simp]
      exact MvPolynomial.totalDegree_smul_le (-1 : 𝕜) (p.coeffs α)
    exact h.trans (p.totalDegree_le α)⟩⟩

@[nolint defsWithUnderscore]
instance instSubDegPreservingDiffSeries [CommRing 𝕜] :
    Sub (DegPreservingDiffSeries n 𝕜) :=
  ⟨fun p q ↦ ⟨p.coeffs - q.coeffs, fun α ↦ by
    rw [Pi.sub_apply, sub_eq_add_neg]
    have hneg : (-q.coeffs α).totalDegree ≤ (q.coeffs α).totalDegree := by
      rw [show -q.coeffs α = (-1 : 𝕜) • q.coeffs α by simp]
      exact MvPolynomial.totalDegree_smul_le (-1 : 𝕜) (q.coeffs α)
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (p.totalDegree_le α) (hneg.trans (q.totalDegree_le α)))⟩⟩

@[nolint defsWithUnderscore]
instance instSMulDegPreservingDiffSeries [CommSemiring 𝕜] :
    SMul 𝕜 (DegPreservingDiffSeries n 𝕜) :=
  ⟨fun c p ↦ ⟨c • p.coeffs, fun α ↦
    (MvPolynomial.totalDegree_smul_le c (p.coeffs α)).trans (p.totalDegree_le α)⟩⟩

@[nolint defsWithUnderscore]
instance instAddCommGroupDegPreservingDiffSeries [CommRing 𝕜] :
    AddCommGroup (DegPreservingDiffSeries n 𝕜) where
  add_assoc _ _ _ := DegPreservingDiffSeries.ext (add_assoc _ _ _)
  zero_add _ := DegPreservingDiffSeries.ext (zero_add _)
  add_zero _ := DegPreservingDiffSeries.ext (add_zero _)
  add_comm _ _ := DegPreservingDiffSeries.ext (add_comm _ _)
  neg_add_cancel _ := DegPreservingDiffSeries.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := DegPreservingDiffSeries.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[nolint defsWithUnderscore]
instance instModuleDegPreservingDiffSeries [CommRing 𝕜] :
    Module 𝕜 (DegPreservingDiffSeries n 𝕜) where
  one_smul _ := DegPreservingDiffSeries.ext (one_smul _ _)
  mul_smul _ _ _ := DegPreservingDiffSeries.ext (mul_smul _ _ _)
  smul_zero _ := DegPreservingDiffSeries.ext (smul_zero _)
  smul_add _ _ _ := DegPreservingDiffSeries.ext (smul_add _ _ _)
  add_smul _ _ _ := DegPreservingDiffSeries.ext (add_smul _ _ _)
  zero_smul _ := DegPreservingDiffSeries.ext (zero_smul _ _)

@[simp]
theorem DegPreservingDiffSeries.coeffs_zero [CommSemiring 𝕜] :
    (0 : DegPreservingDiffSeries n 𝕜).coeffs = 0 := by rfl

@[simp]
theorem DegPreservingDiffSeries.coeffs_add [CommSemiring 𝕜]
    (p q : DegPreservingDiffSeries n 𝕜) : (p + q).coeffs = p.coeffs + q.coeffs := by rfl

@[simp]
theorem DegPreservingDiffSeries.coeffs_smul [CommSemiring 𝕜] (c : 𝕜)
    (p : DegPreservingDiffSeries n 𝕜) : (c • p).coeffs = c • p.coeffs := by rfl

/-- Coordinate projection sending a degree-preserving differential series $p$ to its scalar
coefficient family $(c_{\alpha,\beta})_{|\beta| \le |\alpha|}$. -/
@[nolint defsWithUnderscore]
def degPreservingCoord {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (p : DegPreservingDiffSeries n 𝕜) (idx : DegPreservingIndex n) : 𝕜 :=
  (p.coeffs idx.1.1).coeff idx.1.2

/-- Reconstruction of a degree-preserving differential series from its scalar coordinate family
$(c_{\alpha,\beta})_{|\beta| \le |\alpha|}$. -/
@[nolint defsWithUnderscore]
def degPreservingOfCoord {n : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (c : DegPreservingIndex n → 𝕜) : DegPreservingDiffSeries n 𝕜 where
  coeffs α := ∑ β ∈ (multiIndexLe n (multiDeg α)).attach,
    MvPolynomial.monomial β.1 (c ⟨(α, β.1), mem_multiIndexLe.mp β.2⟩)
  totalDegree_le α := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ ↦ ?_)
    exact (MvPolynomial.totalDegree_monomial_le β.1 _).trans (mem_multiIndexLe.mp β.2)

/-- Extracting the `β`-th coefficient of the `α`-th polynomial in `degPreservingOfCoord c`. -/
theorem coeff_degPreservingOfCoord [CommSemiring 𝕜]
    (c : DegPreservingIndex n → 𝕜) (α β : Fin n →₀ ℕ) :
    ((degPreservingOfCoord c).coeffs α).coeff β =
      if h : multiDeg β ≤ multiDeg α then c ⟨(α, β), h⟩ else 0 := by
  classical
  dsimp only [degPreservingOfCoord]
  rw [MvPolynomial.coeff_sum]
  split_ifs with h
  · have hmem : (⟨β, mem_multiIndexLe.mpr h⟩ : {x // x ∈ multiIndexLe n (multiDeg α)}) ∈
        (multiIndexLe n (multiDeg α)).attach := Finset.mem_attach _ _
    rw [Finset.sum_eq_single ⟨β, mem_multiIndexLe.mpr h⟩]
    · simp
    · intro γ _ hγ
      have hne : γ.1 ≠ β := fun heq ↦ hγ (Subtype.ext heq)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
    · intro habs; exact absurd hmem habs
  · refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hne : γ.1 ≠ β := fun heq ↦ h (heq ▸ mem_multiIndexLe.mp γ.2)
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne]

/-- Left inverse identity between `degPreservingOfCoord` and `degPreservingCoord`. -/
theorem degPreservingOfCoord_coord [CommSemiring 𝕜] (p : DegPreservingDiffSeries n 𝕜) :
    degPreservingOfCoord (degPreservingCoord p) = p := by
  ext α β
  rw [coeff_degPreservingOfCoord]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    have hle : multiDeg β ≤ (p.coeffs α).totalDegree := by
      rw [MvPolynomial.totalDegree, multiDeg_def]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e)
        (MvPolynomial.mem_support_iff.mpr hne)
    exact h (hle.trans (p.totalDegree_le α))

/-- Right inverse identity between `degPreservingCoord` and `degPreservingOfCoord`. -/
theorem degPreservingCoord_ofCoord [CommSemiring 𝕜] (c : DegPreservingIndex n → 𝕜) :
    degPreservingCoord (degPreservingOfCoord c) = c := by
  funext ⟨⟨α, β⟩, h⟩
  simp [degPreservingCoord, coeff_degPreservingOfCoord, h]

/-- Uniform structure on `DegPreservingDiffSeries n 𝕜` induced by coordinate-wise convergence of
the polynomial coefficients $(c_{\alpha,\beta})_{|\beta| \le |\alpha|}$. -/
@[nolint defsWithUnderscore]
instance instUniformSpaceDegPreservingDiffSeries [CommSemiring 𝕜] [UniformSpace 𝕜] :
    UniformSpace (DegPreservingDiffSeries n 𝕜) :=
  UniformSpace.comap degPreservingCoord inferInstance

/-- Topological $\mathbb{K}$-linear equivalence identifying
$\mathbb{K}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$ with the coordinate sequence
space $\mathbb{K}^{\{(\alpha,\beta) : |\beta| \le |\alpha|\}}$. -/
@[nolint defsWithUnderscore]
def degPreservingDiffSeriesEquiv (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] [UniformSpace 𝕜] :
    DegPreservingDiffSeries n 𝕜 ≃L[𝕜] (DegPreservingIndex n → 𝕜) where
  toFun := degPreservingCoord
  invFun := degPreservingOfCoord
  left_inv := degPreservingOfCoord_coord
  right_inv := degPreservingCoord_ofCoord
  map_add' p q := funext fun idx ↦ by simp [degPreservingCoord]
  map_smul' c p := funext fun idx ↦ by simp [degPreservingCoord]
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    have hcomp : degPreservingCoord (n := n) (𝕜 := 𝕜) ∘ degPreservingOfCoord = id :=
      funext degPreservingCoord_ofCoord
    rw [hcomp]
    exact continuous_id

@[simp, grind =]
theorem degPreservingDiffSeriesEquiv_apply [CommRing 𝕜] [UniformSpace 𝕜]
    (p : DegPreservingDiffSeries n 𝕜) (idx : DegPreservingIndex n) :
    degPreservingDiffSeriesEquiv n 𝕜 p idx = (p.coeffs idx.1.1).coeff idx.1.2 := by rfl

@[simp, grind =]
theorem degPreservingDiffSeriesEquiv_symm_apply [CommRing 𝕜] [UniformSpace 𝕜]
    (c : DegPreservingIndex n → 𝕜) (α β : Fin n →₀ ℕ) :
    (((degPreservingDiffSeriesEquiv n 𝕜).symm c).coeffs α).coeff β =
      if h : multiDeg β ≤ multiDeg α then c ⟨(α, β), h⟩ else 0 :=
  coeff_degPreservingOfCoord c α β

/-- For any complete nontrivially normed field $\mathbb{K}$, the space
$\mathbb{K}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$ with coordinate-wise
convergence is a Fréchet space. -/
theorem isFrechetSpace_degPreservingDiffSeries (n : ℕ) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] : IsFrechetSpace 𝕜 (DegPreservingDiffSeries n 𝕜) := by
  let e := degPreservingDiffSeriesEquiv n 𝕜
  have hpi : IsFrechetSpace 𝕜 (DegPreservingIndex n → 𝕜) :=
    @IsFrechetSpace.pi 𝕜 (DegPreservingIndex n) _ _ (fun _ ↦ 𝕜) _ _ _
      (fun _ ↦ IsFrechetSpace.of_normed)
  have _ := hpi.polynormableSpace; have _ := hpi.firstCountableTopology
  have _ := hpi.t2Space; have _ := hpi.completeSpace
  have he_uind : IsUniformInducing e := ⟨rfl⟩
  have he_ind : Topology.IsInducing e := he_uind.isInducing
  have he_emb : Topology.IsEmbedding e := ⟨he_ind, e.injective⟩
  have e_unif : DegPreservingDiffSeries n 𝕜 ≃ᵤ (DegPreservingIndex n → 𝕜) :=
    { toEquiv := e.toLinearEquiv.toEquiv
      uniformContinuous_toFun := uniformContinuous_comap
      uniformContinuous_invFun := he_uind.uniformContinuous_iff.mpr <| by
        have hcomp : degPreservingCoord (n := n) (𝕜 := 𝕜) ∘ degPreservingOfCoord = id :=
          funext degPreservingCoord_ofCoord
        simpa [e, degPreservingDiffSeriesEquiv, hcomp] using uniformContinuous_id }
  exact
    { polynormableSpace := he_ind.polynormableSpace (f := e.toLinearMap)
      isUniformAddGroup := IsUniformAddGroup.comap e.toLinearMap.toAddMonoidHom
      firstCountableTopology := he_ind.firstCountableTopology
      t2Space := he_emb.t2Space
      completeSpace := e_unif.completeSpace_iff.mpr inferInstance }

/-- $\mathbb{C}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$ is a complex Fréchet
space. -/
theorem isFrechetSpace_degPreservingDiffSeries_complex (n : ℕ) :
    IsFrechetSpace ℂ (DegPreservingDiffSeries n ℂ) :=
  isFrechetSpace_degPreservingDiffSeries n ℂ

/-- $\mathbb{R}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$ is a real Fréchet
space. -/
theorem isFrechetSpace_degPreservingDiffSeries_real (n : ℕ) :
    IsFrechetSpace ℝ (DegPreservingDiffSeries n ℝ) :=
  isFrechetSpace_degPreservingDiffSeries n ℝ

section FormalSeriesFrechet

open scoped MvPowerSeries.WithPiTopology

/-- The space $\mathbb{K}[[x_1,\dots,x_n]][[\partial_1,\dots,\partial_n]]$ of formal differential
series with formal power series coefficients is a Fréchet space under coordinate-wise
convergence. -/
theorem isFrechetSpace_formalDiffSeries (n : ℕ) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] :
    IsFrechetSpace 𝕜 ((Fin n →₀ ℕ) → MvPowerSeries (Fin n) 𝕜) :=
  @IsFrechetSpace.pi 𝕜 (Fin n →₀ ℕ) _ _ (fun _ ↦ MvPowerSeries (Fin n) 𝕜) _ _ _
    (fun _ ↦ isFrechetSpace_mvPowerSeries n 𝕜)

end FormalSeriesFrechet

/-- A linear operator $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ preserves
every bounded-degree subspace if and only if $T = \mathrm{diffOpOfCoeffs}\,p.\mathrm{coeffs}$ for
some $p \in \mathrm{DegPreservingDiffSeries}\,n\,\mathbb{R}$. -/
theorem preserves_totalDegree_iff_exists_degPreservingDiffSeries
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    (∀ (d : ℕ) (p : MvPolynomial (Fin n) ℝ), p.totalDegree ≤ d → (T p).totalDegree ≤ d) ↔
      ∃ p : DegPreservingDiffSeries n ℝ, T = diffOpOfCoeffs p.coeffs := by
  rw [preserves_totalDegree_iff]
  refine ⟨fun h ↦ ⟨⟨canonicalCoeffs T, h⟩, (diffOpOfCoeffs_canonicalCoeffs T).symm⟩, ?_⟩
  rintro ⟨p, rfl⟩ α
  rw [canonicalCoeffs_diffOpOfCoeffs]
  exact p.totalDegree_le α

private lemma continuous_eval_degPreserving_coeff (α : Fin n →₀ ℕ) (y : Fin n → ℝ) :
    Continuous (fun p : DegPreservingDiffSeries n ℝ ↦ MvPolynomial.eval y (p.coeffs α)) := by
  have heq : (fun p : DegPreservingDiffSeries n ℝ ↦ MvPolynomial.eval y (p.coeffs α)) =
      fun p ↦ ∑ β ∈ (multiIndexLe n (multiDeg α)).attach,
        degPreservingDiffSeriesEquiv n ℝ p ⟨(α, β.1), mem_multiIndexLe.mp β.2⟩ *
          (∏ i : Fin n, y i ^ β.1 i) := by
    funext p
    simp only [degPreservingDiffSeriesEquiv_apply]
    rw [MvPolynomial.eval_eq', Finset.sum_attach (multiIndexLe n (multiDeg α))
      (fun β ↦ (p.coeffs α).coeff β * ∏ i : Fin n, y i ^ β i)]
    refine Finset.sum_subset (fun β hβ ↦ ?_) (fun β _ hβ ↦ ?_)
    · rw [mem_multiIndexLe]
      have hle : multiDeg β ≤ (p.coeffs α).totalDegree := by
        rw [MvPolynomial.totalDegree, multiDeg_def]
        exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hβ
      exact hle.trans (p.totalDegree_le α)
    · rw [MvPolynomial.notMem_support_iff.mp hβ, zero_mul]
  rw [heq]
  exact continuous_finsetSum _ fun β _ ↦
    ((continuous_apply _).comp (degPreservingDiffSeriesEquiv n ℝ).continuous).mul continuous_const

/-- For any closed subset $K \subseteq \mathbb{R}^n$, the set of degree-preserving $K$-positivity
preservers is closed in the real Fréchet space
$\mathbb{R}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$. -/
theorem isClosed_kPositivityPreserver_degPreserving {K : Set (Fin n → ℝ)} (hK : IsClosed K) :
    IsClosed {p : DegPreservingDiffSeries n ℝ |
      IsKPositivityPreserver K (diffOpOfCoeffs p.coeffs)} := by
  have heq : {p : DegPreservingDiffSeries n ℝ |
        IsKPositivityPreserver K (diffOpOfCoeffs p.coeffs)} =
      ⋂ y ∈ K, (fun p : DegPreservingDiffSeries n ℝ ↦ fun α : Fin n →₀ ℕ ↦
        (multiFactorial α : ℝ) * MvPolynomial.eval y (p.coeffs α)) ⁻¹'
          mvMomentSeqCone ((fun x : Fin n → ℝ ↦ x - y) '' K) := by
    ext p
    simp only [Set.mem_ofPred_eq, isKPositivityPreserver_diffOpOfCoeffs_iff hK,
      Set.mem_iInter, Set.mem_preimage, mem_mvMomentSeqCone_iff]
  rw [heq]
  refine isClosed_biInter fun y _ ↦ ?_
  have hKy : IsClosed ((fun x : Fin n → ℝ ↦ x - y) '' K) :=
    (Homeomorph.subRight y).isClosed_image.mpr hK
  exact (isClosed_mvMomentSeqCone hKy).preimage
    (continuous_pi fun α ↦ continuous_const.mul (continuous_eval_degPreserving_coeff α y))

/-- Continuous $\mathbb{R}$-linear embedding of real degree-preserving differential series into
complex degree-preserving differential series. -/
@[nolint defsWithUnderscore]
def degPreservingRealToComplex (n : ℕ) :
    DegPreservingDiffSeries n ℝ →L[ℝ] DegPreservingDiffSeries n ℂ :=
  (degPreservingDiffSeriesEquiv n ℂ).symm.toContinuousLinearMap.restrictScalars ℝ |>.comp <|
    (ContinuousLinearMap.pi fun idx : DegPreservingIndex n ↦
      Complex.ofRealCLM.comp
        ((ContinuousLinearMap.proj (R := ℝ) idx).comp
          (degPreservingDiffSeriesEquiv n ℝ).toContinuousLinearMap))

/-- Coordinate action of `degPreservingRealToComplex`. -/
theorem degPreservingRealToComplex_coeff (p : DegPreservingDiffSeries n ℝ)
    (idx : DegPreservingIndex n) :
    degPreservingDiffSeriesEquiv n ℂ (degPreservingRealToComplex n p) idx =
      (degPreservingDiffSeriesEquiv n ℝ p idx : ℂ) := by
  change (degPreservingDiffSeriesEquiv n ℂ
    ((degPreservingDiffSeriesEquiv n ℂ).symm
      (fun j ↦ (degPreservingDiffSeriesEquiv n ℝ p j : ℂ)))) idx = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- For any closed subset $K \subseteq \mathbb{R}^n$, the embedded set of real degree-preserving
$K$-positivity preservers is closed in the complex Fréchet space
$\mathbb{C}[x_1,\dots,x_n]^\sharp[[\partial_1,\dots,\partial_n]]$. -/
theorem isClosed_kPositivityPreserver_degPreserving_complex {K : Set (Fin n → ℝ)}
    (hK : IsClosed K) :
    IsClosed (degPreservingRealToComplex n ''
      {p : DegPreservingDiffSeries n ℝ |
        IsKPositivityPreserver K (diffOpOfCoeffs p.coeffs)}) := by
  let reMap : DegPreservingDiffSeries n ℂ → DegPreservingDiffSeries n ℝ :=
    fun q ↦ (degPreservingDiffSeriesEquiv n ℝ).symm
      (fun idx ↦ (degPreservingDiffSeriesEquiv n ℂ q idx).re)
  have hre_cont : Continuous reMap :=
    (degPreservingDiffSeriesEquiv n ℝ).symm.continuous.comp
      (continuous_pi fun idx ↦
        Complex.continuous_re.comp
          ((continuous_apply idx).comp (degPreservingDiffSeriesEquiv n ℂ).continuous))
  have heq : degPreservingRealToComplex n ''
        {p : DegPreservingDiffSeries n ℝ |
          IsKPositivityPreserver K (diffOpOfCoeffs p.coeffs)} =
      (⋂ idx : DegPreservingIndex n,
        {q : DegPreservingDiffSeries n ℂ | (degPreservingDiffSeriesEquiv n ℂ q idx).im = 0}) ∩
        reMap ⁻¹' {p : DegPreservingDiffSeries n ℝ |
          IsKPositivityPreserver K (diffOpOfCoeffs p.coeffs)} := by
    ext q
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun idx ↦ by rw [degPreservingRealToComplex_coeff, Complex.ofReal_im], ?_⟩
      have hre_eq : reMap (degPreservingRealToComplex n p) = p := by
        apply (degPreservingDiffSeriesEquiv n ℝ).injective
        funext idx
        change (degPreservingDiffSeriesEquiv n ℝ
          ((degPreservingDiffSeriesEquiv n ℝ).symm
            (fun j ↦ (degPreservingDiffSeriesEquiv n ℂ
              (degPreservingRealToComplex n p) j).re))) idx = _
        rw [ContinuousLinearEquiv.apply_symm_apply, degPreservingRealToComplex_coeff,
          Complex.ofReal_re]
      rwa [hre_eq]
    · rintro ⟨him, hre⟩
      refine ⟨reMap q, hre, ?_⟩
      apply (degPreservingDiffSeriesEquiv n ℂ).injective
      funext idx
      rw [degPreservingRealToComplex_coeff]
      have hidx : degPreservingDiffSeriesEquiv n ℝ (reMap q) idx =
          (degPreservingDiffSeriesEquiv n ℂ q idx).re := by
        change (degPreservingDiffSeriesEquiv n ℝ
          ((degPreservingDiffSeriesEquiv n ℝ).symm
            (fun j ↦ (degPreservingDiffSeriesEquiv n ℂ q j).re))) idx = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [hidx]
      exact Complex.ext rfl (by rw [Complex.ofReal_im, him idx])
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun idx ↦ isClosed_eq
      (Complex.continuous_im.comp
        ((continuous_apply idx).comp (degPreservingDiffSeriesEquiv n ℂ).continuous))
      continuous_const)
    ((isClosed_kPositivityPreserver_degPreserving hK).preimage hre_cont)

end DegPreservingAlgebra

end DegreePreservingFrechet

/-! ### 3. Constant-Coefficient Operators, Examples, and Convolutions -/

section ConstantCoeffsAndConvolutions

variable {n : ℕ}

/-- Constant-coefficient differential operator
$D(s) := \sum_{\alpha \in \mathbb{N}_0^n} \frac{s_\alpha}{\alpha!} \partial^\alpha$
associated to a real sequence $s : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def constDiffOp (s : (Fin n →₀ ℕ) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  diffOpOfCoeffs (fun α ↦ MvPolynomial.C (s α / (multiFactorial α : ℝ)))

/-- Definitional formula for `constDiffOp`. -/
theorem constDiffOp_def (s : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp s = diffOpOfCoeffs (fun α ↦ MvPolynomial.C (s α / (multiFactorial α : ℝ))) :=
  by rfl

/-- Application formula for `constDiffOp`. -/
theorem constDiffOp_apply (s : (Fin n →₀ ℕ) → ℝ) (f : MvPolynomial (Fin n) ℝ) :
    constDiffOp s f =
      ∑ α ∈ multiIndexLe n f.totalDegree,
        MvPolynomial.C (s α / (multiFactorial α : ℝ)) * iterPDeriv α f := by rfl

/-- The constant-coefficient differential operator $D(s)$ is a positivity preserver if and only if
$s$ is an $\mathbb{R}^n$-moment sequence. -/
theorem isPositivityPreserver_constDiffOp_iff (s : (Fin n →₀ ℕ) → ℝ) :
    IsPositivityPreserver (constDiffOp s) ↔ IsMvMomentSeq Set.univ s := by
  rw [constDiffOp_def, isPositivityPreserver_diffOpOfCoeffs_iff]
  have hseq : ∀ y : Fin n → ℝ,
      (fun α : Fin n →₀ ℕ ↦
          (multiFactorial α : ℝ) * MvPolynomial.eval y
            (MvPolynomial.C (s α / (multiFactorial α : ℝ)))) = s := fun y ↦ by
    funext α
    rw [MvPolynomial.eval_C,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α))]
  simp_rw [hseq]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- The binomial convolution $(s * t)_\alpha := \sum_{\beta \le \alpha} \binom{\alpha}{\beta}
s_\beta t_{\alpha - \beta}$ of two multi-indexed real sequences. -/
@[nolint defsWithUnderscore]
def seqBinomialConv (s t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * s β * t (α - β)

/-- Definitional formula for `seqBinomialConv`. -/
theorem seqBinomialConv_def (s t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    seqBinomialConv s t α = ∑ β ∈ Finset.Iic α, (multiChoose α β : ℝ) * s β * t (α - β) := by rfl

/-- Commutativity of binomial sequence convolution: $s * t = t * s$. -/
theorem seqBinomialConv_comm (s t : (Fin n →₀ ℕ) → ℝ) :
    seqBinomialConv s t = seqBinomialConv t s := by
  funext α
  rw [seqBinomialConv_def, seqBinomialConv_def]
  refine Finset.sum_bij (fun β _ ↦ α - β) (fun _ _ ↦ Finset.mem_Iic.mpr tsub_le_self) ?_ ?_ ?_
  · intro β₁ hβ₁ β₂ hβ₂ h
    ext i
    have h1 := Finset.mem_Iic.mp hβ₁ i; have h2 := Finset.mem_Iic.mp hβ₂ i
    have hi := DFunLike.congr_fun h i; simp only [Finsupp.tsub_apply] at hi; omega
  · intro γ hγ
    refine ⟨α - γ, Finset.mem_Iic.mpr tsub_le_self, ?_⟩
    ext i; have hi := Finset.mem_Iic.mp hγ i; simp only [Finsupp.tsub_apply]; omega
  · intro β hβ
    have hle := Finset.mem_Iic.mp hβ
    have hsub : α - (α - β) = β := by
      ext i; have hi := hle i; simp only [Finsupp.tsub_apply]; omega
    rw [multiChoose_sub_self hle, hsub]; ring

/-- Iterated binomial convolution power $s^{*k}$ of a multi-indexed real sequence, with
$s^{*0} = \delta_0$ and $s^{*(k+1)} = s^{*k} * s$. -/
@[nolint defsWithUnderscore]
def seqBinomialConvPow (s : (Fin n →₀ ℕ) → ℝ) : ℕ → (Fin n →₀ ℕ) → ℝ
  | 0 => fun α ↦ if α = 0 then 1 else 0
  | k + 1 => seqBinomialConv (seqBinomialConvPow s k) s

@[simp]
theorem seqBinomialConvPow_zero (s : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    seqBinomialConvPow s 0 α = if α = 0 then 1 else 0 := by rfl

@[simp]
theorem seqBinomialConvPow_succ (s : (Fin n →₀ ℕ) → ℝ) (k : ℕ) :
    seqBinomialConvPow s (k + 1) = seqBinomialConv (seqBinomialConvPow s k) s := by rfl

/-- Composition of constant-coefficient differential operators corresponds to binomial sequence
convolution: $D(s) \circ D(t) = D(s * t)$. -/
theorem constDiffOp_comp (s t : (Fin n →₀ ℕ) → ℝ) :
    (constDiffOp s).comp (constDiffOp t) = constDiffOp (seqBinomialConv s t) := by
  rw [constDiffOp_def, constDiffOp_def, constDiffOp_def, diffOpOfCoeffs_const_comp]
  congr 1; funext α; congr 1
  rw [seqBinomialConv_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hfac : (multiChoose α β : ℝ) * (multiFactorial β : ℝ) * (multiFactorial (α - β) : ℝ) =
      (multiFactorial α : ℝ) := by
    exact_mod_cast multiChoose_mul_multiFactorial (Finset.mem_Iic.mp hβ)
  have hneα : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  have hneβ : (multiFactorial β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β)
  have hneγ : (multiFactorial (α - β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero (α - β))
  field_simp [hneα, hneβ, hneγ]
  linear_combination s β * t (α - β) * hfac.symm

/-- Constant-coefficient differential operators commute: $D(s) \circ D(t) = D(t) \circ D(s)$. -/
theorem constDiffOp_comm (s t : (Fin n →₀ ℕ) → ℝ) :
    (constDiffOp s).comp (constDiffOp t) = (constDiffOp t).comp (constDiffOp s) := by
  rw [constDiffOp_comp, constDiffOp_comp, seqBinomialConv_comm]

/-- The multivariate translation operator $e^{t \cdot \nabla} = \sum_\alpha \frac{t^\alpha}{\alpha!}
\partial^\alpha$. -/
@[nolint defsWithUnderscore]
def translationOp (t : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  constDiffOp (fun α ↦ ∏ i : Fin n, t i ^ α i)

/-- Evaluating the translation operator at $x$ shifts the argument by $t$:
$(e^{t \cdot \nabla} p)(x) = p(x + t)$. -/
@[simp, grind =]
theorem eval_translationOp (t x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (translationOp t p) = MvPolynomial.eval (x + t) p := by
  rw [add_comm x t, eval_add_eq_sum_iterPDeriv p t x, translationOp, constDiffOp_apply, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, MvPolynomial.eval_C]; ring

/-- The translation operator $e^{t \cdot \nabla}$ is a positivity preserver for every
$t \in \mathbb{R}^n$. -/
theorem isPositivityPreserver_translationOp (t : Fin n → ℝ) :
    IsPositivityPreserver (translationOp t) :=
  (isPositivityPreserver_constDiffOp_iff _).mpr (isMvMomentSeq_dirac t)

/-- The univariate heat operator $\exp(t \partial_x^2) = \sum_{j \in \mathbb{N}_0}
\frac{t^j}{j!} \partial_x^{2j}$ acting on `MvPolynomial (Fin 1) ℝ`. -/
@[expose, nolint defsWithUnderscore]
def heatOp (t : ℝ) : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ :=
  diffOpOfCoeffs fun α ↦
    if Even (α 0) then MvPolynomial.C (t ^ (α 0 / 2) / ((α 0 / 2).factorial : ℝ)) else 0

/-- The moment sequence associated to the heat operator $\exp(t \partial_x^2)$, with even terms
$\frac{(2j)!}{j!} t^j$ and vanishing odd terms. -/
@[nolint defsWithUnderscore]
def heatMomentSeq (t : ℝ) (α : Fin 1 →₀ ℕ) : ℝ :=
  if Even (α 0) then ((α 0).factorial : ℝ) * (t ^ (α 0 / 2) / ((α 0 / 2).factorial : ℝ)) else 0

/-- Representation of `heatOp t` as `constDiffOp (heatMomentSeq t)`. -/
theorem heatOp_eq_constDiffOp (t : ℝ) : heatOp t = constDiffOp (heatMomentSeq t) := by
  rw [heatOp, constDiffOp_def]; congr 1; funext α
  rw [show multiFactorial α = (α 0).factorial from by rw [multiFactorial_def, Fin.prod_univ_one]]
  dsimp only [heatMomentSeq]
  split_ifs with hev
  · rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · simp

private lemma two_mul_factorial_eq (j : ℕ) :
    (2 * j).factorial = j.factorial * 2 ^ j * (2 * j - 1)‼ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hdf : (2 * (j + 1) - 1)‼ = (2 * j + 1) * (2 * j - 1)‼ := by
      cases j with
      | zero => simp
      | succ m =>
        rw [show 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two, show 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 by omega]
    rw [hstep, ih, hdf, Nat.factorial_succ, pow_succ]; ring

/-- For $t \ge 0$, the pushforward of the centered Gaussian distribution $\mathcal{N}(0, 2t)$ to
$\mathbb{R}^1$ represents `heatMomentSeq t`. -/
theorem isMvMomentMeasure_heatMomentSeq_gaussianReal {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (heatMomentSeq t)) Set.univ
      ((ProbabilityTheory.gaussianReal 0 ⟨2 * t, by linarith⟩).map
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) := by
  let v : ℝ≥0 := ⟨2 * t, by linarith⟩
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have : IsFiniteMeasure (γ.map e.symm) := Measure.isFiniteMeasure_map γ e.symm
  refine isMvMomentMeasure_of_monomials fun α ↦ ?_
  have hcomp : (fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ α i) ∘ e.symm =
      fun u : ℝ ↦ u ^ α 0 := by ext u; simp [e]
  refine ⟨e.symm.measurableEmbedding.integrable_map_iff.mpr
    (hcomp ▸ TauCeti.integrable_pow_gaussianReal 0 v (α 0)), ?_⟩
  rw [integral_map e.symm.measurable.aemeasurable
    (by fun_prop : Continuous fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, x i ^ α i).aestronglyMeasurable]
  rw [show ∫ u : ℝ, (∏ i : Fin 1, (e.symm u) i ^ α i) ∂γ = ∫ u : ℝ, u ^ α 0 ∂γ by simp [e]]
  dsimp only [heatMomentSeq]
  split_ifs with hev
  · obtain ⟨j, hj⟩ := hev
    rw [show α 0 = 2 * j by omega, Nat.mul_div_right j two_pos]
    have hgauss := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v j
    simp only [sub_zero] at hgauss
    rw [hgauss]
    have hfac_cast : ((2 * j).factorial : ℝ) =
        (j.factorial : ℝ) * (2 : ℝ) ^ j * ((2 * j - 1)‼ : ℝ) := by
      exact_mod_cast two_mul_factorial_eq j
    have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hfac_cast]
    change (2 * t : ℝ) ^ j * ((2 * j - 1)‼ : ℝ) = _
    rw [mul_pow]; field_simp [hne]
  · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hev
    rw [hj]
    simpa [ProbabilityTheory.centralMoment, ProbabilityTheory.integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v j

/-- The heat operator $\exp(t \partial_x^2)$ is a positivity preserver for every $t \ge 0$. -/
theorem isPositivityPreserver_heatOp {t : ℝ} (ht : 0 ≤ t) :
    IsPositivityPreserver (heatOp t) := by
  rw [heatOp_eq_constDiffOp, isPositivityPreserver_constDiffOp_iff]
  exact ⟨_, isMvMomentMeasure_heatMomentSeq_gaussianReal ht⟩

/-- For every $t < 0$, the backward heat operator $\exp(t \partial_x^2)$ is not a positivity
preserver. -/
theorem not_isPositivityPreserver_heatOp_of_neg {t : ℝ} (ht : t < 0) :
    ¬ IsPositivityPreserver (heatOp t) := by
  intro hpos
  rw [heatOp_eq_constDiffOp, isPositivityPreserver_constDiffOp_iff] at hpos
  obtain ⟨μ, hμ⟩ := hpos
  have h0 : 0 ≤ mvRieszFunctional (heatMomentSeq t) ((MvPolynomial.X (0 : Fin 1)) ^ 2) :=
    hμ.nonneg_of_mem_posCone fun x _ ↦ by simp [sq_nonneg]
  have hval : mvRieszFunctional (heatMomentSeq t) ((MvPolynomial.X (0 : Fin 1)) ^ 2) = 2 * t := by
    have hp : ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2) =
        ∏ i : Fin 1, (MvPolynomial.X i) ^ (Finsupp.single (0 : Fin 1) 2) i := by simp
    rw [hp, mvRieszFunctional_X_pow_prod]
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [heatMomentSeq, hev]
  linarith

/-- Higher-order constant-coefficient exponential differential operator
$\exp(a \partial_x^k) := \sum_{j \in \mathbb{N}_0} \frac{a^j}{j!} \partial_x^{j k}$
on `MvPolynomial (Fin 1) ℝ`. -/
@[expose, nolint defsWithUnderscore] def expPowDerivOp (k : ℕ) (a : ℝ) :
    MvPolynomial (Fin 1) ℝ →ₗ[ℝ] MvPolynomial (Fin 1) ℝ :=
  diffOpOfCoeffs fun α ↦
    if k ∣ α 0 then MvPolynomial.C (a ^ (α 0 / k) / ((α 0 / k).factorial : ℝ)) else 0

/-- For every integer $k \ge 3$ and nonzero $a \in \mathbb{R}$, the operator $\exp(a \partial_x^k)$
is not a positivity preserver. -/
theorem not_isPositivityPreserver_expPowDerivOp {k : ℕ} (hk : 3 ≤ k) {a : ℝ} (ha : a ≠ 0) :
    ¬ IsPositivityPreserver (expPowDerivOp k a) := by
  intro hpos
  rw [expPowDerivOp, isPositivityPreserver_diffOpOfCoeffs_iff] at hpos
  obtain ⟨μ, hμ⟩ := hpos (0 : Fin 1 → ℝ)
  let α₁ : Fin 1 →₀ ℕ := Finsupp.single (0 : Fin 1) (2 * k)
  let α₂ : Fin 1 →₀ ℕ := Finsupp.single (0 : Fin 1) (2 * k + 2)
  have hndiv : ¬ k ∣ (2 * k + 2) := by
    rintro ⟨m, hm⟩
    have hm1 : 2 < m := by nlinarith
    have hm2 : m < 3 := by nlinarith
    omega
  obtain ⟨h2_int, h2_eq⟩ := monomial_moment_of_isMvMomentMeasure hμ α₂
  obtain ⟨_, h1_eq⟩ := monomial_moment_of_isMvMomentMeasure hμ α₁
  simp only [Fin.prod_univ_one, α₂, Finsupp.single_eq_same, hndiv, ↓reduceIte, map_zero,
    mul_zero] at h2_int h2_eq
  have hae_pow : (fun x : Fin 1 → ℝ ↦ (x 0) ^ (2 * k + 2)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x : Fin 1 → ℝ ↦ by
      change (0 : ℝ) ≤ (x 0) ^ (2 * k + 2)
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]
      exact pow_nonneg (sq_nonneg _) _) h2_int).mp h2_eq
  have hae_p₁ : (fun x : Fin 1 → ℝ ↦ (x 0) ^ (2 * k)) =ᵐ[μ] 0 := by
    filter_upwards [hae_pow] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [eq_zero_of_pow_eq_zero hx, zero_pow (by omega)]
  have hp₁_zero : ∫ x : Fin 1 → ℝ, (x 0) ^ (2 * k) ∂μ = 0 := by
    rw [integral_congr_ae hae_p₁]; simp
  have hdiv : k ∣ 2 * k := ⟨2, by ring⟩
  have hq : 2 * k / k = 2 := by rw [mul_comm]; exact Nat.mul_div_right 2 (by omega)
  simp only [Fin.prod_univ_one, α₁, Finsupp.single_eq_same, hdiv, ↓reduceIte, hq,
    MvPolynomial.eval_C, multiFactorial_single] at h1_eq
  have hne : ((2 * k).factorial : ℝ) * (a ^ 2 / ((2 : ℕ).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (div_ne_zero (pow_ne_zero 2 ha) (by norm_num [Nat.factorial]))
  exact hne (h1_eq.symm.trans hp₁_zero)

/-- Additive convolution of two Dirac measures on $\mathbb{R}^n$ is the Dirac measure at their
sum: $\delta_a * \delta_b = \delta_{a + b}$. -/
theorem conv_dirac_dirac (a b : Fin n → ℝ) :
    Measure.dirac a ∗ Measure.dirac b = Measure.dirac (a + b) :=
  Measure.dirac_conv_dirac a b

private lemma prod_add_pow_eq_sum_multiChoose (x y : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, (x i + y i) ^ α i) =
      ∑ β ∈ Finset.Iic α,
        (multiChoose α β : ℝ) * (∏ i : Fin n, x i ^ β i) * (∏ i : Fin n, y i ^ (α - β) i) := by
  have h1d : ∀ i : Fin n, (x i + y i) ^ α i =
      ∑ k ∈ Finset.Iic (α i), ((α i).choose k : ℝ) * x i ^ k * y i ^ (α i - k) := fun i ↦ by
    rw [show Finset.Iic (α i) = Finset.range (α i + 1) by ext k; simp, add_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1d]
  rw [Finset.prod_sum]
  refine Finset.sum_bij
    (fun f _ ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ f i (Finset.mem_univ i))) ?_ ?_ ?_ ?_
  · intro f hf
    exact Finset.mem_Iic.mpr fun i ↦ by
      simpa using Finset.mem_Iic.mp (Finset.mem_pi.mp hf i (Finset.mem_univ i))
  · intro _ _ _ _ h; funext i hi; simpa using DFunLike.congr_fun h i
  · intro β hβ
    exact ⟨fun i _ ↦ β i,
      Finset.mem_pi.mpr fun i _ ↦ Finset.mem_Iic.mpr (Finset.mem_Iic.mp hβ i),
      by ext i; simp⟩
  · intro f _
    rw [multiChoose_def, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_attach (s := Finset.univ)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Finsupp.tsub_apply]

/-- **Convolution Theorem for Moment Sequences**: if $\mu$ represents $s$ and $\nu$ represents
$t$, then the additive convolution $\mu * \nu$ represents the binomial convolution $s * t$. -/
theorem isMvMomentMeasure_conv {s t : (Fin n →₀ ℕ) → ℝ} {μ ν : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) Set.univ μ)
    (hν : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional t) Set.univ ν) :
    ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (seqBinomialConv s t)) Set.univ (μ ∗ ν) := by
  have _ : IsFiniteMeasure μ := ((ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ μ).mp hμ).2.2.1
  have _ : IsFiniteMeasure ν := ((ProbabilityTheory.isMvMomentMeasure_iff _ Set.univ ν).mp hν).2.2.1
  let a : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun p ↦ p.1 + p.2
  have ha_cont : Continuous a := continuous_fst.add continuous_snd
  refine isMvMomentMeasure_of_monomials fun α ↦ ?_
  have hcomp : (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) ∘ a =
      fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ β ∈ Finset.Iic α,
          (multiChoose α β : ℝ) * ((∏ i : Fin n, p.1 i ^ β i) *
            (∏ i : Fin n, p.2 i ^ (α - β) i)) := by
    funext p
    dsimp only [Function.comp_def, a, Pi.add_apply]
    rw [prod_add_pow_eq_sum_multiChoose p.1 p.2 α]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_int : ∀ β ∈ Finset.Iic α,
      Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (multiChoose α β : ℝ) * ((∏ i : Fin n, p.1 i ^ β i) *
          (∏ i : Fin n, p.2 i ^ (α - β) i))) (μ.prod ν) := fun β _ ↦
    ((monomial_moment_of_isMvMomentMeasure hμ β).1.mul_prod
      (monomial_moment_of_isMvMomentMeasure hν (α - β)).1).const_mul _
  have hcont_mon : Continuous (fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) := by fun_prop
  refine ⟨(integrable_map_measure hcont_mon.aestronglyMeasurable
    ha_cont.measurable.aemeasurable).mpr
    (hcomp ▸ integrable_finsetSum (Finset.Iic α) hterm_int), ?_⟩
  change ∫ z : Fin n → ℝ, (∏ i : Fin n, z i ^ α i) ∂((μ.prod ν).map a) = seqBinomialConv s t α
  rw [integral_map ha_cont.measurable.aemeasurable hcont_mon.aestronglyMeasurable]
  change ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      ((fun z : Fin n → ℝ ↦ ∏ i : Fin n, z i ^ α i) ∘ a) p ∂(μ.prod ν) = seqBinomialConv s t α
  rw [hcomp]; dsimp only
  rw [integral_finsetSum (Finset.Iic α) hterm_int, seqBinomialConv_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul,
    integral_prod_mul (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ β i)
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, y i ^ (α - β) i),
    (monomial_moment_of_isMvMomentMeasure hμ β).2,
    (monomial_moment_of_isMvMomentMeasure hν (α - β)).2, mul_assoc]

/-- The binomial convolution $s * t$ of two $\mathbb{R}^n$-moment sequences is an
$\mathbb{R}^n$-moment sequence. -/
theorem isMvMomentSeq_seqBinomialConv {s t : (Fin n →₀ ℕ) → ℝ}
    (hs : IsMvMomentSeq Set.univ s) (ht : IsMvMomentSeq Set.univ t) :
    IsMvMomentSeq Set.univ (seqBinomialConv s t) := by
  obtain ⟨μ, hμ⟩ := hs; obtain ⟨ν, hν⟩ := ht
  exact ⟨μ ∗ ν, isMvMomentMeasure_conv hμ hν⟩

/-- If $\mu$ represents the moment sequence $s$, then the $k$-fold convolution power
$\mu^{*k}$ (`Measure.convolutionPower`) represents `seqBinomialConvPow s k`. -/
theorem isMvMomentMeasure_convolutionPower {s : (Fin n →₀ ℕ) → ℝ} {μ : Measure (Fin n → ℝ)}
    (hμ : ProbabilityTheory.IsMvMomentMeasure (mvRieszFunctional s) Set.univ μ) (k : ℕ) :
    ProbabilityTheory.IsMvMomentMeasure
      (mvRieszFunctional (seqBinomialConvPow s k)) Set.univ (μ.convolutionPower k) := by
  induction k with
  | zero =>
    rw [Measure.convolutionPower_zero]
    have hseq : seqBinomialConvPow s 0 = fun α : Fin n →₀ ℕ ↦ ∏ i : Fin n, (0 : ℝ) ^ α i := by
      funext α; rw [seqBinomialConvPow_zero]
      split_ifs with h0
      · subst h0; simp
      · have hex : ∃ i : Fin n, α i ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)).symm
    rw [hseq]
    exact isMvMomentMeasure_dirac (0 : Fin n → ℝ)
  | succ k ih =>
    rw [Measure.convolutionPower_succ, seqBinomialConvPow_succ]
    exact isMvMomentMeasure_conv ih hμ

end ConstantCoeffsAndConvolutions

end Papers.arxiv_2602_10926

end

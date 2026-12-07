module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, Mikhail S. Arbatskiy,
   Dmitriy E. Balandin, Alexey V. Churov, "Diagonal Multi-omics Integration of Heterogeneous
   Datasets", arXiv:2608.16968 (v2), https://arxiv.org/abs/2608.16968. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KNumericalRange.BergerConvexity
public import Papers.arxiv_2608_16968.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Intended-Domain Witnesses and Statement-Discrepancy Counterexamples

Concrete finite-dimensional coupled weight matrices satisfying every standing assumption of
`arXiv:2608.16968v2` (`IsCoupledWeight W`, `ζ j ∈ (0, π / 2)`, `(connectionMatrix W ζ).PosDef`,
and `1 ≤ m < n`), establishing both joint non-vacuity of the repaired main theorems and compiling
counterexamples to the unprojected stationarity, ordered-branch analyticity/uniqueness, and
unconditional uniqueness statements in `README.md#formalization-notes`, under standard Lean axioms.

## Main declarations

- `counterexample_theorem_one_unprojected`: `n = 2, m = 1` non-scalar `T_ζ` counterexample
  showing no solution of PI or PII satisfies unprojected `H X - T_ζ X Λ = 0`.
- `counterexample_ambient_eigenvector_notMem_range`: on the same `(W, ζ)`, no positive-eigenvalue
  ambient generalized eigenvector of `(Ψ(θ), T_ζ)` lies in `R(L)`, and the ambient maximum strictly
  exceeds the `R(L)`-constrained maximum of `‖coupledTrace W X‖`.
- `counterexample_theorem_one_nondiagonal_m_two`: `n = 3, m = 2` scalar-`T_ζ` counterexample
  exhibiting a solution `X ∈ problemPISet ∩ problemPIISet` for which `H X - T_ζ X Λ ≠ 0` for
  every diagonal `Λ` (showing right unitary diagonalization `Q ∈ U(m)` is needed for `m ≥ 2`).
- `witness_intended_domain_strict_gap`: `n = 3, m = 1` scalar-`T_ζ` witness jointly satisfying all
  hypotheses of `theorem_one_repaired`, `theorem_one_scalar_connection`,
  `lemma_two_subspace_local_analytic_eigenvector`, `theorem_two_repaired`,
  `theorem_two_pi_unique_of_gap`, `theorem_two_pii_unique_of_gap`, and
  `theorem_two_scalar_connection`, with strict spectral gaps and `0 < metricGap X₁ X₂`.
- `counterexample_theorem_two_pii_nonunique_with_gap`: `n = 3, m = 1` scalar-`T_ζ` counterexample
  exhibiting two orthogonal maximizers in `problemPIISet` at distinct optimal angles, each with a
  strict spectral gap, not related by any `Q ∈ U(1)`.
- `counterexample_theorem_two_pi_nonunique_without_gap`: on the same `(W, ζ)`, two orthogonal
  minimizers in `problemPISet` when the spectral gap vanishes at `θ₁ = π / 4`.
- `counterexample_lemma_two_ordered_discontinuous_and_two_fixed_points`: on the same `(W, ζ)`,
  every top-ordered generalized eigenvector branch `E₂` is discontinuous at `π / 4` (hence not
  analytic on `ℝ`) and admits two distinct fixed points of `arg ψ(E₂(θ)) = θ` in the argument
  interval.

## Source correspondence

`Kukushkin.tex` (`arXiv:2608.16968v2`) and
`README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Matrix Set Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Real

namespace Papers.arxiv_2608_16968

/-! ### 1. Non-Scalar Connection Counterexample (`n = 2, m = 1`) -/

section CounterexampleNonScalar

private def W₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 2 + Complex.I

private def ζ₁ : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]

private lemma isCoupledWeight_W₁ : IsCoupledWeight W₁ := by
  rw [isCoupledWeight_iff]
  refine ⟨?_, fun s j ↦ ?_⟩
  · ext s j; simp [W₁]
  · simp [W₁]

private lemma ζ₁_mem_Ioo (j : Fin 2) : ζ₁ j ∈ Ioo 0 (Real.pi / 2) := by
  fin_cases j <;> simp [ζ₁, mem_Ioo] <;> constructor <;> linarith [Real.pi_pos]

private lemma degreeDiag_W₁ (j : Fin 2) : degreeDiag W₁ j j = 4 + 2 * Complex.I := by
  simp only [degreeDiag_apply, ↓reduceIte, Fin.sum_univ_two, W₁, Matrix.of_apply]; ring

private lemma connectionMatrix_W₁_apply_zero :
    connectionMatrix W₁ ζ₁ 0 0 = ((2 * Real.sqrt 3 - 1 : ℝ) : ℂ) := by
  simp only [connectionMatrix_apply, ↓reduceIte, degreeDiag_W₁, ζ₁, Matrix.cons_val_zero]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
  congr 1; ring

private lemma connectionMatrix_W₁_apply_one :
    connectionMatrix W₁ ζ₁ 1 1 = ((2 - Real.sqrt 3 : ℝ) : ℂ) := by
  simp only [connectionMatrix_apply, ↓reduceIte, degreeDiag_W₁, ζ₁, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
  congr 1; ring

private lemma sqrt_three_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma posDef_connectionMatrix_W₁ : (connectionMatrix W₁ ζ₁).PosDef := by
  rw [posDef_connectionMatrix_iff]
  have ⟨h1, h2⟩ := sqrt_three_bounds
  intro j; fin_cases j
  · simp [W₁, ζ₁, Real.cos_pi_div_six, Real.sin_pi_div_six]; linarith
  · simp [W₁, ζ₁, Real.cos_pi_div_three, Real.sin_pi_div_three]; linarith

private lemma sum_eq_zero_of_mem_range_W₁ {x : Fin 2 → ℂ}
    (hx : WithLp.toLp 2 x ∈ LinearMap.range (coupledLaplacian W₁).toEuclideanLin) :
    x 0 + x 1 = 0 := by
  rw [range_coupledLaplacian_eq_ker_orthogonal isCoupledWeight_W₁,
    ker_coupledLaplacian_eq_span_ones isCoupledWeight_W₁] at hx
  have horth := hx (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ)))
    (Submodule.subset_span (Set.mem_singleton _))
  simpa [PiLp.inner_apply, Fin.sum_univ_two] using horth

private lemma sum_mulVec_coupledLaplacian_eq_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (v : Fin n → ℂ) :
    ∑ i : Fin n, (coupledLaplacian W *ᵥ v) i = 0 := by
  have h1 : star (fun _ : Fin n ↦ (1 : ℂ)) ⬝ᵥ (coupledLaplacian W *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (coupledLaplacian W),
      ← Matrix.star_mulVec, coupledLaplacian_conjTranspose_mulVec_const_ones W, star_zero,
      zero_dotProduct]
  simpa [dotProduct] using h1

private lemma sum_mulVec_conjTranspose_coupledLaplacian_eq_zero {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsSymm) (v : Fin n → ℂ) :
    ∑ i : Fin n, ((coupledLaplacian W)ᴴ *ᵥ v) i = 0 := by
  have h1 : star (fun _ : Fin n ↦ (1 : ℂ)) ⬝ᵥ ((coupledLaplacian W)ᴴ *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      coupledLaplacian_mulVec_const_ones hW, star_zero, zero_dotProduct]
  simpa [dotProduct] using h1

/-- Counterexample to unprojected stationarity `H X - T_ζ X Λ = 0` (Theorem 1, Eq. (5),
`Kukushkin.tex:401–405`) for a genuine `2 × 2` coupled weight matrix with non-scalar
positive-definite `T_ζ`: problems PI and PII both admit solutions, yet NO solution satisfies
`H X - T_ζ X Λ = 0` for any real diagonal `Λ`. -/
theorem counterexample_theorem_one_unprojected :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (ζ : Fin 2 → ℝ),
      IsCoupledWeight W ∧
        (∀ j : Fin 2, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        (connectionMatrix W ζ).PosDef ∧
        (problemPISet W ζ 1).Nonempty ∧
        (problemPIISet W ζ 1).Nonempty ∧
        ∀ X ∈ problemPISet W ζ 1 ∪ problemPIISet W ζ 1, ∀ lam : Fin 1 → ℝ,
          eulerHermitian W X * X -
            connectionMatrix W ζ * X * Matrix.diagonal (fun j ↦ (lam j : ℂ)) ≠ 0 := by
  refine ⟨W₁, ζ₁, isCoupledWeight_W₁, ζ₁_mem_Ioo, posDef_connectionMatrix_W₁,
    exists_mem_problemPISet (by omega) (by omega) isCoupledWeight_W₁ posDef_connectionMatrix_W₁,
    exists_mem_problemPIISet (by omega) (by omega) isCoupledWeight_W₁ posDef_connectionMatrix_W₁,
    fun X hX lam heq ↦ ?_⟩
  have hX_st : X ∈ coupledStiefelSet W₁ ζ₁ 1 :=
    hX.elim (fun h ↦ (mem_problemPISet_iff.mp h).1) (fun h ↦ (mem_problemPIISet_iff.mp h).1)
  have hHX : eulerHermitian W₁ X * X =
      connectionMatrix W₁ ζ₁ * X * Matrix.diagonal (fun j ↦ (lam j : ℂ)) :=
    sub_eq_zero.mp heq
  have hgram : Xᴴ * connectionMatrix W₁ ζ₁ * X = 1 := (mem_coupledStiefelSet_iff.mp hX_st).2
  have hlam_eq : (lam 0 : ℂ) = (Xᴴ * eulerHermitian W₁ X * X).trace := by
    have hmul := congrArg (fun M ↦ (Xᴴ * M).trace) hHX
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgram, Matrix.one_mul] at hmul
    simpa [Matrix.trace, Finset.univ_unique, Fin.default_eq_zero] using hmul.symm
  have htr_H : (Xᴴ * eulerHermitian W₁ X * X).trace =
      ((2 * ‖coupledTrace W₁ X‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : (Xᴴ * (coupledLaplacian W₁)ᴴ * X).trace = star (coupledTrace W₁ X) := by
      rw [coupledTrace_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [eulerHermitian_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, ← coupledTrace_def, hconj, RCLike.star_def,
      Complex.conj_mul', Complex.mul_conj']
    push_cast; ring
  have hlam_ne : (lam 0 : ℂ) ≠ 0 := by
    rw [hlam_eq, htr_H]
    have hre := (coupledTrace_pos_re_im_of_mem isCoupledWeight_W₁ (by omega) hX_st).1
    have hnz : coupledTrace W₁ X ≠ 0 := fun h0 ↦ by simp [h0] at hre
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hsum_x : X 0 0 + X 1 0 = 0 :=
    sum_eq_zero_of_mem_range_W₁ ((mem_coupledStiefelSet_iff.mp hX_st).1 0)
  have hx0_ne : X 0 0 ≠ 0 := by
    intro h0
    have h1 : X 1 0 = 0 := by rw [h0, zero_add] at hsum_x; exact hsum_x
    have hg0 := congrFun (congrFun hgram 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1] at hg0
  have hsum_lhs : ∑ i : Fin 2, (eulerHermitian W₁ X * X) i 0 = 0 := by
    have hcol : ∀ i : Fin 2, (eulerHermitian W₁ X * X) i 0 =
        star (coupledTrace W₁ X) * (coupledLaplacian W₁ *ᵥ X.col 0) i +
          coupledTrace W₁ X * ((coupledLaplacian W₁)ᴴ *ᵥ X.col 0) i := fun i ↦ by
      simp [eulerHermitian_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    simp_rw [hcol, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mulVec_coupledLaplacian_eq_zero,
      sum_mulVec_conjTranspose_coupledLaplacian_eq_zero isCoupledWeight_W₁.isSymm,
      mul_zero, add_zero]
  have hsum_rhs : ∑ i : Fin 2,
      (connectionMatrix W₁ ζ₁ * X * Matrix.diagonal (fun j ↦ (lam j : ℂ))) i 0 =
      ((3 * Real.sqrt 3 - 3 : ℝ) : ℂ) * X 0 0 * (lam 0 : ℂ) := by
    have hx1 : X 1 0 = -X 0 0 := eq_neg_of_add_eq_zero_right hsum_x
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte, connectionMatrix_apply,
      Fin.reduceEq, zero_mul, add_zero, zero_add]
    have h00 := connectionMatrix_W₁_apply_zero
    have h11 := connectionMatrix_W₁_apply_one
    simp only [connectionMatrix_apply, ↓reduceIte] at h00 h11
    rw [h00, h11, hx1]; push_cast; ring
  have h0eq : ((3 * Real.sqrt 3 - 3 : ℝ) : ℂ) * X 0 0 * (lam 0 : ℂ) = 0 := by
    rw [← hsum_rhs, ← hHX, hsum_lhs]
  have hdiff_ne : ((3 * Real.sqrt 3 - 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [sqrt_three_bounds.1])
  exact mul_ne_zero (mul_ne_zero hdiff_ne hx0_ne) hlam_ne h0eq

/-- Counterexample showing that for non-scalar positive-definite `T_ζ`, positive-eigenvalue
ambient generalized eigenvectors of `(Ψ(θ), T_ζ)` lie outside `R(L)`, and the ambient Stiefel
maximum of `‖coupledTrace W X‖` strictly exceeds the `R(L)`-constrained maximum. -/
theorem counterexample_ambient_eigenvector_notMem_range :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (ζ : Fin 2 → ℝ),
      IsCoupledWeight W ∧
        (∀ j : Fin 2, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        (connectionMatrix W ζ).PosDef ∧
        (∀ θ ∈ Ioo 0 (Real.pi / 2), ∀ e : Fin 2 → ℂ, e ≠ 0 → ∀ μ : ℝ, 0 < μ →
          sectorialHermitian W θ *ᵥ e = (μ : ℂ) • (connectionMatrix W ζ *ᵥ e) →
            WithLp.toLp 2 e ∉ LinearMap.range (coupledLaplacian W).toEuclideanLin) ∧
        ∃ X_amb ∈ ambientStiefelSet W ζ 1, ∀ X ∈ coupledStiefelSet W ζ 1,
          ‖coupledTrace W X‖ < ‖coupledTrace W X_amb‖ := by
  refine ⟨W₁, ζ₁, isCoupledWeight_W₁, ζ₁_mem_Ioo, posDef_connectionMatrix_W₁, ?_, ?_⟩
  · intro θ _ e he μ hμ heig hmem
    have hsum_e : e 0 + e 1 = 0 := sum_eq_zero_of_mem_range_W₁ hmem
    have he1 : e 1 = -e 0 := eq_neg_of_add_eq_zero_right hsum_e
    have he0 : e 0 ≠ 0 := fun h0 ↦ he <| funext fun i ↦ by fin_cases i <;> simp [h0, he1]
    have hsum_lhs : ∑ i : Fin 2, (sectorialHermitian W₁ θ *ᵥ e) i = 0 := by
      have hrow : ∀ i : Fin 2, (sectorialHermitian W₁ θ *ᵥ e) i =
          Complex.exp (-(θ : ℂ) * Complex.I) * (coupledLaplacian W₁ *ᵥ e) i +
            Complex.exp ((θ : ℂ) * Complex.I) * ((coupledLaplacian W₁)ᴴ *ᵥ e) i := fun i ↦ by
        simp [sectorialHermitian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.conjTranspose_apply]
        ring
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_mulVec_coupledLaplacian_eq_zero,
        sum_mulVec_conjTranspose_coupledLaplacian_eq_zero isCoupledWeight_W₁.isSymm,
        mul_zero, add_zero]
    have hsum_rhs : ∑ i : Fin 2, ((μ : ℂ) • (connectionMatrix W₁ ζ₁ *ᵥ e)) i =
        (μ : ℂ) * ((3 * Real.sqrt 3 - 3 : ℝ) : ℂ) * e 0 := by
      simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        connectionMatrix_apply, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
      have h00 := connectionMatrix_W₁_apply_zero
      have h11 := connectionMatrix_W₁_apply_one
      simp only [connectionMatrix_apply, ↓reduceIte] at h00 h11
      rw [h00, h11, he1]; push_cast; ring
    have h0eq : (μ : ℂ) * ((3 * Real.sqrt 3 - 3 : ℝ) : ℂ) * e 0 = 0 := by
      rw [← hsum_rhs, ← heig, hsum_lhs]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ.ne')
      (Complex.ofReal_ne_zero.mpr (by linarith [sqrt_three_bounds.1]))) he0 h0eq
  · let t₀ : ℝ := 2 * Real.sqrt 3 - 1
    let t₁ : ℝ := 2 - Real.sqrt 3
    have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith [sqrt_three_bounds.1]
    have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith [sqrt_three_bounds.2]
    have hden : 0 < t₀ * t₁ * (t₀ + t₁) := by positivity
    let s : ℝ := Real.sqrt (t₀ * t₁ * (t₀ + t₁))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hden
    have hs_sq : s ^ 2 = t₀ * t₁ * (t₀ + t₁) := Real.sq_sqrt hden.le
    let X_amb : Matrix (Fin 2) (Fin 1) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then ((t₁ / s : ℝ) : ℂ) else ((-t₀ / s : ℝ) : ℂ)
    have hX_amb_mem : X_amb ∈ ambientStiefelSet W₁ ζ₁ 1 := by
      rw [mem_ambientStiefelSet_iff]; ext a b; fin_cases a; fin_cases b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, X_amb, Matrix.of_apply, ↓reduceIte, Fin.reduceEq,
        connectionMatrix_apply, mul_zero, add_zero, zero_add, RCLike.star_def,
        Complex.conj_ofReal]
      have h00 := connectionMatrix_W₁_apply_zero
      have h11 := connectionMatrix_W₁_apply_one
      simp only [connectionMatrix_apply, ↓reduceIte] at h00 h11
      rw [h00, h11]
      change ((t₁ / s : ℝ) : ℂ) * (t₀ : ℂ) * ((t₁ / s : ℝ) : ℂ) +
          ((-t₀ / s : ℝ) : ℂ) * (t₁ : ℂ) * ((-t₀ / s : ℝ) : ℂ) = 1
      norm_cast
      have hnum : (t₁ / s) * t₀ * (t₁ / s) + (-t₀ / s) * t₁ * (-t₀ / s) =
          (t₀ * t₁ * (t₀ + t₁)) / s ^ 2 := by ring
      rw [hnum, hs_sq, div_self hden.ne']
    have htr_formula : ∀ Y : Matrix (Fin 2) (Fin 1) ℂ,
        ‖coupledTrace W₁ Y‖ = ‖Y 0 0 - Y 1 0‖ ^ 2 * ‖(2 + Complex.I : ℂ)‖ := fun Y ↦ by
      rw [coupledTrace_eq_half_sum_sq isCoupledWeight_W₁.isSymm Y]
      simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        sub_self, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul, zero_add,
        add_zero, W₁, Matrix.of_apply, norm_sub_rev (Y 1 0) (Y 0 0)]
      rw [show (1 / 2 : ℂ) * ((((‖Y 0 0 - Y 1 0‖ ^ 2 : ℝ) : ℂ) * (2 + Complex.I)) +
          (((‖Y 0 0 - Y 1 0‖ ^ 2 : ℝ) : ℂ) * (2 + Complex.I))) =
          ((‖Y 0 0 - Y 1 0‖ ^ 2 : ℝ) : ℂ) * (2 + Complex.I) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hdiff_amb : ‖X_amb 0 0 - X_amb 1 0‖ ^ 2 = (t₀ + t₁) / (t₀ * t₁) := by
      have hsub : X_amb 0 0 - X_amb 1 0 = (((t₀ + t₁) / s : ℝ) : ℂ) := by
        simp only [X_amb, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, hs_sq]
      field_simp
    refine ⟨X_amb, hX_amb_mem, fun X hX ↦ ?_⟩
    have hsum_x : X 0 0 + X 1 0 = 0 :=
      sum_eq_zero_of_mem_range_W₁ ((mem_coupledStiefelSet_iff.mp hX).1 0)
    have hx1 : X 1 0 = -X 0 0 := eq_neg_of_add_eq_zero_right hsum_x
    have hnorm_x0 : (t₀ + t₁) * ‖X 0 0‖ ^ 2 = 1 := by
      have hg := congrArg Complex.re (congrFun (congrFun (mem_coupledStiefelSet_iff.mp hX).2 0) 0)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_two, connectionMatrix_apply, Fin.reduceEq,
        ↓reduceIte, mul_zero, add_zero, zero_add] at hg
      have h00 := connectionMatrix_W₁_apply_zero
      have h11 := connectionMatrix_W₁_apply_one
      simp only [connectionMatrix_apply, ↓reduceIte] at h00 h11
      rw [h00, h11, hx1] at hg
      have hrew : (star (X 0 0) * (t₀ : ℂ) * X 0 0 + star (-X 0 0) * (t₁ : ℂ) * -X 0 0).re =
          (t₀ + t₁) * ‖X 0 0‖ ^ 2 := by
        have h1 : star (X 0 0) * (t₀ : ℂ) * X 0 0 + star (-X 0 0) * (t₁ : ℂ) * -X 0 0 =
            (((t₀ + t₁) * ‖X 0 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_neg, RCLike.star_def,
            show starRingEnd ℂ (X 0 0) * (t₀ : ℂ) * X 0 0 +
                -starRingEnd ℂ (X 0 0) * (t₁ : ℂ) * -X 0 0 =
                ((t₀ : ℂ) + (t₁ : ℂ)) * (starRingEnd ℂ (X 0 0) * X 0 0) by ring,
            Complex.conj_mul']
          push_cast; ring
        rw [h1, Complex.ofReal_re]
      rw [hrew, Complex.one_re] at hg; exact hg
    have hdiff_X : ‖X 0 0 - X 1 0‖ ^ 2 = 4 / (t₀ + t₁) := by
      rw [hx1, sub_neg_eq_add, show X 0 0 + X 0 0 = (2 : ℂ) * X 0 0 by ring, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]
      have hne : t₀ + t₁ ≠ 0 := by linarith
      field_simp; linarith
    rw [htr_formula X, htr_formula X_amb, hdiff_X, hdiff_amb]
    have hWpos : 0 < ‖(2 + Complex.I : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
    refine mul_lt_mul_of_pos_right ?_ hWpos
    have hstrict : 0 < (t₀ - t₁) ^ 2 :=
      sq_pos_of_pos (by dsimp [t₀, t₁]; linarith [sqrt_three_bounds.1])
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith

end CounterexampleNonScalar

private lemma injective_toEuclideanLin_of_stiefel {V : Matrix (Fin 3) (Fin 2) ℂ}
    (hV : V ∈ Matrix.stiefelSet (Fin 3) (Fin 2) ℂ) : Function.Injective V.toEuclideanLin :=
  fun x y hxy ↦ by
    have h1 : Vᴴ.toEuclideanLin ∘ₗ V.toEuclideanLin = LinearMap.id := by
      rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
        Matrix.mem_stiefelSet_iff.mp hV, Matrix.toLpLin_one]
    simpa using (congrArg (fun f : _ →ₗ[ℂ] _ ↦ f x) h1).symm.trans
      ((congrArg Vᴴ.toEuclideanLin hxy).trans (congrArg (fun f : _ →ₗ[ℂ] _ ↦ f y) h1))

private lemma inv_sqrt_smul_one {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))⁻¹ = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • 1 := by
  have hsqrt : CFC.sqrt ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (Real.sqrt c : ℂ) • 1 :=
    CFC.sqrt_unique (by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hc.le])
      (Matrix.nonneg_iff_posSemidef.mpr <| Matrix.PosSemidef.one.smul
        (Complex.zero_le_real.mpr (Real.sqrt_nonneg c)))
  rw [hsqrt]
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Complex.ofReal_one, one_smul]

private lemma exp_neg_mul_I (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-! ### 2. Scalar-Connection Non-Diagonal `m = 2` Counterexample and Strict-Gap Witness -/

section CounterexampleNonDiagonalAndWitness

private def W₂ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun s j ↦
    if (s = 0 ∧ j = 1) ∨ (s = 1 ∧ j = 0) ∨ (s = 2 ∧ j = 2) then 2 + 2 * Complex.I
    else 1 + Complex.I

private def ζ₂ : Fin 3 → ℝ := fun _ ↦ Real.pi / 6

private lemma isCoupledWeight_W₂ : IsCoupledWeight W₂ := by
  rw [isCoupledWeight_iff]
  refine ⟨?_, fun s j ↦ ?_⟩
  · ext s j; fin_cases s <;> fin_cases j <;> simp [W₂]
  · fin_cases s <;> fin_cases j <;> simp [W₂]

private lemma ζ₂_mem_Ioo (j : Fin 3) : ζ₂ j ∈ Ioo 0 (Real.pi / 2) := by
  simp only [ζ₂, mem_Ioo]; constructor <;> linarith [Real.pi_pos]

private lemma degreeDiag_W₂ (j : Fin 3) : degreeDiag W₂ j j = 4 + 4 * Complex.I := by
  fin_cases j <;> simp [degreeDiag_apply, Fin.sum_univ_three, W₂] <;> ring

private def c₂ : ℝ := 2 * Real.sqrt 3 - 2

private lemma c₂_pos : 0 < c₂ := by dsimp [c₂]; linarith [sqrt_three_bounds.1]

private lemma connectionMatrix_W₂_eq :
    connectionMatrix W₂ ζ₂ = (c₂ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext s j
  by_cases hsj : s = j
  · subst hsj
    simp only [connectionMatrix_apply, ↓reduceIte, degreeDiag_W₂, ζ₂, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, c₂]
    congr 1; ring
  · simp [connectionMatrix_apply, hsj, Matrix.one_apply_ne hsj]

private lemma posDef_connectionMatrix_W₂ : (connectionMatrix W₂ ζ₂).PosDef := by
  rw [connectionMatrix_W₂_eq]
  exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr c₂_pos)

private def v₁ : Fin 3 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((-1 / Real.sqrt 2 : ℝ) : ℂ), 0]

private def v₂ : Fin 3 → ℂ :=
  ![((1 / Real.sqrt 6 : ℝ) : ℂ), ((1 / Real.sqrt 6 : ℝ) : ℂ), ((-2 / Real.sqrt 6 : ℝ) : ℂ)]

private def V₂ : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i

private lemma V₂_mem_stiefel : V₂ ∈ Matrix.stiefelSet (Fin 3) (Fin 2) ℂ := by
  rw [Matrix.mem_stiefelSet_iff]; ext a b
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h6ne : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, V₂, v₁, v₂, map_ofNat]
  · field_simp [h2ne]; linear_combination -h2
  · field_simp [h2ne, h6ne]; ring
  · field_simp [h2ne, h6ne]; ring
  · field_simp [h6ne]; linear_combination -h6

private lemma range_V₂_eq_range_L {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : IsCoupledWeight W) :
    LinearMap.range V₂.toEuclideanLin = LinearMap.range (coupledLaplacian W).toEuclideanLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [range_coupledLaplacian_eq_ker_orthogonal hW, ker_coupledLaplacian_eq_span_ones hW]
    rintro _ ⟨y, rfl⟩ z hz
    rw [Submodule.mem_span_singleton] at hz; obtain ⟨α, rfl⟩ := hz
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, V₂, Matrix.of_apply, v₁, v₂, PiLp.smul_apply,
      RCLike.inner_apply, smul_eq_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]
    push_cast; ring
  · rw [LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_stiefel V₂_mem_stiefel),
      finrank_euclideanSpace_fin, finrank_range_coupledLaplacian hW]

private lemma coupledLaplacian_W₂_mulVec_v₁ :
    coupledLaplacian W₂ *ᵥ v₁ = (5 + 5 * Complex.I) • v₁ := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coupledLaplacian_apply, W₂, v₁] <;> ring

private lemma coupledLaplacian_W₂_mulVec_v₂ :
    coupledLaplacian W₂ *ᵥ v₂ = (3 + 3 * Complex.I) • v₂ := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coupledLaplacian_apply, W₂, v₂] <;> ring

private lemma V₂_conjTranspose_mul_L_W₂_mul_V₂ :
    V₂ᴴ * coupledLaplacian W₂ * V₂ =
      Matrix.diagonal ![(5 + 5 * Complex.I : ℂ), (3 + 3 * Complex.I : ℂ)] := by
  have hLV : coupledLaplacian W₂ * V₂ =
      V₂ * Matrix.diagonal ![(5 + 5 * Complex.I : ℂ), (3 + 3 * Complex.I : ℂ)] := by
    ext i j; fin_cases j
    · simpa [V₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, mul_comm] using congrFun coupledLaplacian_W₂_mulVec_v₁ i
    · simpa [V₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, mul_comm] using congrFun coupledLaplacian_W₂_mulVec_v₂ i
  rw [Matrix.mul_assoc, hLV, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp V₂_mem_stiefel,
    Matrix.one_mul]

/-- Counterexample for `m = 2` with scalar positive-definite `T_ζ`: there exists a solution
`X ∈ problemPISet W ζ 2 ∩ problemPIISet W ζ 2` such that `H(X) X - T_ζ X Λ ≠ 0` for every real
diagonal matrix `Λ` (demonstrating that right unitary rotation `Q ∈ U(m)` is needed for `m ≥ 2`). -/
theorem counterexample_theorem_one_nondiagonal_m_two :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (ζ : Fin 3 → ℝ) (c : ℝ),
      0 < c ∧
        IsCoupledWeight W ∧
        (∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
        (connectionMatrix W ζ).PosDef ∧
        ∃ X ∈ problemPISet W ζ 2 ∩ problemPIISet W ζ 2, ∀ lam : Fin 2 → ℝ,
          eulerHermitian W X * X -
            connectionMatrix W ζ * X * Matrix.diagonal (fun j ↦ (lam j : ℂ)) ≠ 0 := by
  refine ⟨W₂, ζ₂, c₂, c₂_pos, isCoupledWeight_W₂, ζ₂_mem_Ioo, connectionMatrix_W₂_eq,
    posDef_connectionMatrix_W₂, ?_⟩
  let s : ℝ := Real.sqrt (2 * c₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [c₂_pos])
  have hs_sq : s ^ 2 = 2 * c₂ := Real.sq_sqrt (by linarith [c₂_pos])
  let Y₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / s : ℝ) : ℂ) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1
  let X₀ : Matrix (Fin 3) (Fin 2) ℂ := V₂ * Y₀
  have hY₀_gram : Y₀ᴴ * Y₀ = ((c₂⁻¹ : ℝ) : ℂ) • 1 := by
    have hs_sq' : (s : ℂ) ^ 2 = 2 * (c₂ : ℂ) := by exact_mod_cast hs_sq
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hc2_ne : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c₂_pos.ne'
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Y₀, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hs_ne, hc2_ne]; linear_combination -hs_sq'
    · field_simp [hs_ne, hc2_ne]; linear_combination -hs_sq'
  have hX₀_st : X₀ ∈ coupledStiefelSet W₂ ζ₂ 2 := by
    rw [mem_coupledStiefelSet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← range_V₂_eq_range_L isCoupledWeight_W₂]
      refine ⟨WithLp.toLp 2 (Y₀.col j), ?_⟩
      ext i; simp [X₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    · rw [connectionMatrix_W₂_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      calc (c₂ : ℂ) • (X₀ᴴ * X₀) = (c₂ : ℂ) • (Y₀ᴴ * (V₂ᴴ * V₂) * Y₀) := by
            simp only [X₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (c₂ : ℂ) • (Y₀ᴴ * Y₀) := by
            rw [Matrix.mem_stiefelSet_iff.mp V₂_mem_stiefel, Matrix.mul_one]
        _ = 1 := by
            rw [hY₀_gram, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ c₂_pos.ne',
              Complex.ofReal_one, one_smul]
  have hconst_tr : ∀ X ∈ coupledStiefelSet W₂ ζ₂ 2,
      coupledTrace W₂ X = ((c₂⁻¹ : ℝ) : ℂ) * (8 + 8 * Complex.I) := fun X hX ↦ by
    obtain ⟨Y, hVY⟩ := (Matrix.col_toLp_mem_range_toEuclideanLin_iff V₂_mem_stiefel X).mp fun j ↦
      range_V₂_eq_range_L isCoupledWeight_W₂ ▸ (mem_coupledStiefelSet_iff.mp hX).1 j
    have hYY : Yᴴ * Y = ((c₂⁻¹ : ℝ) : ℂ) • 1 := by
      have hg := (mem_coupledStiefelSet_iff.mp hX).2
      rw [← hVY, connectionMatrix_W₂_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.conjTranspose_mul, Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc V₂ᴴ V₂ Y,
        Matrix.mem_stiefelSet_iff.mp V₂_mem_stiefel, Matrix.one_mul] at hg
      have hsc := congrArg (((c₂⁻¹ : ℝ) : ℂ) • ·) hg
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ c₂_pos.ne', Complex.ofReal_one,
        one_smul] at hsc
      exact hsc
    have hU : (((Real.sqrt c₂ : ℝ) : ℂ) • Y)ᴴ * (((Real.sqrt c₂ : ℝ) : ℂ) • Y) = 1 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hYY, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt c₂_pos.le, mul_inv_cancel₀ c₂_pos.ne', Complex.ofReal_one, one_smul]
    have hUU' : Y * Yᴴ = ((c₂⁻¹ : ℝ) : ℂ) • 1 := by
      have hsq : (((Real.sqrt c₂ : ℝ) : ℂ) • Y) * (((Real.sqrt c₂ : ℝ) : ℂ) • Y)ᴴ = 1 := by
        have hmem : (((Real.sqrt c₂ : ℝ) : ℂ) • Y) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr hU
        exact Matrix.mem_unitaryGroup_iff.mp hmem
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt c₂_pos.le] at hsq
      have hsc := congrArg (((c₂⁻¹ : ℝ) : ℂ) • ·) hsq
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ c₂_pos.ne', Complex.ofReal_one,
        one_smul] at hsc
      exact hsc
    rw [coupledTrace_def, ← hVY, Matrix.conjTranspose_mul,
      show Yᴴ * V₂ᴴ * coupledLaplacian W₂ * (V₂ * Y) =
        Yᴴ * (V₂ᴴ * coupledLaplacian W₂ * V₂) * Y by simp only [Matrix.mul_assoc],
      V₂_conjTranspose_mul_L_W₂_mul_V₂, Matrix.mul_assoc Yᴴ, Matrix.trace_mul_comm Yᴴ,
      Matrix.mul_assoc, hUU', Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    congr 1; simp [Matrix.trace, Fin.sum_univ_two]; ring
  have hX₀_PI : X₀ ∈ problemPISet W₂ ζ₂ 2 :=
    mem_problemPISet_iff.mpr ⟨hX₀_st, fun X hX ↦ by rw [hconst_tr X₀ hX₀_st, hconst_tr X hX]⟩
  have hX₀_PII : X₀ ∈ problemPIISet W₂ ζ₂ 2 :=
    mem_problemPIISet_iff.mpr ⟨hX₀_st, fun X hX ↦ by rw [hconst_tr X₀ hX₀_st, hconst_tr X hX]⟩
  refine ⟨X₀, ⟨hX₀_PI, hX₀_PII⟩, fun lam heq ↦ ?_⟩
  have hHX : eulerHermitian W₂ X₀ * X₀ =
      connectionMatrix W₂ ζ₂ * X₀ * Matrix.diagonal (fun j ↦ (lam j : ℂ)) :=
    sub_eq_zero.mp heq
  have hdiag : X₀ᴴ * eulerHermitian W₂ X₀ * X₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    have hmul := congrArg (X₀ᴴ * ·) hHX
    simp only [← Matrix.mul_assoc, (mem_coupledStiefelSet_iff.mp hX₀_st).2, Matrix.one_mul] at hmul
    exact hmul
  have h01 := congrFun (congrFun hdiag 0) 1
  rw [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
  have hVH : V₂ᴴ * eulerHermitian W₂ X₀ * V₂ =
      ((c₂⁻¹ : ℝ) : ℂ) • Matrix.diagonal ![(160 : ℂ), (96 : ℂ)] := by
    have htr₀ := hconst_tr X₀ hX₀_st
    have hVLV := V₂_conjTranspose_mul_L_W₂_mul_V₂
    have hVLHV : V₂ᴴ * (coupledLaplacian W₂)ᴴ * V₂ =
        Matrix.diagonal ![(5 - 5 * Complex.I : ℂ), (3 - 3 * Complex.I : ℂ)] := by
      have hc := congrArg Matrix.conjTranspose hVLV
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] at hc
      rw [Matrix.mul_assoc, hc]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Matrix.conjTranspose_apply] <;> ring
    rw [eulerHermitian_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hVLV, hVLHV, htr₀]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [RCLike.star_def, Complex.conj_ofReal] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hX01 : (X₀ᴴ * eulerHermitian W₂ X₀ * X₀) 0 1 = ((32 / (c₂ * c₂) : ℝ) : ℂ) := by
    rw [show X₀ᴴ * eulerHermitian W₂ X₀ * X₀ = Y₀ᴴ * (V₂ᴴ * eulerHermitian W₂ X₀ * V₂) * Y₀ by
        simp only [X₀, Matrix.conjTranspose_mul, Matrix.mul_assoc], hVH]
    have hs_sq' : (s : ℂ) ^ 2 = 2 * (c₂ : ℂ) := by exact_mod_cast hs_sq
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hc2_ne : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c₂_pos.ne'
    simp [Y₀, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hs_ne, hc2_ne]
    linear_combination -32 * hs_sq'
  rw [hX01] at h01
  have hc2p := c₂_pos
  exact Complex.ofReal_ne_zero.mpr (by positivity) h01

private lemma subspaceCompressedPencil_W₂ (θ : ℝ) :
    subspaceCompressedPencil W₂ ζ₂ V₂ θ = Matrix.diagonal
      ![((10 * (Real.cos θ + Real.sin θ) / c₂ : ℝ) : ℂ),
        ((6 * (Real.cos θ + Real.sin θ) / c₂ : ℝ) : ℂ)] := by
  have hVc : V₂ᴴ * connectionMatrix W₂ ζ₂ * V₂ = (c₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [connectionMatrix_W₂_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mem_stiefelSet_iff.mp V₂_mem_stiefel]
  have hVLHV : V₂ᴴ * (coupledLaplacian W₂)ᴴ * V₂ =
      Matrix.diagonal ![(5 - 5 * Complex.I : ℂ), (3 - 3 * Complex.I : ℂ)] := by
    have hc := congrArg Matrix.conjTranspose V₂_conjTranspose_mul_L_W₂_mul_V₂
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at hc
    rw [Matrix.mul_assoc, hc]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.conjTranspose_apply] <;> ring
  rw [subspaceCompressedPencil_def, hVc, inv_sqrt_smul_one c₂_pos, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt c₂_pos.le, sectorialHermitian_def, Matrix.sectorialPencilHerm_def,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, V₂_conjTranspose_mul_L_W₂_mul_V₂, hVLHV]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, smul_eq_mul, mul_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (rw [exp_neg_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin];
      push_cast; ring_nf; rw [Complex.I_sq]; ring)

private lemma eigenvalues₀_subspaceCompressedPencil_W₂ {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    (isHermitian_subspaceCompressedPencil W₂ ζ₂ V₂ θ).eigenvalues₀ ⟨0, by simp⟩ =
      10 * (Real.cos θ + Real.sin θ) / c₂ ∧
    (isHermitian_subspaceCompressedPencil W₂ ζ₂ V₂ θ).eigenvalues₀ ⟨1, by simp⟩ =
      6 * (Real.cos θ + Real.sin θ) / c₂ := by
  have hcs : 0 ≤ Real.cos θ + Real.sin θ :=
    add_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩)
  let hM := isHermitian_subspaceCompressedPencil W₂ ζ₂ V₂ θ
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦
    if i.1 = 0 then 10 * (Real.cos θ + Real.sin θ) / c₂ else 6 * (Real.cos θ + Real.sin θ) / c₂
  have hanti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp only [μ, ↓reduceIte, one_ne_zero]
      exact div_le_div_of_nonneg_right (by linarith) c₂_pos.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hc0 : Fin.cast (Fintype.card_fin 2) ⟨0, by decide⟩ = (0 : Fin 2) := rfl
  have hc1 : Fin.cast (Fintype.card_fin 2) ⟨1, by decide⟩ = (1 : Fin 2) := rfl
  have h1ne : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 2))) ≠ 0 := by decide
  have heig : ∀ i : Fin (Fintype.card (Fin 2)),
      (subspaceCompressedPencil W₂ ζ₂ V₂ θ).toEuclideanLin (b (Fin.cast (Fintype.card_fin 2) i)) =
        (μ i : ℂ) • b (Fin.cast (Fintype.card_fin 2) i) := fun i ↦ by
    ext r; fin_cases i
    · rw [hc0]; fin_cases r <;>
        simp [b, μ, subspaceCompressedPencil_W₂, Matrix.toLpLin_apply,
          EuclideanSpace.basisFun_apply]
    · rw [hc1]; fin_cases r <;>
        simp [b, μ, h1ne, subspaceCompressedPencil_W₂, Matrix.toLpLin_apply,
          EuclideanSpace.basisFun_apply]
  have hEq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace
    (b.reindex (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv) hanti fun i ↦ by
      simpa [OrthonormalBasis.reindex_apply] using heig i
  exact ⟨congrFun hEq ⟨0, by simp⟩, congrFun hEq ⟨1, by simp⟩⟩

/-- Intended-domain joint non-vacuity witness (`n = 3, m = 1`, scalar positive-definite `T_ζ`):
all hypotheses of `theorem_one_repaired`, `theorem_one_scalar_connection`,
`lemma_two_subspace_local_analytic_eigenvector`, `theorem_two_repaired`,
`theorem_two_pi_unique_of_gap`, `theorem_two_pii_unique_of_gap`, and
`theorem_two_scalar_connection` hold jointly, with strict spectral gaps, simple eigenvalue at
`θ = π / 4`, and strictly positive `metricGap X₁ X₂` between optimal PI and PII embeddings. -/
theorem witness_intended_domain_strict_gap :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (ζ : Fin 3 → ℝ) (c : ℝ) (V : Matrix (Fin 3) (Fin 2) ℂ),
      0 < c ∧
        IsCoupledWeight W ∧
        (∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
        (connectionMatrix W ζ).PosDef ∧
        V ∈ Matrix.stiefelSet (Fin 3) (Fin 2) ℂ ∧
        LinearMap.range V.toEuclideanLin = LinearMap.range (coupledLaplacian W).toEuclideanLin ∧
        IsMaxOn (subspaceBottomEnvelope W ζ V 1 (by omega)) (Icc 0 (Real.pi / 2)) (Real.pi / 4) ∧
        IsMaxOn (subspaceTopEnvelope W ζ V 1 (by omega)) (Icc 0 (Real.pi / 2)) (Real.pi / 4) ∧
        (isHermitian_subspaceCompressedPencil W ζ V (Real.pi / 4)).eigenvalues₀ ⟨1, by simp⟩ <
          (isHermitian_subspaceCompressedPencil W ζ V (Real.pi / 4)).eigenvalues₀ ⟨0, by simp⟩ ∧
        Polynomial.rootMultiplicity
          (((isHermitian_subspaceCompressedPencil W ζ V (Real.pi / 4)).eigenvalues₀
            ⟨0, by simp⟩ : ℝ) : ℂ)
          (subspaceCompressedPencil W ζ V (Real.pi / 4)).charpoly = 1 ∧
        ∃ X₁ ∈ problemPISet W ζ 1, ∃ X₂ ∈ problemPIISet W ζ 1, 0 < metricGap X₁ X₂ := by
  have hpi4 : Real.pi / 4 ∈ Icc 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcs_le : ∀ θ : ℝ,
      Real.cos θ + Real.sin θ ≤ Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4) :=
    fun θ ↦ by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : (Real.cos θ + Real.sin θ) ^ 2 ≤ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ - Real.sin θ)]
      have hrt : Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 := by ring
      rw [hrt]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have heig4 := eigenvalues₀_subspaceCompressedPencil_W₂ hpi4
  have hcs4_pos : 0 < Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; positivity
  have hgap :
      (isHermitian_subspaceCompressedPencil W₂ ζ₂ V₂ (Real.pi / 4)).eigenvalues₀ ⟨1, by simp⟩ <
      (isHermitian_subspaceCompressedPencil W₂ ζ₂ V₂ (Real.pi / 4)).eigenvalues₀ ⟨0, by simp⟩ := by
    rw [heig4.1, heig4.2]; exact div_lt_div_of_pos_right (by linarith) c₂_pos
  have hmax_bot : IsMaxOn (subspaceBottomEnvelope W₂ ζ₂ V₂ 1 (by omega)) (Icc 0 (Real.pi / 2))
      (Real.pi / 4) := fun θ hθ ↦ by
    change subspaceBottomEnvelope W₂ ζ₂ V₂ 1 (by omega) θ ≤
      subspaceBottomEnvelope W₂ ζ₂ V₂ 1 (by omega) (Real.pi / 4)
    rw [subspaceBottomEnvelope_def, subspaceBottomEnvelope_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 := (eigenvalues₀_subspaceCompressedPencil_W₂ hθ).2
    have h2 := heig4.2
    have hrev :
        ((Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) (0 : Fin 1)).rev) = ⟨1, by simp⟩ :=
      Fin.ext rfl
    rw [hrev, h1, h2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hcs_le θ]) c₂_pos.le)
      (by norm_num)
  have hmax_top : IsMaxOn (subspaceTopEnvelope W₂ ζ₂ V₂ 1 (by omega)) (Icc 0 (Real.pi / 2))
      (Real.pi / 4) := fun θ hθ ↦ by
    change subspaceTopEnvelope W₂ ζ₂ V₂ 1 (by omega) θ ≤
      subspaceTopEnvelope W₂ ζ₂ V₂ 1 (by omega) (Real.pi / 4)
    rw [subspaceTopEnvelope_def, subspaceTopEnvelope_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 := (eigenvalues₀_subspaceCompressedPencil_W₂ hθ).1
    have h2 := heig4.1
    have h0 : Fin.castLE (by simp : 1 ≤ Fintype.card (Fin 2)) (0 : Fin 1) = ⟨0, by simp⟩ :=
      Fin.ext rfl
    rw [h0, h1, h2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [hcs_le θ]) c₂_pos.le)
      (by norm_num)
  have hsimple : Polynomial.rootMultiplicity
      (((isHermitian_subspaceCompressedPencil W₂ ζ₂ V₂ (Real.pi / 4)).eigenvalues₀
        ⟨0, by simp⟩ : ℝ) : ℂ)
      (subspaceCompressedPencil W₂ ζ₂ V₂ (Real.pi / 4)).charpoly = 1 := by
    rw [heig4.1, subspaceCompressedPencil_W₂, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    let a : ℂ := ((10 * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4)) / c₂ : ℝ) : ℂ)
    let b : ℂ := ((6 * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4)) / c₂ : ℝ) : ℂ)
    have hab : a ≠ b := by
      intro h; have hr := Complex.ofReal_injective h
      have hlt : 6 * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4)) <
          10 * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4)) := by linarith
      linarith [div_lt_div_of_pos_right hlt c₂_pos]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
        (Polynomial.X_sub_C_ne_zero b)),
      Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (fun h ↦ hab (sub_eq_zero.mp (by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
        exact h))),
      add_zero]
  obtain ⟨X₁, hX₁⟩ :=
    exists_mem_problemPISet (n := 3) (m := 1) (by omega) (by omega) isCoupledWeight_W₂
      posDef_connectionMatrix_W₂
  obtain ⟨X₂, hX₂⟩ :=
    exists_mem_problemPIISet (n := 3) (m := 1) (by omega) (by omega) isCoupledWeight_W₂
      posDef_connectionMatrix_W₂
  have hne : X₁ ≠ X₂ := by
    intro heq
    have hrep := theorem_two_repaired (n := 3) (m := 1) (by omega) (by omega) isCoupledWeight_W₂
      posDef_connectionMatrix_W₂ V₂_mem_stiefel (range_V₂_eq_range_L isCoupledWeight_W₂)
    have h1 := hrep.2.2.2.2.1 X₁ hX₁
    have h2 := hrep.2.2.2.2.2.1 X₂ hX₂
    have hs1 : sSup ((subspaceBottomEnvelope W₂ ζ₂ V₂ 1 (by omega)) '' Icc 0 (Real.pi / 2)) =
        subspaceBottomEnvelope W₂ ζ₂ V₂ 1 (by omega) (Real.pi / 4) :=
      le_antisymm
        (csSup_le ⟨_, Real.pi / 4, hpi4, rfl⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hmax_bot hθ))
        (le_csSup ⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax_bot hθ⟩ ⟨Real.pi / 4, hpi4, rfl⟩)
    have hs2 : sSup ((subspaceTopEnvelope W₂ ζ₂ V₂ 1 (by omega)) '' Icc 0 (Real.pi / 2)) =
        subspaceTopEnvelope W₂ ζ₂ V₂ 1 (by omega) (Real.pi / 4) :=
      le_antisymm
        (csSup_le ⟨_, Real.pi / 4, hpi4, rfl⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hmax_top hθ))
        (le_csSup ⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax_top hθ⟩ ⟨Real.pi / 4, hpi4, rfl⟩)
    rw [heq] at h1; rw [hs1] at h1; rw [hs2] at h2
    have hbot_lt_top : subspaceBottomEnvelope W₂ ζ₂ V₂ 1 (by omega) (Real.pi / 4) <
        subspaceTopEnvelope W₂ ζ₂ V₂ 1 (by omega) (Real.pi / 4) := by
      rw [subspaceBottomEnvelope_def, subspaceTopEnvelope_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact mul_lt_mul_of_pos_left hgap (by norm_num)
    linarith
  have hmg : 0 < metricGap X₁ X₂ :=
    lt_of_le_of_ne (metricGap_nonneg X₁ X₂) fun h0 ↦ hne ((metricGap_eq_zero_iff X₁ X₂).mp h0.symm)
  exact ⟨W₂, ζ₂, c₂, V₂, c₂_pos, isCoupledWeight_W₂, ζ₂_mem_Ioo, connectionMatrix_W₂_eq,
    posDef_connectionMatrix_W₂, V₂_mem_stiefel, range_V₂_eq_range_L isCoupledWeight_W₂,
    hmax_bot, hmax_top, hgap, hsimple, X₁, hX₁, X₂, hX₂, hmg⟩

end CounterexampleNonDiagonalAndWitness

/-! ### 3. Eigenvalue-Crossing Counterexample for Lemma 2 and Main Theorem 2 (`n = 3, m = 1`) -/

section CounterexampleCrossingAndNonUniqueness

private def W₃ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun s j ↦
    match s.1, j.1 with
    | 0, 0 => 3 + Complex.I
    | 0, 1 => 2 + 2 * Complex.I
    | 0, 2 => 1 + 3 * Complex.I
    | 1, 0 => 2 + 2 * Complex.I
    | 1, 1 => 1 + 3 * Complex.I
    | 1, 2 => 3 + Complex.I
    | 2, 0 => 1 + 3 * Complex.I
    | 2, 1 => 3 + Complex.I
    | _, _ => 2 + 2 * Complex.I

private def ζ₃ : Fin 3 → ℝ := fun _ ↦ Real.pi / 6

private def c₃ : ℝ := 3 * Real.sqrt 3 - 3

private lemma c₃_pos : 0 < c₃ := by dsimp [c₃]; linarith [sqrt_three_bounds.1]

private lemma isCoupledWeight_W₃ : IsCoupledWeight W₃ := by
  rw [isCoupledWeight_iff]
  refine ⟨?_, fun s j ↦ ?_⟩
  · ext s j; fin_cases s <;> fin_cases j <;> simp [W₃]
  · fin_cases s <;> fin_cases j <;> simp [W₃]

private lemma ζ₃_mem_Ioo (j : Fin 3) : ζ₃ j ∈ Ioo 0 (Real.pi / 2) := by
  simp only [ζ₃, mem_Ioo]; constructor <;> linarith [Real.pi_pos]

private lemma degreeDiag_W₃ (j : Fin 3) : degreeDiag W₃ j j = 6 + 6 * Complex.I := by
  fin_cases j <;> simp [degreeDiag_apply, Fin.sum_univ_three, W₃] <;> ring

private lemma connectionMatrix_W₃_eq :
    connectionMatrix W₃ ζ₃ = (c₃ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext s j
  by_cases hsj : s = j
  · subst hsj
    simp only [connectionMatrix_apply, ↓reduceIte, degreeDiag_W₃, ζ₃, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, c₃]
    congr 1; ring
  · simp [connectionMatrix_apply, hsj, Matrix.one_apply_ne hsj]

private lemma posDef_connectionMatrix_W₃ : (connectionMatrix W₃ ζ₃).PosDef := by
  rw [connectionMatrix_W₃_eq]
  exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr c₃_pos)

private def uPlus : Fin 3 → ℂ := fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₁ i - v₂ i)

private def uMinus : Fin 3 → ℂ := fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (v₁ i + v₂ i)

private def lamPlus : ℂ := ((6 + Real.sqrt 3 : ℝ) : ℂ) + ((6 - Real.sqrt 3 : ℝ) : ℂ) * Complex.I

private def lamMinus : ℂ := ((6 - Real.sqrt 3 : ℝ) : ℂ) + ((6 + Real.sqrt 3 : ℝ) : ℂ) * Complex.I

private def U₃ : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then uPlus i else uMinus i

private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma U₃_eq_V₂_mul_rot :
    U₃ = V₂ * (((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (-1 : ℂ) else 1) := by
  ext i j; fin_cases j <;>
    simp [U₃, V₂, uPlus, uMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma U₃_mem_stiefel : U₃ ∈ Matrix.stiefelSet (Fin 3) (Fin 2) ℂ := by
  rw [U₃_eq_V₂_mul_rot]
  refine Matrix.mul_mem_stiefelSet_of_mem_unitaryGroup V₂_mem_stiefel ?_
  rw [Matrix.mem_unitaryGroup_iff']
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [h2ne]; linear_combination -h2
  · field_simp [h2ne]; linear_combination -h2

private lemma range_U₃_eq_range_L :
    LinearMap.range U₃.toEuclideanLin = LinearMap.range (coupledLaplacian W₃).toEuclideanLin := by
  rw [← range_V₂_eq_range_L isCoupledWeight_W₃]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [U₃_eq_V₂_mul_rot]; rintro _ ⟨y, rfl⟩
    refine ⟨WithLp.toLp 2 ((((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (-1 : ℂ) else 1) *ᵥ y.ofLp), ?_⟩
    ext i; simp [Matrix.toLpLin_apply, mulVec_mulVec]
  · rw [LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_stiefel U₃_mem_stiefel),
      LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_stiefel V₂_mem_stiefel)]

private lemma coupledLaplacian_W₃_mulVec_uPlus :
    coupledLaplacian W₃ *ᵥ uPlus = lamPlus • uPlus := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    norm_cast; exact sqrt6_eq
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coupledLaplacian_apply, W₃, uPlus,
      v₁, v₂, lamPlus, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one,
      Fin.val_two, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub] <;>
    rw [hs6] <;> field_simp [h2ne, h3ne] <;> ring_nf <;> rw [hs3] <;> ring

private lemma coupledLaplacian_W₃_mulVec_uMinus :
    coupledLaplacian W₃ *ᵥ uMinus = lamMinus • uMinus := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    norm_cast; exact sqrt6_eq
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coupledLaplacian_apply, W₃, uMinus,
      v₁, v₂, lamMinus, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one,
      Fin.val_two, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub] <;>
    rw [hs6] <;> field_simp [h2ne, h3ne] <;> ring_nf <;> rw [hs3] <;> ring

private lemma U₃_conjTranspose_mul_L_W₃_mul_U₃ :
    U₃ᴴ * coupledLaplacian W₃ * U₃ = Matrix.diagonal ![lamPlus, lamMinus] := by
  have hLU : coupledLaplacian W₃ * U₃ = U₃ * Matrix.diagonal ![lamPlus, lamMinus] := by
    ext i j; fin_cases j
    · simpa [U₃, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, mul_comm] using congrFun coupledLaplacian_W₃_mulVec_uPlus i
    · simpa [U₃, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, mul_comm] using congrFun coupledLaplacian_W₃_mulVec_uMinus i
  rw [Matrix.mul_assoc, hLU, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
    Matrix.one_mul]

private lemma coupledTrace_W₃_of_mem_stiefel {X : Matrix (Fin 3) (Fin 1) ℂ}
    (hX : X ∈ coupledStiefelSet W₃ ζ₃ 1) :
    ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = c₃⁻¹ ∧
      X = U₃ * Matrix.of (fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then α else β) ∧
      coupledTrace W₃ X = (((‖α‖ ^ 2 : ℝ) : ℂ) * lamPlus + ((‖β‖ ^ 2 : ℝ) : ℂ) * lamMinus) := by
  obtain ⟨Y, hUY⟩ := (Matrix.col_toLp_mem_range_toEuclideanLin_iff U₃_mem_stiefel X).mp fun j ↦
    range_U₃_eq_range_L ▸ (mem_coupledStiefelSet_iff.mp hX).1 j
  refine ⟨Y 0 0, Y 1 0, ?_, ?_, ?_⟩
  · have hg := congrArg Complex.re (congrFun (congrFun (mem_coupledStiefelSet_iff.mp hX).2 0) 0)
    rw [← hUY, connectionMatrix_W₃_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc U₃ᴴ U₃ Y,
      Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel, Matrix.one_mul] at hg
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, smul_eq_mul, RCLike.star_def, Complex.conj_mul', Complex.one_re] at hg
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hg
    have hne := c₃_pos.ne'; field_simp; linarith
  · exact hUY.symm.trans (congrArg (U₃ * ·) (by ext i j; fin_cases i <;> fin_cases j <;> simp))
  · rw [coupledTrace_def, ← hUY, Matrix.conjTranspose_mul,
      show Yᴴ * U₃ᴴ * coupledLaplacian W₃ * (U₃ * Y) =
        Yᴴ * (U₃ᴴ * coupledLaplacian W₃ * U₃) * Y by simp only [Matrix.mul_assoc],
      U₃_conjTranspose_mul_L_W₃_mul_U₃]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def]
    rw [show starRingEnd ℂ (Y 0 0) * lamPlus * Y 0 0 =
        (starRingEnd ℂ (Y 0 0) * Y 0 0) * lamPlus by ring,
      show starRingEnd ℂ (Y 1 0) * lamMinus * Y 1 0 =
        (starRingEnd ℂ (Y 1 0) * Y 1 0) * lamMinus by ring,
      Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow]

private lemma norm_sq_comb_lam (a b : ℝ) :
    ‖((a : ℂ) * lamPlus + (b : ℂ) * lamMinus)‖ ^ 2 =
      72 * (a + b) ^ 2 + 6 * (a - b) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [lamPlus, lamMinus, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    zero_mul, add_zero, zero_add, mul_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma mk_frame_W₃_mem {a b : ℝ} (hab : a ^ 2 + b ^ 2 = c₃⁻¹) :
    U₃ * Matrix.of (fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (a : ℂ) else (b : ℂ)) ∈
      coupledStiefelSet W₃ ζ₃ 1 := by
  let Y : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (a : ℂ) else (b : ℂ)
  change U₃ * Y ∈ coupledStiefelSet W₃ ζ₃ 1
  rw [mem_coupledStiefelSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [← range_U₃_eq_range_L]
    exact ⟨WithLp.toLp 2 (Y.col j), by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩
  · rw [connectionMatrix_W₃_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc U₃ᴴ U₃ Y,
      Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j
    simp only [Y, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, Fin.sum_univ_two, Fin.zero_eta, Fin.reduceEq, ↓reduceIte,
      RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    norm_cast
    rw [show c₃ * (a * a + b * b) = c₃ * (a ^ 2 + b ^ 2) by ring, hab, mul_inv_cancel₀ c₃_pos.ne']

private lemma U₃_conjTranspose_sectorial_mul_U₃ (θ : ℝ) :
    U₃ᴴ * sectorialHermitian W₃ θ * U₃ = (c₃ : ℂ) • subspaceCompressedPencil W₃ ζ₃ U₃ θ := by
  have hUc : U₃ᴴ * connectionMatrix W₃ ζ₃ * U₃ = (c₃ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [connectionMatrix_W₃_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel]
  rw [subspaceCompressedPencil_def, hUc, inv_sqrt_smul_one c₃_pos, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, Matrix.mul_one, smul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul,
    show c₃ * (Real.sqrt c₃)⁻¹ * (Real.sqrt c₃)⁻¹ = 1 by
      rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt c₃_pos.le, mul_inv_cancel₀ c₃_pos.ne'],
    Complex.ofReal_one, one_smul]

private lemma subspaceCompressedPencil_W₃ (θ : ℝ) :
    subspaceCompressedPencil W₃ ζ₃ U₃ θ = Matrix.diagonal
      ![((2 * ((6 + Real.sqrt 3) * Real.cos θ + (6 - Real.sqrt 3) * Real.sin θ) / c₃ : ℝ) : ℂ),
        ((2 * ((6 - Real.sqrt 3) * Real.cos θ + (6 + Real.sqrt 3) * Real.sin θ) /
          c₃ : ℝ) : ℂ)] := by
  have hULHU : U₃ᴴ * (coupledLaplacian W₃)ᴴ * U₃ =
      Matrix.diagonal ![star lamPlus, star lamMinus] := by
    have hc := congrArg Matrix.conjTranspose U₃_conjTranspose_mul_L_W₃_mul_U₃
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at hc
    rw [Matrix.mul_assoc, hc]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.conjTranspose_apply]
  have hsc := congrArg (((c₃⁻¹ : ℝ) : ℂ) • ·) (U₃_conjTranspose_sectorial_mul_U₃ θ).symm
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ c₃_pos.ne', Complex.ofReal_one,
    one_smul] at hsc
  rw [hsc, sectorialHermitian_def, Matrix.sectorialPencilHerm_def,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, U₃_conjTranspose_mul_L_W₃_mul_U₃, hULHU]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, smul_eq_mul, mul_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, lamPlus, lamMinus,
      RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] <;>
    (rw [exp_neg_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin];
      push_cast; ring_nf; rw [Complex.I_sq]; ring)

private lemma sin_lt_cos_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo 0 (Real.pi / 4)) :
    Real.sin φ < Real.cos φ := by
  rw [← Real.sin_pi_div_two_sub φ]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ.1, Real.pi_pos])
    (by linarith [hφ.1]) (by linarith [hφ.2])

private lemma cos_lt_sin_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (Real.pi / 4) (Real.pi / 2)) :
    Real.cos φ < Real.sin φ := by
  rw [← Real.sin_pi_div_two_sub φ]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ.2, Real.pi_pos])
    (by linarith [hφ.2]) (by linarith [hφ.1])

private lemma eigenvalues₀_scaledSectorialPencil_W₃ {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    (Real.sin θ ≤ Real.cos θ →
      (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ =
        2 * ((6 + Real.sqrt 3) * Real.cos θ + (6 - Real.sqrt 3) * Real.sin θ) / c₃ ∧
      (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨1, by simp⟩ =
        2 * ((6 - Real.sqrt 3) * Real.cos θ + (6 + Real.sqrt 3) * Real.sin θ) / c₃) ∧
    (Real.cos θ ≤ Real.sin θ →
      (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ =
        2 * ((6 - Real.sqrt 3) * Real.cos θ + (6 + Real.sqrt 3) * Real.sin θ) / c₃ ∧
      (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨1, by simp⟩ =
        2 * ((6 + Real.sqrt 3) * Real.cos θ + (6 - Real.sqrt 3) * Real.sin θ) / c₃) := by
  have hspec := (theorem_two_scalar_connection (n := 3) (m := 1) (by omega) (by omega)
    isCoupledWeight_W₃ posDef_connectionMatrix_W₃ connectionMatrix_W₃_eq).1
    U₃ U₃_mem_stiefel range_U₃_eq_range_L θ hθ
  have h0eq : (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ =
      (isHermitian_subspaceCompressedPencil W₃ ζ₃ U₃ θ).eigenvalues₀ ⟨0, by simp⟩ :=
    (hspec ⟨0, by omega⟩).symm
  have h1eq : (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨1, by simp⟩ =
      (isHermitian_subspaceCompressedPencil W₃ ζ₃ U₃ θ).eigenvalues₀ ⟨1, by simp⟩ :=
    (hspec ⟨1, by omega⟩).symm
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let d₀ := 2 * ((6 + Real.sqrt 3) * Real.cos θ + (6 - Real.sqrt 3) * Real.sin θ) / c₃
  let d₁ := 2 * ((6 - Real.sqrt 3) * Real.cos θ + (6 + Real.sqrt 3) * Real.sin θ) / c₃
  have hb0 : (subspaceCompressedPencil W₃ ζ₃ U₃ θ).toEuclideanLin (b 0) = (d₀ : ℂ) • b 0 := by
    ext k; fin_cases k <;>
      simp [b, d₀, subspaceCompressedPencil_W₃, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hb1 : (subspaceCompressedPencil W₃ ζ₃ U₃ θ).toEuclideanLin (b 1) = (d₁ : ℂ) • b 1 := by
    ext k; fin_cases k <;>
      simp [b, d₁, subspaceCompressedPencil_W₃, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  have hdiag : ∀ (r₁ r₂ : ℝ) (b' : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))),
      r₂ ≤ r₁ →
      (subspaceCompressedPencil W₃ ζ₃ U₃ θ).toEuclideanLin (b' 0) = (r₁ : ℂ) • b' 0 →
      (subspaceCompressedPencil W₃ ζ₃ U₃ θ).toEuclideanLin (b' 1) = (r₂ : ℂ) • b' 1 →
      (isHermitian_subspaceCompressedPencil W₃ ζ₃ U₃ θ).eigenvalues₀ ⟨0, by simp⟩ = r₁ ∧
      (isHermitian_subspaceCompressedPencil W₃ ζ₃ U₃ θ).eigenvalues₀ ⟨1, by simp⟩ = r₂ := by
    intro r₁ r₂ b' hle h0 h1
    let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then r₁ else r₂
    have hanti : Antitone μ := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact le_rfl | exact hle | exact absurd hij (by decide)
    have hEq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_subspaceCompressedPencil W₃ ζ₃ U₃ θ))
      finrank_euclideanSpace
      (b'.reindex (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv) hanti fun i ↦ by
        fin_cases i
        · rw [OrthonormalBasis.reindex_apply]; exact h0
        · rw [OrthonormalBasis.reindex_apply]; exact h1
    exact ⟨congrFun hEq ⟨0, by simp⟩, congrFun hEq ⟨1, by simp⟩⟩
  constructor
  · intro hle
    rw [h0eq, h1eq]
    exact hdiag d₀ d₁ b
      (div_le_div_of_nonneg_right (by nlinarith [sqrt_three_bounds.1]) c₃_pos.le) hb0 hb1
  · intro hle
    rw [h0eq, h1eq]
    exact hdiag d₁ d₀ (b.reindex Fin.revPerm)
      (div_le_div_of_nonneg_right (by nlinarith [sqrt_three_bounds.1]) c₃_pos.le)
      (by rw [OrthonormalBasis.reindex_apply]; exact hb1)
      (by rw [OrthonormalBasis.reindex_apply]; exact hb0)

private lemma arg_lamPlus_mem_Ioo : Complex.arg lamPlus ∈ Ioo 0 (Real.pi / 4) := by
  have hre : 0 < lamPlus.re := by simp [lamPlus]; linarith [sqrt_three_bounds.1]
  have him : 0 < lamPlus.im := by simp [lamPlus]; linarith [sqrt_three_bounds.2]
  have hlt : lamPlus.im < lamPlus.re := by simp [lamPlus]; linarith [sqrt_three_bounds.1]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ by
      linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2], ?_⟩
  rw [Complex.arg_of_re_nonneg hre.le]
  have hnorm : 0 < ‖lamPlus‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
  have htan : lamPlus.im / ‖lamPlus‖ < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, div_lt_div_iff₀ hnorm (by norm_num)]
    have hsq : (lamPlus.im * 2) ^ 2 < (Real.sqrt 2 * ‖lamPlus‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      nlinarith
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  have hlt_arcsin := Real.arcsin_lt_arcsin (by
      have : 0 ≤ lamPlus.im / ‖lamPlus‖ := div_nonneg him.le hnorm.le; linarith)
    htan (by rw [Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg 2])
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hlt_arcsin

private lemma arg_lamMinus_mem_Ioo : Complex.arg lamMinus ∈ Ioo (Real.pi / 4) (Real.pi / 2) := by
  have hre : 0 < lamMinus.re := by simp [lamMinus]; linarith [sqrt_three_bounds.2]
  have him : 0 < lamMinus.im := by simp [lamMinus]; linarith [sqrt_three_bounds.1]
  have hlt : lamMinus.re < lamMinus.im := by simp [lamMinus]; linarith [sqrt_three_bounds.1]
  refine ⟨?_, lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre.le)) fun hpi2 ↦ by
      linarith [(Complex.arg_eq_pi_div_two_iff.mp hpi2).1]⟩
  rw [Complex.arg_of_re_nonneg hre.le]
  have hnorm : 0 < ‖lamMinus‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
  have htan : Real.sin (Real.pi / 4) < lamMinus.im / ‖lamMinus‖ := by
    rw [Real.sin_pi_div_four, div_lt_div_iff₀ (by norm_num) hnorm]
    have hsq : (Real.sqrt 2 * ‖lamMinus‖) ^ 2 < (lamMinus.im * 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      nlinarith
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  have hlt_arcsin := Real.arcsin_lt_arcsin (by
      rw [Real.sin_pi_div_four]; nlinarith [Real.sqrt_nonneg 2])
    htan ((div_le_one hnorm).mpr (Complex.im_le_norm lamMinus))
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hlt_arcsin

private lemma arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have hre : (0 : ℝ) ≤ (1 + Complex.I).re := by simp
  have hnorm : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
      simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.add_im,
        Complex.one_im, Complex.I_im, zero_add]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq
  rw [Complex.arg_of_re_nonneg hre, hnorm]
  have hsin : (1 + Complex.I).im / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
    field_simp; linarith
  rw [hsin, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Counterexample to Main Theorem 2 uniqueness for PII: even for scalar positive-definite `T_ζ`
and with strict spectral gaps at every optimal angle, `problemPIISet W ζ 1` admits two orthogonal
maximizers at distinct optimal angles `θ_+ < π / 4 < θ_-`, not related by any `Q ∈ U(1)`. -/
theorem counterexample_theorem_two_pii_nonunique_with_gap :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (ζ : Fin 3 → ℝ) (c : ℝ),
      0 < c ∧
        IsCoupledWeight W ∧
        (∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
        (connectionMatrix W ζ).PosDef ∧
        ∃ X₁ ∈ problemPIISet W ζ 1, ∃ X₂ ∈ problemPIISet W ζ 1,
          X₁ᴴ * X₂ = 0 ∧
            Complex.arg (coupledTrace W X₁) < Real.pi / 4 ∧
            Real.pi / 4 < Complex.arg (coupledTrace W X₂) ∧
            (isHermitian_scaledSectorialPencil W ζ
              (Complex.arg (coupledTrace W X₁))).eigenvalues₀ ⟨1, by simp⟩ <
              (isHermitian_scaledSectorialPencil W ζ
                (Complex.arg (coupledTrace W X₁))).eigenvalues₀ ⟨0, by simp⟩ ∧
            (isHermitian_scaledSectorialPencil W ζ
              (Complex.arg (coupledTrace W X₂))).eigenvalues₀ ⟨1, by simp⟩ <
              (isHermitian_scaledSectorialPencil W ζ
                (Complex.arg (coupledTrace W X₂))).eigenvalues₀ ⟨0, by simp⟩ ∧
            ¬ ∃ Q ∈ Matrix.unitaryGroup (Fin 1) ℂ, X₂ = X₁ * Q := by
  refine ⟨W₃, ζ₃, c₃, c₃_pos, isCoupledWeight_W₃, ζ₃_mem_Ioo, connectionMatrix_W₃_eq,
    posDef_connectionMatrix_W₃, ?_⟩
  let r : ℝ := (Real.sqrt c₃)⁻¹
  have hr_sq : r ^ 2 = c₃⁻¹ := by
    dsimp [r]; rw [inv_pow, Real.sq_sqrt c₃_pos.le]
  let Y₁ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (r : ℂ) else 0
  let Y₂ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 0 else (r : ℂ)
  let X₁ : Matrix (Fin 3) (Fin 1) ℂ := U₃ * Y₁
  let X₂ : Matrix (Fin 3) (Fin 1) ℂ := U₃ * Y₂
  have hX₁_st : X₁ ∈ coupledStiefelSet W₃ ζ₃ 1 :=
    mk_frame_W₃_mem (a := r) (b := 0) (by simp [hr_sq])
  have hX₂_st : X₂ ∈ coupledStiefelSet W₃ ζ₃ 1 :=
    mk_frame_W₃_mem (a := 0) (b := r) (by simp [hr_sq])
  have htr₁ : coupledTrace W₃ X₁ = ((c₃⁻¹ : ℝ) : ℂ) * lamPlus := by
    obtain ⟨α, β, -, hX, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX₁_st
    have hY := congrArg (U₃ᴴ * ·) hX
    simp only [X₁, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
      Matrix.one_mul] at hY
    have hα : α = (r : ℂ) := by simpa [Y₁] using (congrFun (congrFun hY 0) 0).symm
    have hβ : β = 0 := by simpa [Y₁] using (congrFun (congrFun hY 1) 0).symm
    rw [htr, hα, hβ, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr_sq]; simp
  have htr₂ : coupledTrace W₃ X₂ = ((c₃⁻¹ : ℝ) : ℂ) * lamMinus := by
    obtain ⟨α, β, -, hX, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX₂_st
    have hY := congrArg (U₃ᴴ * ·) hX
    simp only [X₂, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
      Matrix.one_mul] at hY
    have hα : α = 0 := by simpa [Y₂] using (congrFun (congrFun hY 0) 0).symm
    have hβ : β = (r : ℂ) := by simpa [Y₂] using (congrFun (congrFun hY 1) 0).symm
    rw [htr, hα, hβ, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr_sq]; simp
  have hmax_sq : ∀ X ∈ coupledStiefelSet W₃ ζ₃ 1, ‖coupledTrace W₃ X‖ ^ 2 ≤ 78 * c₃⁻¹ ^ 2 := by
    intro X hX
    obtain ⟨α, β, hab, -, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX
    rw [htr, norm_sq_comb_lam, hab]
    have hdiff : (‖α‖ ^ 2 - ‖β‖ ^ 2) ^ 2 ≤ c₃⁻¹ ^ 2 := by nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖]
    nlinarith
  have hsq₁ : ‖coupledTrace W₃ X₁‖ ^ 2 = 78 * c₃⁻¹ ^ 2 := by
    rw [htr₁, show ((c₃⁻¹ : ℝ) : ℂ) * lamPlus =
        ((c₃⁻¹ : ℝ) : ℂ) * lamPlus + ((0 : ℝ) : ℂ) * lamMinus by simp, norm_sq_comb_lam]; ring
  have hsq₂ : ‖coupledTrace W₃ X₂‖ ^ 2 = 78 * c₃⁻¹ ^ 2 := by
    rw [htr₂, show ((c₃⁻¹ : ℝ) : ℂ) * lamMinus =
        ((0 : ℝ) : ℂ) * lamPlus + ((c₃⁻¹ : ℝ) : ℂ) * lamMinus by simp, norm_sq_comb_lam]; ring
  have hX₁_PII : X₁ ∈ problemPIISet W₃ ζ₃ 1 :=
    mem_problemPIISet_iff.mpr
      ⟨hX₁_st, fun X hX ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq₁ ▸ hmax_sq X hX)⟩
  have hX₂_PII : X₂ ∈ problemPIISet W₃ ζ₃ 1 :=
    mem_problemPIISet_iff.mpr
      ⟨hX₂_st, fun X hX ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq₂ ▸ hmax_sq X hX)⟩
  have harg₁ : Complex.arg (coupledTrace W₃ X₁) = Complex.arg lamPlus := by
    rw [htr₁, Complex.arg_real_mul _ (inv_pos.mpr c₃_pos)]
  have harg₂ : Complex.arg (coupledTrace W₃ X₂) = Complex.arg lamMinus := by
    rw [htr₂, Complex.arg_real_mul _ (inv_pos.mpr c₃_pos)]
  refine ⟨X₁, hX₁_PII, X₂, hX₂_PII, ?_, harg₁ ▸ arg_lamPlus_mem_Ioo.2,
    harg₂ ▸ arg_lamMinus_mem_Ioo.1, ?_, ?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b
    rw [show X₁ᴴ * X₂ = Y₁ᴴ * (U₃ᴴ * U₃) * Y₂ by simp only [X₁, X₂, Matrix.conjTranspose_mul,
        Matrix.mul_assoc], Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel, Matrix.mul_one]
    simp [Y₁, Y₂, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [harg₁]
    have hsc := sin_lt_cos_of_mem_Ioo arg_lamPlus_mem_Ioo
    have heig := (eigenvalues₀_scaledSectorialPencil_W₃
      ⟨arg_lamPlus_mem_Ioo.1.le, by linarith [arg_lamPlus_mem_Ioo.2, Real.pi_pos]⟩).1 hsc.le
    rw [heig.1, heig.2]
    exact div_lt_div_of_pos_right (by nlinarith [sqrt_three_bounds.1]) c₃_pos
  · rw [harg₂]
    have hsc := cos_lt_sin_of_mem_Ioo arg_lamMinus_mem_Ioo
    have heig := (eigenvalues₀_scaledSectorialPencil_W₃
      ⟨by linarith [arg_lamMinus_mem_Ioo.1, Real.pi_pos], arg_lamMinus_mem_Ioo.2.le⟩).2 hsc.le
    rw [heig.1, heig.2]
    exact div_lt_div_of_pos_right (by nlinarith [sqrt_three_bounds.1]) c₃_pos
  · rintro ⟨Q, -, hQ⟩
    have hmul := congrArg (U₃ᴴ * ·) hQ
    simp only [X₁, X₂, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
      Matrix.one_mul] at hmul
    have h10 := congrFun (congrFun hmul 1) 0
    simp only [Y₁, Y₂, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.reduceEq, ↓reduceIte, zero_mul] at h10
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr c₃_pos).ne') h10

/-- Counterexample to Main Theorem 2 uniqueness for PI when the spectral gap vanishes at the
optimal angle `θ₁ = π / 4`: even for scalar positive-definite `T_ζ`, `problemPISet W ζ 1` admits
two orthogonal minimizers at optimal angle `π / 4` where the two positive eigenvalues coincide,
not related by any `Q ∈ U(1)`. -/
theorem counterexample_theorem_two_pi_nonunique_without_gap :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (ζ : Fin 3 → ℝ) (c : ℝ),
      0 < c ∧
        IsCoupledWeight W ∧
        (∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
        (connectionMatrix W ζ).PosDef ∧
        ∃ X₁ ∈ problemPISet W ζ 1, ∃ X₂ ∈ problemPISet W ζ 1,
          X₁ᴴ * X₂ = 0 ∧
            Complex.arg (coupledTrace W X₁) = Real.pi / 4 ∧
            Complex.arg (coupledTrace W X₂) = Real.pi / 4 ∧
            (isHermitian_scaledSectorialPencil W ζ (Real.pi / 4)).eigenvalues₀ ⟨1, by simp⟩ =
              (isHermitian_scaledSectorialPencil W ζ (Real.pi / 4)).eigenvalues₀ ⟨0, by simp⟩ ∧
            ¬ ∃ Q ∈ Matrix.unitaryGroup (Fin 1) ℂ, X₂ = X₁ * Q := by
  refine ⟨W₃, ζ₃, c₃, c₃_pos, isCoupledWeight_W₃, ζ₃_mem_Ioo, connectionMatrix_W₃_eq,
    posDef_connectionMatrix_W₃, ?_⟩
  let r : ℝ := (Real.sqrt (2 * c₃))⁻¹
  have hr_sq : r ^ 2 = (2 * c₃)⁻¹ := by
    dsimp [r]; rw [inv_pow, Real.sq_sqrt (by linarith [c₃_pos])]
  have hsum_r : r ^ 2 + r ^ 2 = c₃⁻¹ := by rw [hr_sq]; field_simp; ring
  have hsum_neg : r ^ 2 + (-r) ^ 2 = c₃⁻¹ := by rw [neg_sq]; exact hsum_r
  let Y₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (r : ℂ)
  let Y₂ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (r : ℂ) else ((-r : ℝ) : ℂ)
  let X₁ : Matrix (Fin 3) (Fin 1) ℂ := U₃ * Y₁
  let X₂ : Matrix (Fin 3) (Fin 1) ℂ := U₃ * Y₂
  have hX₁_st : X₁ ∈ coupledStiefelSet W₃ ζ₃ 1 := by
    have h := mk_frame_W₃_mem (a := r) (b := r) hsum_r
    convert h using 2; ext i j; fin_cases i <;> simp [Y₁]
  have hX₂_st : X₂ ∈ coupledStiefelSet W₃ ζ₃ 1 := mk_frame_W₃_mem (a := r) (b := -r) hsum_neg
  have hmin_sq : ∀ X ∈ coupledStiefelSet W₃ ζ₃ 1, 72 * c₃⁻¹ ^ 2 ≤ ‖coupledTrace W₃ X‖ ^ 2 := by
    intro X hX
    obtain ⟨α, β, hab, -, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX
    rw [htr, norm_sq_comb_lam, hab]; nlinarith [sq_nonneg (‖α‖ ^ 2 - ‖β‖ ^ 2)]
  have htr₁ : coupledTrace W₃ X₁ = ((6 * c₃⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
    obtain ⟨α, β, -, hX, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX₁_st
    have hY := congrArg (U₃ᴴ * ·) hX
    simp only [X₁, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
      Matrix.one_mul] at hY
    have hα : α = (r : ℂ) := by simpa [Y₁] using (congrFun (congrFun hY 0) 0).symm
    have hβ : β = (r : ℂ) := by simpa [Y₁] using (congrFun (congrFun hY 1) 0).symm
    rw [htr, hα, hβ, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr_sq, lamPlus, lamMinus]
    push_cast; ring
  have htr₂ : coupledTrace W₃ X₂ = ((6 * c₃⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
    obtain ⟨α, β, -, hX, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX₂_st
    have hY := congrArg (U₃ᴴ * ·) hX
    simp only [X₂, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
      Matrix.one_mul] at hY
    have hα : α = (r : ℂ) := by simpa [Y₂] using (congrFun (congrFun hY 0) 0).symm
    have hβ : β = ((-r : ℝ) : ℂ) := by simpa [Y₂] using (congrFun (congrFun hY 1) 0).symm
    rw [htr, hα, hβ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, neg_sq, hr_sq, lamPlus, lamMinus]
    push_cast; ring
  have hsq_val : ‖((6 * c₃⁻¹ : ℝ) : ℂ) * (1 + Complex.I)‖ ^ 2 = 72 * c₃⁻¹ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_apply]
    simp; ring
  have hX₁_PI : X₁ ∈ problemPISet W₃ ζ₃ 1 :=
    mem_problemPISet_iff.mpr ⟨hX₁_st, fun X hX ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [htr₁, hsq_val]; exact hmin_sq X hX)⟩
  have hX₂_PI : X₂ ∈ problemPISet W₃ ζ₃ 1 :=
    mem_problemPISet_iff.mpr ⟨hX₂_st, fun X hX ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [htr₂, hsq_val]; exact hmin_sq X hX)⟩
  refine ⟨X₁, hX₁_PI, X₂, hX₂_PI, ?_, ?_, ?_, ?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b
    rw [show X₁ᴴ * X₂ = Y₁ᴴ * (U₃ᴴ * U₃) * Y₂ by simp only [X₁, X₂, Matrix.conjTranspose_mul,
        Matrix.mul_assoc], Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel, Matrix.mul_one]
    simp [Y₁, Y₂, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [htr₁, Complex.arg_real_mul _ (mul_pos (by norm_num) (inv_pos.mpr c₃_pos)), arg_one_add_I]
  · rw [htr₂, Complex.arg_real_mul _ (mul_pos (by norm_num) (inv_pos.mpr c₃_pos)), arg_one_add_I]
  · have heq_sc : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have heig := (eigenvalues₀_scaledSectorialPencil_W₃
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1 heq_sc.le
    rw [heig.1, heig.2, heq_sc]; ring
  · rintro ⟨Q, -, hQ⟩
    have hmul := congrArg (U₃ᴴ * ·) hQ
    simp only [X₁, X₂, ← Matrix.mul_assoc, Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel,
      Matrix.one_mul] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    have h10 := congrFun (congrFun hmul 1) 0
    simp only [Y₁, Y₂, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.reduceEq, ↓reduceIte] at h00 h10
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
      (by linarith [c₃_pos])).ne')
    have hQ1 : Q 0 0 = 1 := by
      apply mul_left_cancel₀ hr_ne; rw [mul_one, ← h00]
    rw [hQ1, mul_one, Complex.ofReal_neg] at h10
    have h2r : (2 : ℂ) * (r : ℂ) = 0 := by linear_combination -h10
    exact mul_ne_zero two_ne_zero hr_ne h2r

private lemma top_eigenvector_W₃_trace {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    {X : Matrix (Fin 3) (Fin 1) ℂ} (hX : X ∈ coupledStiefelSet W₃ ζ₃ 1)
    (heig : sectorialHermitian W₃ θ *ᵥ X.col 0 =
      ((isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ : ℂ) •
        (connectionMatrix W₃ ζ₃ *ᵥ X.col 0)) :
    (θ < Real.pi / 4 → coupledTrace W₃ X = ((c₃⁻¹ : ℝ) : ℂ) * lamPlus) ∧
    (Real.pi / 4 < θ → coupledTrace W₃ X = ((c₃⁻¹ : ℝ) : ℂ) * lamMinus) := by
  obtain ⟨α, β, hab, hXU, htr⟩ := coupledTrace_W₃_of_mem_stiefel hX
  let Y : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then α else β
  have hcol : X.col 0 = U₃ *ᵥ Y.col 0 := by
    ext i; simp [hXU, Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hΨ_col : U₃ᴴ *ᵥ (sectorialHermitian W₃ θ *ᵥ X.col 0) =
      (c₃ : ℂ) • (subspaceCompressedPencil W₃ ζ₃ U₃ θ *ᵥ Y.col 0) := by
    rw [hcol, mulVec_mulVec, mulVec_mulVec, U₃_conjTranspose_sectorial_mul_U₃, smul_mulVec]
  have hT_col : U₃ᴴ *ᵥ (connectionMatrix W₃ ζ₃ *ᵥ X.col 0) = (c₃ : ℂ) • Y.col 0 := by
    rw [hcol, connectionMatrix_W₃_eq, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec,
      Matrix.mem_stiefelSet_iff.mp U₃_mem_stiefel, one_mulVec]
  have heig_sub : subspaceCompressedPencil W₃ ζ₃ U₃ θ *ᵥ Y.col 0 =
      ((isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ : ℂ) • Y.col 0 := by
    have h1 := congrArg (U₃ᴴ *ᵥ ·) heig
    rw [hΨ_col, mulVec_smul, hT_col, smul_comm] at h1
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr c₃_pos.ne') h1
  let μp : ℝ := 2 * ((6 + Real.sqrt 3) * Real.cos θ + (6 - Real.sqrt 3) * Real.sin θ) / c₃
  let μm : ℝ := 2 * ((6 - Real.sqrt 3) * Real.cos θ + (6 + Real.sqrt 3) * Real.sin θ) / c₃
  constructor
  · intro hlt
    have hsc := sin_lt_cos_of_mem_Ioo ⟨hθ.1, hlt⟩
    have hμlt : μm < μp := div_lt_div_of_pos_right (by nlinarith [sqrt_three_bounds.1]) c₃_pos
    have htop : (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ = μp :=
      ((eigenvalues₀_scaledSectorialPencil_W₃ (Ioo_subset_Icc_self hθ)).1 hsc.le).1
    have hrow1 := congrFun heig_sub 1
    rw [htop, subspaceCompressedPencil_W₃] at hrow1
    simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, zero_mul, zero_add, Matrix.cons_val_one] at hrow1
    have hβ0 : β = 0 := by
      by_contra hβ
      exact hμlt.ne (Complex.ofReal_injective (mul_right_cancel₀ hβ hrow1))
    rw [hβ0, norm_zero, zero_pow two_ne_zero, add_zero] at hab
    rw [htr, hβ0, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul, add_zero, hab]
  · intro hgt
    have hsc := cos_lt_sin_of_mem_Ioo ⟨hgt, hθ.2⟩
    have hμlt : μp < μm := div_lt_div_of_pos_right (by nlinarith [sqrt_three_bounds.1]) c₃_pos
    have htop : (isHermitian_scaledSectorialPencil W₃ ζ₃ θ).eigenvalues₀ ⟨0, by simp⟩ = μm :=
      ((eigenvalues₀_scaledSectorialPencil_W₃ (Ioo_subset_Icc_self hθ)).2 hsc.le).1
    have hrow0 := congrFun heig_sub 0
    rw [htop, subspaceCompressedPencil_W₃] at hrow0
    simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, Matrix.cons_val_zero] at hrow0
    have hα0 : α = 0 := by
      by_contra hα
      exact hμlt.ne (Complex.ofReal_injective (mul_right_cancel₀ hα hrow0))
    rw [hα0, norm_zero, zero_pow two_ne_zero, zero_add] at hab
    rw [htr, hα0, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul, zero_add, hab]

/-- Counterexample to Lemma 2 (`Kukushkin.tex:467–511`; analyticity of the ordered eigenvector
branch `E₂` and uniqueness of the fixed-point Eq. (9)): on `(W₃, ζ₃)` with scalar
positive-definite `T_ζ`, EVERY matrix-valued selection `E₂ : ℝ → Matrix (Fin 3) (Fin 1) ℂ` of a
`T_ζ`-unit top generalized eigenvector of `(Ψ(θ), T_ζ)` is discontinuous at `π / 4` (hence not
real-analytic on `ℝ`) and admits two distinct fixed points of `arg(ψ(E₂(θ))) = θ` in the argument
interval `Complex.arg '' coupledNumericalRange W₃ ζ₃ 1`. -/
theorem counterexample_lemma_two_ordered_discontinuous_and_two_fixed_points :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (ζ : Fin 3 → ℝ) (c : ℝ),
      0 < c ∧
        IsCoupledWeight W ∧
        (∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        connectionMatrix W ζ = (c : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
        (connectionMatrix W ζ).PosDef ∧
        ∀ E₂ : ℝ → Matrix (Fin 3) (Fin 1) ℂ,
          (∀ θ ∈ Ioo 0 (Real.pi / 2), E₂ θ ∈ coupledStiefelSet W ζ 1 ∧
            sectorialHermitian W θ *ᵥ (E₂ θ).col 0 =
              ((isHermitian_scaledSectorialPencil W ζ θ).eigenvalues₀ ⟨0, by simp⟩ : ℂ) •
                (connectionMatrix W ζ *ᵥ (E₂ θ).col 0)) →
          ¬ ContinuousAt E₂ (Real.pi / 4) ∧
            ∃ θ₁ ∈ Complex.arg '' coupledNumericalRange W ζ 1,
              ∃ θ₂ ∈ Complex.arg '' coupledNumericalRange W ζ 1,
                θ₁ ≠ θ₂ ∧
                  Complex.arg (coupledTrace W (E₂ θ₁)) = θ₁ ∧
                  Complex.arg (coupledTrace W (E₂ θ₂)) = θ₂ := by
  refine ⟨W₃, ζ₃, c₃, c₃_pos, isCoupledWeight_W₃, ζ₃_mem_Ioo, connectionMatrix_W₃_eq,
    posDef_connectionMatrix_W₃, fun E₂ hE₂ ↦ ?_⟩
  have htr_lt : ∀ θ ∈ Ioo 0 (Real.pi / 4), coupledTrace W₃ (E₂ θ) = ((c₃⁻¹ : ℝ) : ℂ) * lamPlus :=
    fun θ hθ ↦ (top_eigenvector_W₃_trace ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      (hE₂ θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩).1
      (hE₂ θ ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩).2).1 hθ.2
  have htr_gt : ∀ θ ∈ Ioo (Real.pi / 4) (Real.pi / 2),
      coupledTrace W₃ (E₂ θ) = ((c₃⁻¹ : ℝ) : ℂ) * lamMinus := fun θ hθ ↦
    (top_eigenvector_W₃_trace ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      (hE₂ θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).1
      (hE₂ θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).2).2 hθ.1
  constructor
  · intro hcont
    have htr_cont : ContinuousAt (fun θ ↦ coupledTrace W₃ (E₂ θ)) (Real.pi / 4) := by
      have hc : Continuous (fun X : Matrix (Fin 3) (Fin 1) ℂ ↦ coupledTrace W₃ X) := by
        simp_rw [coupledTrace_def]
        exact (((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
          continuous_id).matrix_trace)
      exact hc.continuousAt.comp hcont
    have hL : Tendsto (fun θ ↦ coupledTrace W₃ (E₂ θ)) (𝓝[<] (Real.pi / 4))
        (𝓝 (((c₃⁻¹ : ℝ) : ℂ) * lamPlus)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by linarith [Real.pi_pos])]
          with θ hθ
        exact (htr_lt θ hθ).symm
    have hR : Tendsto (fun θ ↦ coupledTrace W₃ (E₂ θ)) (𝓝[>] (Real.pi / 4))
        (𝓝 (((c₃⁻¹ : ℝ) : ℂ) * lamMinus)) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsGT (show Real.pi / 4 < Real.pi / 2 by linarith [Real.pi_pos])]
          with θ hθ
        exact (htr_gt θ hθ).symm
    have h1 := tendsto_nhds_unique (htr_cont.tendsto.mono_left nhdsWithin_le_nhds) hL
    have h2 := tendsto_nhds_unique (htr_cont.tendsto.mono_left nhdsWithin_le_nhds) hR
    have heq := congrArg Complex.re (h1.symm.trans h2)
    have hdisj : 6 + Real.sqrt 3 = 6 - Real.sqrt 3 ∨ c₃ = 0 := by
      simpa [lamPlus, lamMinus] using heq
    rcases hdisj with h | h
    · linarith [sqrt_three_bounds.1]
    · exact c₃_pos.ne' h
  · let θ₁ : ℝ := Complex.arg lamPlus
    let θ₂ : ℝ := Complex.arg lamMinus
    have harg₁ : Complex.arg (coupledTrace W₃ (E₂ θ₁)) = θ₁ := by
      rw [htr_lt θ₁ arg_lamPlus_mem_Ioo, Complex.arg_real_mul _ (inv_pos.mpr c₃_pos)]
    have harg₂ : Complex.arg (coupledTrace W₃ (E₂ θ₂)) = θ₂ := by
      rw [htr_gt θ₂ arg_lamMinus_mem_Ioo, Complex.arg_real_mul _ (inv_pos.mpr c₃_pos)]
    refine ⟨θ₁, ⟨coupledTrace W₃ (E₂ θ₁), mem_coupledNumericalRange_iff.mpr
        ⟨E₂ θ₁, (hE₂ θ₁ ⟨arg_lamPlus_mem_Ioo.1,
          by linarith [arg_lamPlus_mem_Ioo.2, Real.pi_pos]⟩).1, rfl⟩, harg₁⟩,
      θ₂, ⟨coupledTrace W₃ (E₂ θ₂), mem_coupledNumericalRange_iff.mpr
        ⟨E₂ θ₂, (hE₂ θ₂ ⟨by linarith [arg_lamMinus_mem_Ioo.1, Real.pi_pos],
          arg_lamMinus_mem_Ioo.2⟩).1, rfl⟩, harg₂⟩,
      by linarith [arg_lamPlus_mem_Ioo.2, arg_lamMinus_mem_Ioo.1], harg₁, harg₂⟩

end CounterexampleCrossingAndNonUniqueness

end Papers.arxiv_2608_16968

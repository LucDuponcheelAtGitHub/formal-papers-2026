module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Data.Fintype.Fiber

/-!
# Core Definitions for Universal Vector Quantization

This module formalizes the geometric, spectral, and information-theoretic objects of
Alina Harbuzova, Or Ordentlich, and Yury Polyanskiy, *"Price of metric universality in vector
quantization is at most 0.11 bit"*, `arXiv:2602.05790v2`, under standard Lean axioms:

* Quadratic Mahalanobis distortion `quadDistortion` ($d_{\Sigma_X}(W, \widehat{W})$), matrix
  $\Sigma$-seminorm `matrixSigmaSeminorm` ($\|A\|_\Sigma$), and expected codebook distortion
  `codebookDistortion` ($D(\mathbf{C}, \Sigma_X)$) under $W \sim \mathcal{N}(0, I_n)$.
* Oracle, deterministic universal, and shared-randomness universal quantization schemes
  (`OracleQuantizer`, `UniversalQuantizer`, `SharedUniversalQuantizer`).
* Canonical Hermitian eigenvalue vector `symmSpectrum` and admissibility condition
  `IsAdmissibleWSigma`, stated using the canonical $\ell_\infty$ Pi norm
  `‖Uᵀ *ᵥ W.ofLp‖` on `Fin n → ℝ`.
* Parametric waterfilling and random-coding rate-distortion curves (`wfDistortionParam`,
  `wfRateParam`, `rcDistortionVecParam`, `rcDistortionParam`, `rcRateParam`).

## Main declarations

* `Papers.arxiv_2602_05790.quadDistortion`
* `Papers.arxiv_2602_05790.matrixSigmaSeminorm`
* `Papers.arxiv_2602_05790.codebookMinDistortion`
* `Papers.arxiv_2602_05790.codebookDistortion`
* `Papers.arxiv_2602_05790.OracleQuantizer`
* `Papers.arxiv_2602_05790.UniversalQuantizer`
* `Papers.arxiv_2602_05790.SharedUniversalQuantizer`
* `Papers.arxiv_2602_05790.symmSpectrum`
* `Papers.arxiv_2602_05790.IsAdmissibleWSigma`
* `Papers.arxiv_2602_05790.wfDistortionParam`
* `Papers.arxiv_2602_05790.wfRateParam`
* `Papers.arxiv_2602_05790.rcDistortionVecParam`
* `Papers.arxiv_2602_05790.rcDistortionParam`
* `Papers.arxiv_2602_05790.rcRateParam`

## Source correspondence

* `intro.tex`.
* `prelim.tex`.
* `random_coding_general.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal Matrix.Norms.L2Operator

/-! ### Quadratic Distortion and Matrix Seminorm -/

/-- Weighted quadratic distortion $d_{\Sigma_X}(w, c) = (w - c)^\top \Sigma_X (w - c)$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadDistortion {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪w - c, Matrix.toEuclideanLin SigmaX (w - c)⟫

theorem quadDistortion_def {n : ℕ} :
    quadDistortion (n := n) =
      fun SigmaX w c ↦ ⟪w - c, Matrix.toEuclideanLin SigmaX (w - c)⟫ := by
  rfl

theorem quadDistortion_apply {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX w c = ⟪w - c, Matrix.toEuclideanLin SigmaX (w - c)⟫ := by
  rfl

@[simp]
theorem quadDistortion_self {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX w w = 0 := by
  simp [quadDistortion]

@[simp]
theorem quadDistortion_zero_matrix {n : ℕ} (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion (0 : Matrix (Fin n) (Fin n) ℝ) w c = 0 := by
  simp [quadDistortion]

theorem quadDistortion_comm {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX w c = quadDistortion SigmaX c w := by
  have hsub : c - w = -(w - c) := by abel
  rw [quadDistortion_apply, quadDistortion_apply, hsub, map_neg, inner_neg_left, inner_neg_right,
    neg_neg]

theorem quadDistortion_smul_matrix {n : ℕ} (a : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion (a • SigmaX) w c = a * quadDistortion SigmaX w c := by
  simp [quadDistortion, map_smul, inner_smul_right]

theorem quadDistortion_smul_vectors {n : ℕ} (a : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX (a • w) (a • c) = a ^ 2 * quadDistortion SigmaX w c := by
  rw [quadDistortion_apply, quadDistortion_apply, ← smul_sub, map_smul, inner_smul_left,
    inner_smul_right]
  simp [sq, mul_assoc]

theorem quadDistortion_eq_dotProduct {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX w c = dotProduct (w.ofLp - c.ofLp) (SigmaX *ᵥ (w.ofLp - c.ofLp)) := by
  rw [quadDistortion_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

theorem quadDistortion_nonneg {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (w c : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadDistortion SigmaX w c := by
  rw [quadDistortion_eq_dotProduct]
  simpa using hSigma.dotProduct_mulVec_nonneg (w.ofLp - c.ofLp)

/-- Second-order activation identity $\mathbb{E}_X[(w^\top X - \hat{w}^\top X)^2] =
d_{\Sigma_X}(w, \hat{w})$ when $\Sigma_X = \mathbb{E}[X X^\top]$. -/
theorem integral_inner_sub_sq_eq_quadDistortion {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : Ω → EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (hInt : ∀ i j : Fin n, Integrable (fun ω ↦ (X ω).ofLp i * (X ω).ofLp j) P)
    (hCov : ∀ i j : Fin n, (∫ ω, (X ω).ofLp i * (X ω).ofLp j ∂P) = SigmaX i j)
    (w c : EuclideanSpace ℝ (Fin n)) :
    (∫ ω, (⟪w, X ω⟫ - ⟪c, X ω⟫) ^ 2 ∂P) = quadDistortion SigmaX w c := by
  have hsum_int : ∀ (s : Finset (Fin n)) (f : Fin n → Ω → ℝ),
      (∀ i ∈ s, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
        (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  have hfun : (fun ω ↦ (⟪w, X ω⟫ - ⟪c, X ω⟫) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        (w.ofLp i - c.ofLp i) * (w.ofLp j - c.ofLp j) * ((X ω).ofLp i * (X ω).ofLp j) := by
    ext ω
    rw [← inner_sub_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hinner_int : ∀ i : Fin n, Integrable (fun ω ↦ ∑ j : Fin n,
      (w.ofLp i - c.ofLp i) * (w.ofLp j - c.ofLp j) * ((X ω).ofLp i * (X ω).ofLp j)) P :=
    fun i ↦ (hsum_int Finset.univ _ fun j _ ↦ (hInt i j).const_mul _).1
  rw [hfun, (hsum_int Finset.univ _ fun i _ ↦ hinner_int i).2]
  simp_rw [quadDistortion_eq_dotProduct, dotProduct, mulVec, dotProduct, Pi.sub_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hsum_int Finset.univ _ fun j _ ↦ (hInt i j).const_mul _).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hCov i j]
  ring

/-- Orthogonal diagonalization identity
$d_{U \Lambda U^\top}(w, c) = \sum_{i=1}^n \lambda_i ((U^\top w)_i - (U^\top c)_i)^2$. -/
theorem quadDistortion_orthogonal_diagonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion (U * Matrix.diagonal lam * Uᵀ) w c =
      ∑ i : Fin n, lam i * ((Uᵀ *ᵥ w.ofLp) i - (Uᵀ *ᵥ c.ofLp) i) ^ 2 := by
  rw [quadDistortion_eq_dotProduct]
  have hv : Uᵀ *ᵥ (w.ofLp - c.ofLp) = Uᵀ *ᵥ w.ofLp - Uᵀ *ᵥ c.ofLp :=
    mulVec_sub Uᵀ w.ofLp c.ofLp
  calc
    dotProduct (w.ofLp - c.ofLp) ((U * Matrix.diagonal lam * Uᵀ) *ᵥ (w.ofLp - c.ofLp))
      = dotProduct (w.ofLp - c.ofLp)
          (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ (w.ofLp - c.ofLp)))) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec]
    _ = dotProduct (Uᵀ *ᵥ (w.ofLp - c.ofLp))
          (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ (w.ofLp - c.ofLp))) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = ∑ i : Fin n, lam i * ((Uᵀ *ᵥ w.ofLp) i - (Uᵀ *ᵥ c.ofLp) i) ^ 2 := by
          rw [hv]
          simp only [dotProduct, mulVec_diagonal, Pi.sub_apply, sq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- Triangle inequality $\sqrt{d_{\Sigma_X}(w, c_2)} \le \sqrt{d_{\Sigma_X}(w, c_1)} +
\sqrt{d_{\Sigma_X}(c_1, c_2)}$ for positive semidefinite $\Sigma_X$. -/
theorem sqrt_quadDistortion_triangle {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (w c₁ c₂ : EuclideanSpace ℝ (Fin n)) :
    √(quadDistortion SigmaX w c₂) ≤
      √(quadDistortion SigmaX w c₁) + √(quadDistortion SigmaX c₁ c₂) := by
  have h1 : 0 ≤ quadDistortion SigmaX w c₁ := quadDistortion_nonneg hSigma w c₁
  have h2 : 0 ≤ quadDistortion SigmaX c₁ c₂ := quadDistortion_nonneg hSigma c₁ c₂
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪x, Matrix.toEuclideanLin SigmaX y⟫ = ⟪y, Matrix.toEuclideanLin SigmaX x⟫ := by
    intro x y
    have hH := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSigma.isHermitian) x y
    simpa [real_inner_comm] using hH.symm
  have hcs_gen : ∀ u v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪u, Matrix.toEuclideanLin SigmaX u⟫ →
      0 ≤ ⟪v, Matrix.toEuclideanLin SigmaX v⟫ →
      (∀ t : ℝ, 0 ≤ ⟪t • u - v, Matrix.toEuclideanLin SigmaX (t • u - v)⟫) →
      ⟪u, Matrix.toEuclideanLin SigmaX v⟫ ≤
        √⟪u, Matrix.toEuclideanLin SigmaX u⟫ * √⟪v, Matrix.toEuclideanLin SigmaX v⟫ := by
    intro u v hu hv hq0
    by_contra! hlt
    set B := ⟪u, Matrix.toEuclideanLin SigmaX v⟫
    set A := ⟪u, Matrix.toEuclideanLin SigmaX u⟫
    set C := ⟪v, Matrix.toEuclideanLin SigmaX v⟫
    have hnn : 0 ≤ √A * √C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hpos : 0 < B := lt_of_le_of_lt hnn hlt
    have hsq : A * C < B ^ 2 := by
      have hmul := mul_lt_mul' hlt.le hlt hnn hpos
      rwa [mul_mul_mul_comm, Real.mul_self_sqrt hu, Real.mul_self_sqrt hv, ← sq] at hmul
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
      intro t
      calc
        0 ≤ ⟪t • u - v, Matrix.toEuclideanLin SigmaX (t • u - v)⟫ := hq0 t
        _ = t ^ 2 * A - 2 * t * B + C := by
              rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
                inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
              simp only [starRingEnd_apply, star_trivial, A, B, C]
              rw [hsymm v u]
              ring
    by_cases hA : A = 0
    · have hq := hquad (C / (2 * B) + 1)
      rw [hA] at hq
      have hcalc : (C / (2 * B) + 1) ^ 2 * 0 - 2 * (C / (2 * B) + 1) * B + C = -2 * B := by
        field_simp [hpos.ne']
        ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hu (Ne.symm hA)
      have hq := hquad (B / A)
      have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp
        ring
      rw [hcalc, div_nonneg_iff] at hq
      rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hcs : ⟪w - c₁, Matrix.toEuclideanLin SigmaX (c₁ - c₂)⟫ ≤
      √(quadDistortion SigmaX w c₁) * √(quadDistortion SigmaX c₁ c₂) :=
    hcs_gen (w - c₁) (c₁ - c₂) h1 h2 fun t ↦ by
      simpa [quadDistortion] using quadDistortion_nonneg hSigma (t • (w - c₁)) (c₁ - c₂)
  have hdecomp : w - c₂ = (w - c₁) + (c₁ - c₂) := by abel
  have hexp : quadDistortion SigmaX w c₂ =
      quadDistortion SigmaX w c₁ + 2 * ⟪w - c₁, Matrix.toEuclideanLin SigmaX (c₁ - c₂)⟫ +
        quadDistortion SigmaX c₁ c₂ := by
    rw [quadDistortion_apply, hdecomp, map_add, inner_add_left, inner_add_right, inner_add_right,
      hsymm (c₁ - c₂) (w - c₁)]
    simp only [quadDistortion_apply]
    ring
  calc
    quadDistortion SigmaX w c₂
      ≤ quadDistortion SigmaX w c₁ +
          2 * (√(quadDistortion SigmaX w c₁) * √(quadDistortion SigmaX c₁ c₂)) +
          quadDistortion SigmaX c₁ c₂ := by linarith
    _ = (√(quadDistortion SigmaX w c₁) + √(quadDistortion SigmaX c₁ c₂)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
          ring

/-- Matrix $\Sigma$-seminorm $\|A\|_\Sigma = \sqrt{\mathrm{tr}(A^\top \Sigma A)}$
(`prelim.tex`, Section A). -/
noncomputable def matrixSigmaSeminorm {n a : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin a) ℝ) : ℝ :=
  √(Matrix.trace (Aᵀ * SigmaX * A))

theorem matrixSigmaSeminorm_def {n a : ℕ} :
    matrixSigmaSeminorm (n := n) (a := a) =
      fun SigmaX A ↦ √(Matrix.trace (Aᵀ * SigmaX * A)) := by
  rfl

@[simp]
theorem matrixSigmaSeminorm_apply {n a : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin a) ℝ) :
    matrixSigmaSeminorm SigmaX A = √(Matrix.trace (Aᵀ * SigmaX * A)) := by
  rfl

/-! ### Codebooks and Quantization Schemes -/

/-- Minimum distortion $\min_{c \in \mathbf{C}} d_{\Sigma_X}(w, c)$ achieved by a finite codebook
`C` at input `w` (returning `0` when `C` is empty). -/
noncomputable def codebookMinDistortion {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hC : C.Nonempty then C.inf' hC (fun c ↦ quadDistortion SigmaX w c) else 0

theorem codebookMinDistortion_def {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    codebookMinDistortion C SigmaX w =
      if hC : C.Nonempty then C.inf' hC (fun c ↦ quadDistortion SigmaX w c) else 0 := by
  rfl

@[simp]
theorem codebookMinDistortion_of_nonempty {n : ℕ} {C : Finset (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nonempty) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    codebookMinDistortion C SigmaX w = C.inf' hC (fun c ↦ quadDistortion SigmaX w c) := by
  simp [codebookMinDistortion, hC]

theorem codebookMinDistortion_le_of_mem {n : ℕ} {C : Finset (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ C) (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    codebookMinDistortion C SigmaX w ≤ quadDistortion SigmaX w c := by
  rw [codebookMinDistortion_of_nonempty ⟨c, hc⟩]
  exact Finset.inf'_le _ hc

theorem codebookMinDistortion_nonneg {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ codebookMinDistortion C SigmaX w := by
  by_cases hC : C.Nonempty
  · rw [codebookMinDistortion_of_nonempty hC, Finset.le_inf'_iff]
    intro c _
    exact quadDistortion_nonneg hSigma w c
  · simp [codebookMinDistortion, hC]

/-- Per-coordinate expected distortion
$D(\mathbf{C}, \Sigma_X) = \frac{1}{n} \mathbb{E}_{W \sim \mathcal{N}(0, I_n)}
[\min_{c \in \mathbf{C}} d_{\Sigma_X}(W, c)]$. -/
noncomputable def codebookDistortion {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∫ w, codebookMinDistortion C SigmaX w ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))

theorem codebookDistortion_def {n : ℕ} :
    codebookDistortion (n := n) =
      fun C SigmaX ↦ (1 / (n : ℝ)) *
        ∫ w, codebookMinDistortion C SigmaX w ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rfl

@[simp]
theorem codebookDistortion_apply {n : ℕ} (C : Finset (EuclideanSpace ℝ (Fin n)))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    codebookDistortion C SigmaX =
      (1 / (n : ℝ)) *
        ∫ w, codebookMinDistortion C SigmaX w ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- An oracle $(n, M)$ quantization scheme (`intro.tex`, lines 120–122) where both encoder and
decoder may depend on a fixed $\Sigma_X$ and communicate an index in `Fin M`. -/
structure OracleQuantizer (n M : ℕ) where
  /-- Measurable encoder mapping $w \in \mathbb{R}^n$ to a message index in `Fin M`. -/
  enc : EuclideanSpace ℝ (Fin n) → Fin M
  /-- Decoder mapping a message index in `Fin M` to a reconstruction vector in $\mathbb{R}^n$. -/
  dec : Fin M → EuclideanSpace ℝ (Fin n)
  /-- Borel measurability of the encoder. -/
  measurable_enc : Measurable enc

/-- Reconstruction $\widehat{W} = g(f(W))$ of an `OracleQuantizer`. -/
def OracleQuantizer.reconstruct {n M : ℕ} (Q : OracleQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Q.dec (Q.enc w)

@[simp]
theorem OracleQuantizer.reconstruct_apply {n M : ℕ} (Q : OracleQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) :
    Q.reconstruct w = Q.dec (Q.enc w) := by
  rfl

/-- Codebook $\mathbf{C} = \mathrm{im}\,g$ of an `OracleQuantizer`. -/
noncomputable def OracleQuantizer.codebook {n M : ℕ} (Q : OracleQuantizer n M) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical exact Finset.univ.image Q.dec

/-- A deterministic universal ($\Sigma_X$-oblivious decoder) $(n, M)$ quantization scheme, where
the encoder receives $(W, \Sigma_X)$ and the decoder
receives only the message index in `Fin M`. -/
structure UniversalQuantizer (n M : ℕ) where
  /-- Encoder taking $(W, \Sigma_X)$ to an index in `Fin M`. -/
  enc : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → Fin M
  /-- $\Sigma_X$-oblivious decoder mapping `Fin M` to $\mathbb{R}^n$. -/
  dec : Fin M → EuclideanSpace ℝ (Fin n)
  /-- Borel measurability of `w ↦ enc w SigmaX` for every $\Sigma_X$. -/
  measurable_enc : ∀ SigmaX, Measurable (fun w ↦ enc w SigmaX)

/-- Reconstruction $\widehat{W}(\Sigma_X) = g(f(W, \Sigma_X))$ of a `UniversalQuantizer`. -/
def UniversalQuantizer.reconstruct {n M : ℕ} (Q : UniversalQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Q.dec (Q.enc w SigmaX)

@[simp]
theorem UniversalQuantizer.reconstruct_apply {n M : ℕ} (Q : UniversalQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Q.reconstruct w SigmaX = Q.dec (Q.enc w SigmaX) := by
  rfl

/-- Codebook $\mathbf{C} = \mathrm{im}\,g$ of a `UniversalQuantizer`, independent of $\Sigma_X$. -/
noncomputable def UniversalQuantizer.codebook {n M : ℕ} (Q : UniversalQuantizer n M) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical exact Finset.univ.image Q.dec

theorem UniversalQuantizer.mem_codebook_iff {n M : ℕ} (Q : UniversalQuantizer n M)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ Q.codebook ↔ ∃ m : Fin M, Q.dec m = x := by
  classical
  simp [UniversalQuantizer.codebook]

theorem UniversalQuantizer.dec_mem_codebook {n M : ℕ} (Q : UniversalQuantizer n M)
    (m : Fin M) :
    Q.dec m ∈ Q.codebook :=
  (Q.mem_codebook_iff _).mpr ⟨m, rfl⟩

theorem UniversalQuantizer.reconstruct_mem_codebook {n M : ℕ} (Q : UniversalQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Q.reconstruct w SigmaX ∈ Q.codebook :=
  Q.dec_mem_codebook _

theorem UniversalQuantizer.codebook_nonempty_of_pos {n M : ℕ} (Q : UniversalQuantizer n M)
    (hM : 0 < M) :
    Q.codebook.Nonempty :=
  ⟨Q.dec ⟨0, hM⟩, Q.dec_mem_codebook ⟨0, hM⟩⟩

theorem UniversalQuantizer.card_codebook_le {n M : ℕ} (Q : UniversalQuantizer n M) :
    Q.codebook.card ≤ M := by
  classical
  simpa [UniversalQuantizer.codebook] using
    (Finset.card_image_le (s := Finset.univ) (f := Q.dec))

/-- A shared-randomness universal $(n, M)$ quantization scheme using shared seed $S \in [0, 1]$
while
keeping the decoder oblivious to $\Sigma_X$. -/
structure SharedUniversalQuantizer (n M : ℕ) where
  /-- Encoder $f : \mathbb{R}^n \times \mathbb{R}^{n \times n} \times \mathbb{R} \to
  \mathrm{Fin}\,M$. -/
  enc : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ → Fin M
  /-- $\Sigma_X$-oblivious decoder $g : \mathrm{Fin}\,M \times \mathbb{R} \to \mathbb{R}^n$. -/
  dec : Fin M → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Joint Borel measurability of `(w, s) ↦ enc w SigmaX s` for each fixed $\Sigma_X$. -/
  measurable_enc : ∀ SigmaX, Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ enc p.1 SigmaX p.2)
  /-- Borel measurability of `s ↦ dec m s` for each message index `m`. -/
  measurable_dec : ∀ m, Measurable (dec m)

/-- Reconstruction $\widehat{W}(\Sigma_X, s) = g(f(W, \Sigma_X, s), s)$ of a
`SharedUniversalQuantizer`. -/
def SharedUniversalQuantizer.reconstruct {n M : ℕ} (Q : SharedUniversalQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Q.dec (Q.enc w SigmaX s) s

@[simp]
theorem SharedUniversalQuantizer.reconstruct_apply {n M : ℕ} (Q : SharedUniversalQuantizer n M)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Q.reconstruct w SigmaX s = Q.dec (Q.enc w SigmaX s) s := by
  rfl

/-- Fixing a seed $s \in [0, 1]$ specializes a `SharedUniversalQuantizer` to a deterministic
`UniversalQuantizer`. -/
def SharedUniversalQuantizer.fixSeed {n M : ℕ} (Q : SharedUniversalQuantizer n M) (s : ℝ) :
    UniversalQuantizer n M where
  enc w SigmaX := Q.enc w SigmaX s
  dec m := Q.dec m s
  measurable_enc SigmaX :=
    (Q.measurable_enc SigmaX).comp (Measurable.prodMk measurable_id measurable_const)

@[simp]
theorem SharedUniversalQuantizer.fixSeed_enc {n M : ℕ}
    (Q : SharedUniversalQuantizer n M) (s : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    (Q.fixSeed s).enc w SigmaX = Q.enc w SigmaX s := by
  rfl

@[simp]
theorem SharedUniversalQuantizer.fixSeed_dec {n M : ℕ}
    (Q : SharedUniversalQuantizer n M) (s : ℝ) (m : Fin M) :
    (Q.fixSeed s).dec m = Q.dec m s := by
  rfl

theorem SharedUniversalQuantizer.reconstruct_fixSeed {n M : ℕ}
    (Q : SharedUniversalQuantizer n M) (s : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    (Q.fixSeed s).reconstruct w SigmaX = Q.reconstruct w SigmaX s := by
  rfl

/-! ### Canonical Spectrum and Admissibility -/

/-- Canonical eigenvalue vector $\mathrm{spec}(\Sigma_X) \in \mathbb{R}^n$ of a symmetric matrix
$\Sigma_X$ (sorted via `Matrix.IsHermitian.eigenvalues`, and `0` if non-symmetric). -/
noncomputable def symmSpectrum {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  if h : SigmaX.IsHermitian then h.eigenvalues else 0

theorem symmSpectrum_def {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    symmSpectrum SigmaX = if h : SigmaX.IsHermitian then h.eigenvalues else 0 := by
  rfl

theorem symmSpectrum_of_isHermitian {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.IsHermitian) :
    symmSpectrum SigmaX = hSigma.eigenvalues := by
  exact dite_eq_left_of_eq_true (eq_true hSigma)

@[simp]
theorem symmSpectrum_zero {n : ℕ} :
    symmSpectrum (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [symmSpectrum_of_isHermitian Matrix.isHermitian_zero]
  exact (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).mpr rfl

theorem symmSpectrum_nonneg {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (i : Fin n) :
    0 ≤ symmSpectrum SigmaX i := by
  rw [symmSpectrum_of_isHermitian hSigma.isHermitian]
  exact hSigma.eigenvalues_nonneg i

theorem sum_symmSpectrum_eq_trace {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.IsHermitian) :
    ∑ i : Fin n, symmSpectrum SigmaX i = SigmaX.trace := by
  rw [symmSpectrum_of_isHermitian hSigma]
  simpa using hSigma.trace_eq_sum_eigenvalues.symm

/-- Orthogonal spectral decomposition $\Sigma_X = U \mathrm{diag}(\mathrm{spec}(\Sigma_X)) U^\top$
for any symmetric matrix $\Sigma_X$. -/
theorem exists_orthogonal_diagonal_symmSpectrum {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.IsHermitian) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      SigmaX = U * Matrix.diagonal (symmSpectrum SigmaX) * Uᵀ := by
  refine ⟨(hSigma.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), hSigma.eigenvectorUnitary.2, ?_⟩
  rw [symmSpectrum_of_isHermitian hSigma]
  have hspec := hSigma.spectral_theorem
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

/-- If $\Sigma_X = U \mathrm{diag}(\lambda) U^\top$ with $U \in \mathcal{O}_n$, then
`symmSpectrum SigmaX` is a permutation of $\lambda$. -/
theorem exists_perm_symmSpectrum_orthogonal_diagonal {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
      symmSpectrum (U * Matrix.diagonal lam * Uᵀ) i = lam (σ i) := by
  have hD : (Matrix.diagonal lam).IsHermitian := Matrix.isHermitian_diagonal lam
  have hSigma : (U * Matrix.diagonal lam * Uᵀ).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.mul_assoc]
  have hU_mul : Uᵀ * U = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hchar : (U * Matrix.diagonal lam * Uᵀ).charpoly = (Matrix.diagonal lam).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  have heig : hSigma.eigenvalues = hD.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hSigma hD).mpr hchar
  have hroots : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map lam Finset.univ.val := by
    have h1 := hD.roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · simpa [Function.comp_def] using h1.symm
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots' : Multiset.map hSigma.eigenvalues Finset.univ.val =
      Multiset.map lam Finset.univ.val := by
    rw [heig]
    exact hroots
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq hroots'
  exact ⟨σ, fun i ↦ by
    rw [symmSpectrum_of_isHermitian hSigma]
    simpa [Function.comp_apply] using (congr_fun hσ i).symm⟩

/-- Admissibility condition on $(W, \Sigma_X)$ with spectral decomposition
$\Sigma_X = U \mathrm{diag}(\lambda) U^\top$ (`\label{cond:W_Sigma}`,
`random_coding_general.tex`, lines 17–23), using the canonical $\ell_\infty$ Pi norm
`‖Uᵀ *ᵥ W.ofLp‖` on `Fin n → ℝ`. -/
def IsAdmissibleWSigma {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    (∀ i : Fin n, 0 ≤ lam i) ∧
    (∑ i : Fin n, lam i = (n : ℝ)) ∧
    SigmaX = U * Matrix.diagonal lam * Uᵀ ∧
    ‖Uᵀ *ᵥ W.ofLp‖ ≤ (n : ℝ) ^ α

theorem isAdmissibleWSigma_def {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsAdmissibleWSigma α W SigmaX U lam =
      (U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i : Fin n, 0 ≤ lam i) ∧
        (∑ i : Fin n, lam i = (n : ℝ)) ∧
        SigmaX = U * Matrix.diagonal lam * Uᵀ ∧
        ‖Uᵀ *ᵥ W.ofLp‖ ≤ (n : ℝ) ^ α) := by
  rfl

@[simp]
theorem isAdmissibleWSigma_iff {n : ℕ} (α : ℝ) (W : EuclideanSpace ℝ (Fin n))
    (SigmaX U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    IsAdmissibleWSigma α W SigmaX U lam ↔
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i : Fin n, 0 ≤ lam i) ∧
        (∑ i : Fin n, lam i = (n : ℝ)) ∧
        SigmaX = U * Matrix.diagonal lam * Uᵀ ∧
        ‖Uᵀ *ᵥ W.ofLp‖ ≤ (n : ℝ) ^ α :=
  Iff.rfl

theorem IsAdmissibleWSigma.posSemidef {n : ℕ} {α : ℝ} {W : EuclideanSpace ℝ (Fin n)}
    {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (h : IsAdmissibleWSigma α W SigmaX U lam) :
    SigmaX.PosSemidef := by
  rcases h with ⟨_, hlam, _, rfl, _⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hlam).mul_mul_conjTranspose_same U

/-! ### Parametric Waterfilling and Random-Coding Rate-Distortion Curves -/

/-- Parametric waterfilling distortion
$D_{\mathrm{wf}}(\lambda, t) = \frac{1}{n} \sum_{i=1}^n \min\{\lambda_i, t\}$. -/
noncomputable def wfDistortionParam {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, min (lam i) t

theorem wfDistortionParam_def {n : ℕ} :
    wfDistortionParam (n := n) = fun lam t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, min (lam i) t := by
  rfl

@[simp]
theorem wfDistortionParam_apply {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    wfDistortionParam lam t = (1 / (n : ℝ)) * ∑ i : Fin n, min (lam i) t := by
  rfl

/-- Parametric waterfilling rate
$R_{\mathrm{wf}}(\lambda, t) = \frac{1}{2n} \sum_{i=1}^n \max\{0, \log_2(\lambda_i / t)\}$. -/
noncomputable def wfRateParam {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t))

theorem wfRateParam_def {n : ℕ} :
    wfRateParam (n := n) =
      fun lam t ↦ (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t)) := by
  rfl

@[simp]
theorem wfRateParam_apply {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) :
    wfRateParam lam t = (1 / (2 * (n : ℝ))) * ∑ i : Fin n, max 0 (Real.logb 2 (lam i / t)) := by
  rfl

/-- Parametric vector-dependent random-coding distortion
$D_{\mathrm{rc}}^\lambda(V, T) = \frac{1}{n} \sum_{i=1}^n \frac{V_i^2 \lambda_i}{1 + \lambda_i
T}$. -/
noncomputable def rcDistortionVecParam {n : ℕ} (lam V : Fin n → ℝ) (T : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, V i ^ 2 * lam i / (1 + lam i * T)

theorem rcDistortionVecParam_def {n : ℕ} :
    rcDistortionVecParam (n := n) =
      fun lam V T ↦ (1 / (n : ℝ)) * ∑ i : Fin n, V i ^ 2 * lam i / (1 + lam i * T) := by
  rfl

@[simp]
theorem rcDistortionVecParam_apply {n : ℕ} (lam V : Fin n → ℝ) (T : ℝ) :
    rcDistortionVecParam lam V T =
      (1 / (n : ℝ)) * ∑ i : Fin n, V i ^ 2 * lam i / (1 + lam i * T) := by
  rfl

/-- Parametric Gaussian-input random-coding distortion
$D_{\mathrm{rc}}(\lambda, T) = \frac{1}{n} \sum_{i=1}^n \frac{\lambda_i}{1 + \lambda_i T}$. -/
noncomputable def rcDistortionParam {n : ℕ} (lam : Fin n → ℝ) (T : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, lam i / (1 + lam i * T)

theorem rcDistortionParam_def {n : ℕ} :
    rcDistortionParam (n := n) =
      fun lam T ↦ (1 / (n : ℝ)) * ∑ i : Fin n, lam i / (1 + lam i * T) := by
  rfl

@[simp]
theorem rcDistortionParam_apply {n : ℕ} (lam : Fin n → ℝ) (T : ℝ) :
    rcDistortionParam lam T = (1 / (n : ℝ)) * ∑ i : Fin n, lam i / (1 + lam i * T) := by
  rfl

/-- Parametric random-coding rate
$R_{\mathrm{rc}}(\lambda, T) = \frac{1}{2n} \sum_{i=1}^n \log_2(1 + \lambda_i T)$. -/
noncomputable def rcRateParam {n : ℕ} (lam : Fin n → ℝ) (T : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.logb 2 (1 + lam i * T)

theorem rcRateParam_def {n : ℕ} :
    rcRateParam (n := n) =
      fun lam T ↦ (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.logb 2 (1 + lam i * T) := by
  rfl

@[simp]
theorem rcRateParam_apply {n : ℕ} (lam : Fin n → ℝ) (T : ℝ) :
    rcRateParam lam T = (1 / (2 * (n : ℝ))) * ∑ i : Fin n, Real.logb 2 (1 + lam i * T) := by
  rfl

end Papers.arxiv_2602_05790

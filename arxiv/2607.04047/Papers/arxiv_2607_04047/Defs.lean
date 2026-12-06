module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sum-Product Random Matrix Ensembles and Non-Gaussian Random Energy Model Definitions

This module defines the sum-product Gaussian random matrix model, its Euclidean action, top
singular value, and top Lyapunov exponent, together with the associated non-Gaussian log-chi-squared
random energy model (REM), its limiting free-energy phase transition at $\beta = \sqrt{2}$, and
consistency with Derrida's Gaussian REM formula, formalized under standard Lean axioms.

## Main declarations

* **Sum-product random matrix model**: `gaussianFactorLaw`, `IsSumProductModel`,
  `sumProductMeasure`, `canonicalFactors`, `isSumProductModel_canonicalFactors`,
  `matrixProdUpTo`, `productMatrix`, `truncProductMatrix`,
  `productMatrix_eq_mul_truncProductMatrix`, `sumProductMatrix`.
* **Euclidean action, top singular value, and top Lyapunov exponent**: `unitSphere`, `matVec`,
  `topSingularValue`, `topSingularValue_eq_opNorm`, `topSingularValue_eq_sSup_unitSphere`,
  `topSingularValue_mul_orthogonal`, `supSphereLogNorm`, `topLyapunovExp`,
  `supSphereLogNorm_eq_log_topSingularValue`.
* **Non-Gaussian REM and limiting phase transition**: `logScaledChiSqLaw`, `IsIIDLogChiSq`,
  `iidLogChiSqMeasure`, `canonicalLogChiSq`, `isIIDLogChiSq_canonicalLogChiSq`, `remMu`,
  `remSigma`, `remBeta`, `remEnergy`, `remLogPartition`, `remLogPartition_eq_shifted_partition`,
  `remApproxZ`, `remLimitZ`, `remBarE`, `remBarE_eq_two_mul_remLimitZ`, `remBarE_eq_conj_form`,
  `remBarE_eq_ratio_form`, `derridaLimit`, `derridaLimit_consistency`.

## Source correspondence

* Sum-product Gaussian matrix ensemble and top Lyapunov exponent: `1_intro.tex` and
  `2_rearrange_to_REM.tex`.
* Non-Gaussian REM parameters, energies, shifted log-partition function, phase transition, and
  Derrida consistency: `1_intro.tex` and
  `3_REM_results.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2607_04047

/-! ### 1. Sum-Product Random Matrix Ensemble -/

section SumProductEnsemble

/-- The probability law of an $n \times n$ real Gaussian matrix with independent
$\mathcal{N}(0, n^{-1})$ entries, constructed by scaling `stdGaussianMatrix n n` by $1 / \sqrt{n}$.
-/
def gaussianFactorLaw (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  TauCeti.Probability.scaledGaussianMatrix n n (1 / Real.sqrt (n : ℝ))

theorem gaussianFactorLaw_def (n : ℕ) :
    gaussianFactorLaw n =
      TauCeti.Probability.scaledGaussianMatrix n n (1 / Real.sqrt (n : ℝ)) := by rfl

/-- `gaussianFactorLaw n` is a probability measure for every `n`. -/
instance isProbabilityMeasure_gaussianFactorLaw (n : ℕ) :
    IsProbabilityMeasure (gaussianFactorLaw n) := by
  rw [gaussianFactorLaw_def]; infer_instance

/-- For $1 \le n$, reading entries on `Fin n × Fin n` is measure-preserving from
`gaussianFactorLaw n` to the product of i.i.d. $\mathcal{N}(0, n^{-1})$ real Gaussian laws. -/
theorem measurePreserving_entry_gaussianFactorLaw {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun G : Matrix (Fin n) (Fin n) ℝ ↦ fun p : Fin n × Fin n ↦ G p.1 p.2)
      (gaussianFactorLaw n)
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 (1 / (n : ℝ≥0))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  have hmeas_entry :
      Measurable (fun G : Matrix (Fin n) (Fin n) ℝ ↦ fun p : Fin n × Fin n ↦ G p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  refine ⟨hmeas_entry, ?_⟩
  rw [gaussianFactorLaw_def, TauCeti.Probability.scaledGaussianMatrix_def,
    Measure.map_map hmeas_entry (continuous_const_smul c).measurable]
  have hcomp :
      ((fun G : Matrix (Fin n) (Fin n) ℝ ↦ fun p : Fin n × Fin n ↦ G p.1 p.2) ∘ fun G ↦ c • G) =
        (fun x : Fin n × Fin n → ℝ ↦ fun p ↦ 0 + c * x p) ∘
          fun G : Matrix (Fin n) (Fin n) ℝ ↦ fun p : Fin n × Fin n ↦ G p.1 p.2 := by
    funext G p; simp [Matrix.smul_apply]
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr fun _ ↦ by fun_prop) hmeas_entry,
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n n).map_eq]
  rw [Measure.pi_map_pi (μ := fun _ : Fin n × Fin n ↦ gaussianReal 0 1)
    (f := fun _ : Fin n × Fin n ↦ fun y : ℝ ↦ 0 + c * y) (fun _ ↦ by fun_prop)]
  congr 1; funext _
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    simp only [c, NNReal.coe_mk, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast,
      mul_one, div_pow, one_pow, Real.sq_sqrt hn_pos.le]

/-- Pushing `gaussianFactorLaw n` forward along the matrix-entry map gives the product of
$\mathcal{N}(0, n^{-1})$ laws whenever $1 \le n$. -/
theorem map_entry_gaussianFactorLaw {n : ℕ} (hn : 1 ≤ n) :
    (gaussianFactorLaw n).map
        (fun G : Matrix (Fin n) (Fin n) ℝ ↦ fun p : Fin n × Fin n ↦ G p.1 p.2) =
      Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 (1 / (n : ℝ≥0)) :=
  (measurePreserving_entry_gaussianFactorLaw hn).map_eq

/-- Right multiplication by a matrix `R` satisfying `Rᵀ * R = 1` preserves `gaussianFactorLaw n`. -/
theorem measurePreserving_mul_right_gaussianFactorLaw {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) :
    MeasurePreserving (fun G : Matrix (Fin n) (Fin n) ℝ ↦ G * R)
      (gaussianFactorLaw n) (gaussianFactorLaw n) := by
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  have hmeasR : Measurable (fun G : Matrix (Fin n) (Fin n) ℝ ↦ G * R) :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hmeasR, ?_⟩
  rw [gaussianFactorLaw_def, TauCeti.Probability.scaledGaussianMatrix_def,
    Measure.map_map hmeasR (continuous_const_smul c).measurable,
    show ((fun G : Matrix (Fin n) (Fin n) ℝ ↦ G * R) ∘ fun G ↦ c • G) =
      (fun G : Matrix (Fin n) (Fin n) ℝ ↦ c • G) ∘ fun G ↦ G * R by funext G; simp,
    ← Measure.map_map (continuous_const_smul c).measurable hmeasR,
    (TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix hR).map_eq]

/-- Predicate asserting that $(X_{ij})_{i \in \mathrm{Fin}\,m, j \in \mathrm{Fin}\,N}$ is an
independent family of $n \times n$ Gaussian random matrices with law `gaussianFactorLaw n` on a
probability space $(\Omega, P)$. -/
def IsSumProductModel {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun (fun p : Fin m × Fin N ↦ X p.1 p.2) P ∧
    ∀ i j, ProbabilityTheory.HasLaw (X i j) (gaussianFactorLaw n) P

theorem isSumProductModel_iff {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} :
    IsSumProductModel P X ↔
      IsProbabilityMeasure P ∧
        ProbabilityTheory.iIndepFun (fun p : Fin m × Fin N ↦ X p.1 p.2) P ∧
        ∀ i j, ProbabilityTheory.HasLaw (X i j) (gaussianFactorLaw n) P := Iff.rfl

/-- Underlying probability-measure witness of `IsSumProductModel`. -/
theorem IsSumProductModel.isProbabilityMeasure {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) : IsProbabilityMeasure P := h.1

/-- Mutual independence of all matrix factors $(X_{ij})$ under `IsSumProductModel`. -/
theorem IsSumProductModel.iIndepFun {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) :
    ProbabilityTheory.iIndepFun (fun p : Fin m × Fin N ↦ X p.1 p.2) P := h.2.1

/-- Marginal law `gaussianFactorLaw n` of each factor `X i j` under `IsSumProductModel`. -/
theorem IsSumProductModel.hasLaw {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) (j : Fin N) :
    ProbabilityTheory.HasLaw (X i j) (gaussianFactorLaw n) P := h.2.2 i j

/-- Almost-everywhere measurability of each factor `X i j` under `IsSumProductModel`. -/
theorem IsSumProductModel.aemeasurable {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) (j : Fin N) :
    AEMeasurable (X i j) P := (h.hasLaw i j).aemeasurable

/-- Canonical product probability measure on `(Fin m × Fin N) → Matrix (Fin n) (Fin n) ℝ` for the
sum-product Gaussian matrix ensemble. -/
def sumProductMeasure (m n N : ℕ) : Measure (Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ) :=
  Measure.pi fun _ ↦ gaussianFactorLaw n

theorem sumProductMeasure_def (m n N : ℕ) :
    sumProductMeasure m n N = Measure.pi fun _ ↦ gaussianFactorLaw n := by rfl

/-- `sumProductMeasure m n N` is a probability measure. -/
instance isProbabilityMeasure_sumProductMeasure (m n N : ℕ) :
    IsProbabilityMeasure (sumProductMeasure m n N) := by
  rw [sumProductMeasure_def]; infer_instance

/-- Canonical coordinate projections realizing the factors $(X_{ij})$ on the product space of
`sumProductMeasure m n N`. -/
def canonicalFactors (m n N : ℕ) (i : Fin m) (j : Fin N)
    (ω : Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ω (i, j)

theorem canonicalFactors_def (m n N : ℕ) (i : Fin m) (j : Fin N)
    (ω : Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ) :
    canonicalFactors m n N i j ω = ω (i, j) := by rfl

@[simp, grind =]
theorem canonicalFactors_apply (m n N : ℕ) (i : Fin m) (j : Fin N)
    (ω : Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ) :
    canonicalFactors m n N i j ω = ω (i, j) := by rfl

@[fun_prop]
theorem measurable_canonicalFactors (m n N : ℕ) (i : Fin m) (j : Fin N) :
    Measurable (canonicalFactors m n N i j) :=
  measurable_pi_apply (i, j)

/-- The canonical coordinate projections on `sumProductMeasure m n N` satisfy `IsSumProductModel`.
-/
theorem isSumProductModel_canonicalFactors (m n N : ℕ) :
    IsSumProductModel (sumProductMeasure m n N) (canonicalFactors m n N) := by
  refine ⟨inferInstance, ?_, fun i j ↦ ⟨(measurable_canonicalFactors m n N i j).aemeasurable, ?_⟩⟩
  · rw [sumProductMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin m × Fin N ↦ gaussianFactorLaw n)
      (X := fun _ ↦ (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ aemeasurable_id)
  · rw [sumProductMeasure_def, show canonicalFactors m n N i j = Function.eval (i, j) from rfl]
    exact (measurePreserving_eval (fun _ : Fin m × Fin N ↦ gaussianFactorLaw n) (i, j)).map_eq

/-- Prefix product $W_{k-1} \cdots W_0$ of the first $k$ matrices in a sequence
`W : Fin N → Matrix (Fin n) (Fin n) ℝ` (stabilizing once $k \ge N$). -/
def matrixProdUpTo {n N : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => if hk : k < N then W ⟨k, hk⟩ * matrixProdUpTo W k else matrixProdUpTo W k

theorem matrixProdUpTo_succ_def {n N : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matrixProdUpTo W (k + 1) =
      if hk : k < N then W ⟨k, hk⟩ * matrixProdUpTo W k else matrixProdUpTo W k := by rfl

@[simp, grind =]
theorem matrixProdUpTo_zero {n N : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    matrixProdUpTo W 0 = 1 := by rfl

@[simp, grind =]
theorem matrixProdUpTo_succ_of_lt {n N : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hk : k < N) :
    matrixProdUpTo W (k + 1) = W ⟨k, hk⟩ * matrixProdUpTo W k := by
  rw [matrixProdUpTo_succ_def, dite_eq_left hk]

@[simp, grind =]
theorem matrixProdUpTo_succ_of_ge {n N : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) {k : ℕ}
    (hk : N ≤ k) :
    matrixProdUpTo W (k + 1) = matrixProdUpTo W k := by
  rw [matrixProdUpTo_succ_def, dite_eq_right (not_lt.mpr hk)]

@[simp, grind =]
theorem matrixProdUpTo_one {n N : ℕ} (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (hN : 1 ≤ N) :
    matrixProdUpTo W 1 = W ⟨0, hN⟩ := by
  rw [matrixProdUpTo_succ_of_lt W hN, matrixProdUpTo_zero, Matrix.mul_one]

/-- `W ↦ matrixProdUpTo W k` is measurable for every `k : ℕ`. -/
@[fun_prop]
theorem measurable_matrixProdUpTo {n N : ℕ} (k : ℕ) :
    Measurable (fun W : Fin N → Matrix (Fin n) (Fin n) ℝ ↦ matrixProdUpTo W k) := by
  induction k with
  | zero =>
    simp only [matrixProdUpTo_zero]
    exact measurable_const
  | succ k ih =>
    by_cases hk : k < N
    · simp only [matrixProdUpTo_succ_of_lt _ hk]
      exact TauCeti.measurable_matrix_mul.comp ((measurable_pi_apply ⟨k, hk⟩).prodMk ih)
    · simp only [matrixProdUpTo_succ_of_ge _ (not_lt.mp hk)]
      exact ih

/-- The $i$-th full $N$-fold random matrix product $X_i = X_{i,N-1} \cdots X_{i,0}$ (matching
$X_{iN} \cdots X_{i1}$ in 1-indexed source notation). -/
def productMatrix {m n N : ℕ} {Ω : Type*} (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  matrixProdUpTo (fun j ↦ X i j ω) N

theorem productMatrix_def {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) :
    productMatrix X i ω = matrixProdUpTo (fun j ↦ X i j ω) N := by rfl

@[simp, grind =]
theorem productMatrix_zero_depth {m n : ℕ} {Ω : Type*}
    (X : Fin m → Fin 0 → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) :
    productMatrix X i ω = 1 := by rfl

/-- Measurability of `productMatrix X i` from measurability of the factors `X i j`. -/
theorem Measurable.productMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {i : Fin m}
    (hX : ∀ j, Measurable (X i j)) :
    Measurable (productMatrix X i) :=
  (measurable_matrixProdUpTo N).comp (measurable_pi_iff.mpr hX)

/-- Almost-everywhere measurability of `productMatrix X i` from a.e. measurability of the factors.
-/
theorem AEMeasurable.productMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {i : Fin m}
    (hX : ∀ j, AEMeasurable (X i j) P) :
    AEMeasurable (productMatrix X i) P :=
  (measurable_matrixProdUpTo N).comp_aemeasurable (aemeasurable_pi_iff.mpr hX)

/-- Under `IsSumProductModel P X`, each `productMatrix X i` is a.e. measurable. -/
theorem IsSumProductModel.aemeasurable_productMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) :
    AEMeasurable (productMatrix X i) P :=
  AEMeasurable.productMatrix fun j ↦ h.aemeasurable i j

/-- The $i$-th truncated $(N - 1)$-fold random matrix product
$X_{i,N-1:1} = X_{i,N-2} \cdots X_{i,0}$. -/
def truncProductMatrix {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  matrixProdUpTo (fun j ↦ X i j ω) (N - 1)

theorem truncProductMatrix_def {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) :
    truncProductMatrix X i ω = matrixProdUpTo (fun j ↦ X i j ω) (N - 1) := by rfl

@[simp, grind =]
theorem truncProductMatrix_one_depth {m n : ℕ} {Ω : Type*}
    (X : Fin m → Fin 1 → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) :
    truncProductMatrix X i ω = 1 := by rfl

/-- Factorization $X_i = X_{iN} X_{i,N-1:1}$ separating the top Gaussian matrix factor from the
truncated $(N - 1)$-fold product when $1 \le N$. -/
theorem productMatrix_eq_mul_truncProductMatrix {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) (hN : 1 ≤ N) :
    productMatrix X i ω = X i ⟨N - 1, by omega⟩ ω * truncProductMatrix X i ω := by
  rcases N with _ | k
  · omega
  · rw [productMatrix_def, truncProductMatrix_def]
    simp

/-- Measurability of `truncProductMatrix X i` from measurability of the factors `X i j`. -/
theorem Measurable.truncProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {i : Fin m}
    (hX : ∀ j, Measurable (X i j)) :
    Measurable (truncProductMatrix X i) :=
  (measurable_matrixProdUpTo (N - 1)).comp (measurable_pi_iff.mpr hX)

/-- Almost-everywhere measurability of `truncProductMatrix X i` from a.e. measurability of the
factors. -/
theorem AEMeasurable.truncProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {i : Fin m}
    (hX : ∀ j, AEMeasurable (X i j) P) :
    AEMeasurable (truncProductMatrix X i) P :=
  (measurable_matrixProdUpTo (N - 1)).comp_aemeasurable (aemeasurable_pi_iff.mpr hX)

/-- Under `IsSumProductModel P X`, each `truncProductMatrix X i` is a.e. measurable. -/
theorem IsSumProductModel.aemeasurable_truncProductMatrix {m n N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) :
    AEMeasurable (truncProductMatrix X i) P :=
  AEMeasurable.truncProductMatrix fun j ↦ h.aemeasurable i j

private lemma iIndepFun_rows_of_prod {ι κ α Ω : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → κ → Ω → α} (h_indep : ProbabilityTheory.iIndepFun (fun p : ι × κ ↦ Z p.1 p.2) P)
    (h_meas : ∀ i j, AEMeasurable (Z i j) P) :
    ProbabilityTheory.iIndepFun (fun i ω j ↦ Z i j ω) P := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hrow_meas (i : ι) : AEMeasurable (fun ω j ↦ Z i j ω) P :=
    aemeasurable_pi_iff.mpr fun j ↦ h_meas i j
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hrow_meas]
  have hp_meas (p : ι × κ) : AEMeasurable (Z p.1 p.2) P := h_meas p.1 p.2
  have hmap_prod : P.map (fun ω (p : ι × κ) ↦ Z p.1 p.2 ω) =
      Measure.pi (fun p : ι × κ ↦ P.map (Z p.1 p.2)) :=
    h_indep.map_fun_eq_pi_map hp_meas
  have hrow_eq (i : ι) : P.map (fun ω j ↦ Z i j ω) = Measure.pi (fun j : κ ↦ P.map (Z i j)) := by
    have hi_indep : ProbabilityTheory.iIndepFun (fun j : κ ↦ Z i j) P :=
      h_indep.precomp (g := fun j : κ ↦ (i, j)) fun _ _ h ↦ Prod.ext_iff.mp h |>.2
    exact hi_indep.map_fun_eq_pi_map fun j ↦ h_meas i j
  simp_rw [hrow_eq]
  let e : ((i : ι) × κ) ≃ ι × κ := Equiv.sigmaEquivProd ι κ
  have hmp1 := (measurePreserving_piCongrLeft (fun p : ι × κ ↦ P.map (Z p.1 p.2)) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e)
  have hmp2 := TauCeti.measurePreserving_piCurry (fun (i : ι) (j : κ) ↦ P.map (Z i j))
  have hmp := hmp2.comp hmp1
  have hcomp : ((MeasurableEquiv.piCurry fun (_ : ι) (_ : κ) ↦ α) ∘
      (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm) ∘
      (fun ω (p : ι × κ) ↦ Z p.1 p.2 ω) = fun ω i j ↦ Z i j ω := by
    funext ω i j; rfl
  rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable
    (aemeasurable_pi_iff.mpr hp_meas), hmap_prod]
  exact hmp.map_eq

/-- Under `IsSumProductModel P X`, the $m$ matrix products `productMatrix X i` are mutually
independent. -/
theorem IsSumProductModel.iIndepFun_productMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) :
    ProbabilityTheory.iIndepFun (fun i ↦ productMatrix X i) P := by
  let _ := h.isProbabilityMeasure
  exact (iIndepFun_rows_of_prod h.iIndepFun h.aemeasurable).comp
    (fun _ W ↦ matrixProdUpTo W N) (fun _ ↦ measurable_matrixProdUpTo N)

/-- Under `IsSumProductModel P X`, the $m$ truncated matrix products `truncProductMatrix X i` are
mutually independent. -/
theorem IsSumProductModel.iIndepFun_truncProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) :
    ProbabilityTheory.iIndepFun (fun i ↦ truncProductMatrix X i) P := by
  let _ := h.isProbabilityMeasure
  exact (iIndepFun_rows_of_prod h.iIndepFun h.aemeasurable).comp
    (fun _ W ↦ matrixProdUpTo W (N - 1)) (fun _ ↦ measurable_matrixProdUpTo (N - 1))

/-- The normalized sum-product random matrix $X = \frac{1}{\sqrt{m}} \sum_{i=1}^m X_i$. -/
def sumProductMatrix {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, productMatrix X i ω

theorem sumProductMatrix_def {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) :
    sumProductMatrix X ω = (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, productMatrix X i ω := by rfl

@[simp, grind =]
theorem sumProductMatrix_zero_terms {n N : ℕ} {Ω : Type*}
    (X : Fin 0 → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) :
    sumProductMatrix X ω = 0 := by simp [sumProductMatrix_def]

private lemma measurable_sum_matrices {m n : ℕ} :
    Measurable (fun M : Fin m → Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin m, M i) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  have h : (fun M : Fin m → Matrix (Fin n) (Fin n) ℝ ↦ (∑ i : Fin m, M i) a b) =
      fun M : Fin m → Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin m, M i a b := by
    funext M; simp [Matrix.sum_apply]
  rw [h]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Matrix.measurable_apply.comp (measurable_pi_apply i)

/-- Measurability of `sumProductMatrix X` from measurability of all factors `X i j`. -/
theorem Measurable.sumProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i j, Measurable (X i j)) :
    Measurable (Papers.arxiv_2607_04047.sumProductMatrix X) := by
  have hcomp : Papers.arxiv_2607_04047.sumProductMatrix X =
      ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ (1 / Real.sqrt (m : ℝ)) • A) ∘
        fun M : Fin m → Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin m, M i) ∘
        fun ω i ↦ Papers.arxiv_2607_04047.productMatrix X i ω := rfl
  rw [hcomp]
  exact ((continuous_const_smul _).measurable.comp measurable_sum_matrices).comp
    (measurable_pi_iff.mpr fun i ↦ Measurable.productMatrix (hX i))

/-- Almost-everywhere measurability of `sumProductMatrix X` from a.e. measurability of all factors.
-/
theorem AEMeasurable.sumProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i j, AEMeasurable (X i j) P) :
    AEMeasurable (Papers.arxiv_2607_04047.sumProductMatrix X) P := by
  have hcomp : Papers.arxiv_2607_04047.sumProductMatrix X =
      ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ (1 / Real.sqrt (m : ℝ)) • A) ∘
        fun M : Fin m → Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin m, M i) ∘
        fun ω i ↦ Papers.arxiv_2607_04047.productMatrix X i ω := rfl
  rw [hcomp]
  exact ((continuous_const_smul _).measurable.comp measurable_sum_matrices).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ AEMeasurable.productMatrix (hX i))

/-- Under `IsSumProductModel P X`, `sumProductMatrix X` is a.e. measurable. -/
theorem IsSumProductModel.aemeasurable_sumProductMatrix {m n N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) :
    AEMeasurable (sumProductMatrix X) P :=
  AEMeasurable.sumProductMatrix h.aemeasurable

end SumProductEnsemble

/-! ### 2. Euclidean Action, Top Singular Value, and Top Lyapunov Exponent -/

section SingularValueAndLyapunov

/-- The Euclidean unit sphere $\mathcal{S}^{n-1} \subset \mathbb{R}^n$, modeled as
`Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin n)`. -/
def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1

theorem unitSphere_def (n : ℕ) :
    unitSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

@[simp, grind =]
theorem mem_unitSphere_iff {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ unitSphere n ↔ ‖θ‖ = 1 := by simp [unitSphere_def]

/-- Every vector on `unitSphere n` is nonzero. -/
theorem ne_zero_of_mem_unitSphere {n : ℕ} {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    θ ≠ 0 := by
  intro h0
  have h1 : ‖θ‖ = 1 := mem_unitSphere_iff.mp hθ
  simp [h0] at h1

/-- `unitSphere n` is compact. -/
theorem isCompact_unitSphere (n : ℕ) : IsCompact (unitSphere n) := by
  rw [unitSphere_def]; exact isCompact_sphere 0 1

/-- `unitSphere n` is nonempty whenever $1 \le n$. -/
theorem unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) : (unitSphere n).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
  rw [mem_unitSphere_iff, EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- Euclidean matrix-vector action $A \theta \in \mathbb{R}^n$ for $A \in \mathbb{R}^{n \times n}$
and $\theta \in \mathbb{R}^n$. -/
def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin A θ

theorem matVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    matVec A θ = Matrix.toEuclideanLin A θ := by rfl

/-- `matVec A θ` agrees with `Matrix.toEuclideanCLM A θ`. -/
theorem matVec_eq_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    matVec A θ = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A θ := by
  rw [matVec_def, Matrix.toEuclideanCLM_apply]

@[simp, grind =]
theorem matVec_one {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (1 : Matrix (Fin n) (Fin n) ℝ) θ = θ := by simp [matVec_def]

@[simp, grind =]
theorem matVec_zero_left {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (0 : Matrix (Fin n) (Fin n) ℝ) θ = 0 := by simp [matVec_def]

@[simp, grind =]
theorem matVec_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matVec A 0 = 0 := by simp [matVec_def]

@[simp, grind =]
theorem matVec_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (A * B) θ = matVec A (matVec B θ) := by simp [matVec_eq_toEuclideanCLM]

@[simp, grind =]
theorem matVec_add_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (A + B) θ = matVec A θ + matVec B θ := by simp [matVec_def]

@[simp, grind =]
theorem matVec_add_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matVec A (x + y) = matVec A x + matVec A y := by simp [matVec_def]

@[simp, grind =]
theorem matVec_smul_left {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (c • A) θ = c • matVec A θ := by simp [matVec_def]

@[simp, grind =]
theorem matVec_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    matVec A (c • θ) = c • matVec A θ := by simp [matVec_def]

@[simp, grind =]
theorem matVec_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (∑ i ∈ s, f i) θ = ∑ i ∈ s, matVec (f i) θ := by simp [matVec_eq_toEuclideanCLM, map_sum]

/-- Action of `sumProductMatrix X ω` on a vector `θ`. -/
theorem matVec_sumProductMatrix {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (sumProductMatrix X ω) θ =
      (1 / Real.sqrt (m : ℝ)) • ∑ i : Fin m, matVec (productMatrix X i ω) θ := by
  rw [sumProductMatrix_def, matVec_smul_left, matVec_sum_left]

/-- Continuity of `θ ↦ matVec A θ`. -/
@[fun_prop]
theorem continuous_matVec_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matVec A) := by
  rw [funext (matVec_eq_toEuclideanCLM A)]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).continuous

/-- Continuity of `A ↦ matVec A θ` in the matrix entrywise topology. -/
@[fun_prop]
theorem continuous_matVec_left {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ matVec A θ) := by
  have h : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ matVec A θ) =
      (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ T θ) ∘
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) :=
    funext fun A ↦ matVec_eq_toEuclideanCLM A θ
  rw [h]
  exact (continuous_eval_const θ).comp Matrix.continuous_toEuclideanCLM

/-- Measurability of `A ↦ matVec A θ`. -/
@[fun_prop]
theorem measurable_matVec_left {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ matVec A θ) :=
  (continuous_matVec_left θ).measurable

/-- Operator-norm bound `‖matVec A θ‖ ≤ ‖Matrix.toEuclideanCLM A‖ * ‖θ‖`. -/
theorem norm_matVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    ‖matVec A θ‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ * ‖θ‖ := by
  rw [matVec_eq_toEuclideanCLM]
  exact ContinuousLinearMap.le_opNorm _ θ

private lemma matVec_orthogonal_eq {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    matVec (U : Matrix (Fin n) (Fin n) ℝ) θ = Matrix.UnitaryGroup.toLinearIsometryEquiv U θ := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, matVec_def]; rfl

/-- An orthogonal matrix preserves Euclidean norms under `matVec`. -/
@[simp, grind =]
theorem norm_matVec_orthogonal {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ‖matVec (U : Matrix (Fin n) (Fin n) ℝ) θ‖ = ‖θ‖ := by
  rw [matVec_orthogonal_eq U θ, LinearIsometryEquiv.norm_map]

/-- The top singular value $s_1(A)$ of a real $n \times n$ matrix $A$, defined as the leading
singular value `(Matrix.toEuclideanLin A).singularValues 0`. -/
def topSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues 0

theorem topSingularValue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    topSingularValue A = (Matrix.toEuclideanLin A).singularValues 0 := by rfl

/-- `topSingularValue A` equals the Euclidean $\ell^2$ operator norm
`‖Matrix.toEuclideanCLM A‖`. -/
theorem topSingularValue_eq_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    topSingularValue A = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
  rw [topSingularValue_def, Matrix.singularValues_zero_eq_l2OpNorm]

/-- `topSingularValue A` is always nonnegative. -/
theorem topSingularValue_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ topSingularValue A := by
  rw [topSingularValue_eq_opNorm]; exact norm_nonneg _

@[simp, grind =]
theorem topSingularValue_zero (n : ℕ) :
    topSingularValue (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [topSingularValue_eq_opNorm]

@[simp, grind =]
theorem topSingularValue_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    topSingularValue (c • A) = |c| * topSingularValue A := by
  rw [topSingularValue_eq_opNorm, topSingularValue_eq_opNorm, map_smul, norm_smul,
    Real.norm_eq_abs]

/-- Continuity of `topSingularValue`. -/
@[fun_prop]
theorem continuous_topSingularValue (n : ℕ) :
    Continuous (topSingularValue (n := n)) := by
  rw [funext topSingularValue_eq_opNorm]
  exact continuous_norm.comp Matrix.continuous_toEuclideanCLM

/-- Measurability of `topSingularValue`. -/
@[fun_prop]
theorem measurable_topSingularValue (n : ℕ) :
    Measurable (topSingularValue (n := n)) :=
  (continuous_topSingularValue n).measurable

/-- Pointwise norm bound `‖matVec A θ‖ ≤ topSingularValue A * ‖θ‖`. -/
theorem norm_matVec_le_topSingularValue_mul_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ‖matVec A θ‖ ≤ topSingularValue A * ‖θ‖ := by
  rw [topSingularValue_eq_opNorm]; exact norm_matVec_le A θ

/-- On `unitSphere n`, `‖matVec A θ‖ ≤ topSingularValue A`. -/
theorem norm_matVec_le_topSingularValue_of_mem_unitSphere {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    ‖matVec A θ‖ ≤ topSingularValue A := by
  simpa [mem_unitSphere_iff.mp hθ] using norm_matVec_le_topSingularValue_mul_norm A θ

/-- For $1 \le n$, `topSingularValue A` equals $\sup_{\theta \in \mathcal{S}^{n-1}} \|A \theta\|$.
-/
theorem topSingularValue_eq_sSup_unitSphere {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    topSingularValue A = sSup ((fun θ ↦ ‖matVec A θ‖) '' unitSphere n) := by
  have hne : ((fun θ ↦ ‖matVec A θ‖) '' unitSphere n).Nonempty := (unitSphere_nonempty hn).image _
  have hbdd : BddAbove ((fun θ ↦ ‖matVec A θ‖) '' unitSphere n) := by
    refine ⟨topSingularValue A, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact norm_matVec_le_topSingularValue_of_mem_unitSphere A hθ
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [topSingularValue_eq_opNorm]
    have hsup_nonneg : 0 ≤ sSup ((fun θ ↦ ‖matVec A θ‖) '' unitSphere n) := by
      obtain ⟨θ₀, hθ₀⟩ := unitSphere_nonempty hn
      exact (norm_nonneg _).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hsup_nonneg fun θ hθ ↦ ?_
    rw [← matVec_eq_toEuclideanCLM]
    exact le_csSup hbdd ⟨θ, mem_unitSphere_iff.mpr hθ, rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact norm_matVec_le_topSingularValue_of_mem_unitSphere A hθ

/-- Right-orthogonal invariance of `topSingularValue`: for any
$U \in \mathrm{O}(n)$, $s_1(A U) = s_1(A)$. -/
@[simp, grind =]
theorem topSingularValue_mul_orthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    topSingularValue (A * (U : Matrix (Fin n) (Fin n) ℝ)) = topSingularValue A := by
  rw [topSingularValue_eq_opNorm, topSingularValue_eq_opNorm]
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have hcomp : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A * (U : Matrix (Fin n) (Fin n) ℝ)) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).comp
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    ext x i
    have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A * (U : Matrix (Fin n) (Fin n) ℝ)) x =
        matVec A (e x) := by
      rw [← matVec_eq_toEuclideanCLM, matVec_mul, matVec_orthogonal_eq U x]
    rw [h1, ContinuousLinearMap.comp_apply, ← matVec_eq_toEuclideanCLM]; rfl
  rw [hcomp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Left-orthogonal invariance of `topSingularValue`: for any
$U \in \mathrm{O}(n)$, $s_1(U A) = s_1(A)$. -/
@[simp, grind =]
theorem topSingularValue_orthogonal_mul {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    topSingularValue ((U : Matrix (Fin n) (Fin n) ℝ) * A) = topSingularValue A := by
  rw [topSingularValue_eq_opNorm, topSingularValue_eq_opNorm]
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have hcomp : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((U : Matrix (Fin n) (Fin n) ℝ) * A) =
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) := by
    ext x i
    have h1 : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) ((U : Matrix (Fin n) (Fin n) ℝ) * A) x =
        e (matVec A x) := by
      rw [← matVec_eq_toEuclideanCLM, matVec_mul, matVec_orthogonal_eq U (matVec A x)]
    rw [h1, ContinuousLinearMap.comp_apply, ← matVec_eq_toEuclideanCLM]; rfl
  rw [hcomp, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

/-- If `IsUnit A.det`, then `matVec A θ ≠ 0` for every `θ ∈ unitSphere n`. -/
theorem matVec_ne_zero_of_mem_unitSphere_of_isUnit_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    matVec A θ ≠ 0 := by
  intro hzero
  apply ne_zero_of_mem_unitSphere hθ
  apply (A.toEuclideanCLE hA.ne_zero).injective
  rw [Matrix.toEuclideanCLE_apply, map_zero, ← matVec_def]
  exact hzero

/-- For $1 \le n$ and `IsUnit A.det`, `topSingularValue A` is strictly positive. -/
theorem topSingularValue_pos_of_isUnit_det {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) :
    0 < topSingularValue A := by
  obtain ⟨θ, hθ⟩ := unitSphere_nonempty hn
  exact (norm_pos_iff.mpr (matVec_ne_zero_of_mem_unitSphere_of_isUnit_det hA hθ)).trans_le
    (norm_matVec_le_topSingularValue_of_mem_unitSphere A hθ)

/-- Supremum of the logarithmic norm $\sup_{\theta \in \mathcal{S}^{n-1}} \log \|A \theta\|$ over
the unit sphere. -/
def supSphereLogNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun θ ↦ Real.log ‖matVec A θ‖) '' unitSphere n)

theorem supSphereLogNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    supSphereLogNorm A = sSup ((fun θ ↦ Real.log ‖matVec A θ‖) '' unitSphere n) := by rfl

private lemma bddAbove_image_log_norm_matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove ((fun θ ↦ Real.log ‖matVec A θ‖) '' unitSphere n) := by
  refine ⟨max 0 (Real.log (topSingularValue A)), ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  by_cases h0 : ‖matVec A θ‖ = 0
  · simp [h0]
  · exact (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      (norm_matVec_le_topSingularValue_of_mem_unitSphere A hθ)).trans (le_max_right _ _)

/-- Pointwise bound `Real.log ‖matVec A θ‖ ≤ supSphereLogNorm A` for every `θ ∈ unitSphere n`. -/
theorem log_norm_matVec_le_supSphereLogNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    Real.log ‖matVec A θ‖ ≤ supSphereLogNorm A := by
  rw [supSphereLogNorm_def]
  exact le_csSup (bddAbove_image_log_norm_matVec A) ⟨θ, hθ, rfl⟩

/-- When $1 \le n$ and `matVec A θ ≠ 0` across `unitSphere n`, `supSphereLogNorm A` equals
`Real.log (topSingularValue A)`. -/
theorem supSphereLogNorm_eq_log_topSingularValue_of_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ θ ∈ unitSphere n, matVec A θ ≠ 0) :
    supSphereLogNorm A = Real.log (topSingularValue A) := by
  have hne : (unitSphere n).Nonempty := unitSphere_nonempty hn
  obtain ⟨θ_max, hθ_max, hmax⟩ := (isCompact_unitSphere n).exists_isMaxOn hne
    (continuous_norm.comp (continuous_matVec_right A)).continuousOn
  have hmax_eq : ‖matVec A θ_max‖ = topSingularValue A := by
    refine le_antisymm (norm_matVec_le_topSingularValue_of_mem_unitSphere A hθ_max) ?_
    rw [topSingularValue_eq_sSup_unitSphere hn]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ
  refine le_antisymm ?_ (hmax_eq ▸ log_norm_matVec_le_supSphereLogNorm A hθ_max)
  rw [supSphereLogNorm_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact Real.log_le_log (norm_pos_iff.mpr (hA θ hθ))
    (norm_matVec_le_topSingularValue_of_mem_unitSphere A hθ)

/-- When $1 \le n$ and `IsUnit A.det`,
$\sup_{\theta \in \mathcal{S}^{n-1}} \log \|A \theta\| = \log s_1(A)$. -/
theorem supSphereLogNorm_eq_log_topSingularValue {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) :
    supSphereLogNorm A = Real.log (topSingularValue A) :=
  supSphereLogNorm_eq_log_topSingularValue_of_ne_zero hn fun _ hθ ↦
    matVec_ne_zero_of_mem_unitSphere_of_isUnit_det hA hθ

/-- The top Lyapunov exponent $\lambda_1(A) = \frac{1}{N} \log s_1(A)$ of a matrix $A$ at product
depth $N$. -/
def topLyapunovExp {n : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (topSingularValue A)

theorem topLyapunovExp_def {n : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    topLyapunovExp N A = (1 / (N : ℝ)) * Real.log (topSingularValue A) := by rfl

@[simp, grind =]
theorem topLyapunovExp_zero_depth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    topLyapunovExp 0 A = 0 := by simp [topLyapunovExp_def]

/-- Measurability of `topLyapunovExp N`. -/
@[fun_prop]
theorem measurable_topLyapunovExp {n : ℕ} (N : ℕ) :
    Measurable (topLyapunovExp (n := n) N) := by
  rw [funext (topLyapunovExp_def N)]
  exact (Real.measurable_log.comp (measurable_topSingularValue n)).const_mul _

/-- For $1 \le n$ and invertible $A$, $\frac{1}{N} \sup_{\theta \in \mathcal{S}^{n-1}}
\log \|A \theta\| = \lambda_1(A)$. -/
theorem one_div_mul_supSphereLogNorm_eq_topLyapunovExp {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) :
    (1 / (N : ℝ)) * supSphereLogNorm A = topLyapunovExp N A := by
  rw [supSphereLogNorm_eq_log_topSingularValue hn hA, topLyapunovExp_def]

end SingularValueAndLyapunov

/-! ### 3. Non-Gaussian Random Energy Model and Limiting Phase Transition -/

section NonGaussianREM

/-- The probability law of $\frac{1}{2} \log(\frac{1}{n} \chi^2_n)$, obtained by pushing
`chiSquaredMeasure n` forward along $x \mapsto \frac{1}{2} \log(\frac{1}{n} x)$. -/
def logScaledChiSqLaw (n : ℕ) : Measure ℝ :=
  (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).map
    (fun x ↦ (1 / 2 : ℝ) * Real.log ((1 / (n : ℝ)) * x))

theorem logScaledChiSqLaw_def (n : ℕ) :
    logScaledChiSqLaw n =
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).map
        (fun x ↦ (1 / 2 : ℝ) * Real.log ((1 / (n : ℝ)) * x)) := by rfl

/-- `logScaledChiSqLaw n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_logScaledChiSqLaw (n : ℕ) :
    IsProbabilityMeasure (logScaledChiSqLaw n) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  rw [logScaledChiSqLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Predicate asserting that $1 \le n$ and $(Y_{ij})_{i \in \mathrm{Fin}\,m, j \in \mathrm{Fin}\,k}$
are i.i.d. random variables with marginal law `logScaledChiSqLaw n` on a probability space
$(\Omega, P)$. -/
def IsIIDLogChiSq {m k : ℕ} (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Fin m → Fin k → Ω → ℝ) : Prop :=
  1 ≤ n ∧ IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun (fun p : Fin m × Fin k ↦ Y p.1 p.2) P ∧
    ∀ i j, ProbabilityTheory.HasLaw (Y i j) (logScaledChiSqLaw n) P

theorem isIIDLogChiSq_iff {m k : ℕ} {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin k → Ω → ℝ} :
    IsIIDLogChiSq n P Y ↔
      1 ≤ n ∧ IsProbabilityMeasure P ∧
        ProbabilityTheory.iIndepFun (fun p : Fin m × Fin k ↦ Y p.1 p.2) P ∧
        ∀ i j, ProbabilityTheory.HasLaw (Y i j) (logScaledChiSqLaw n) P := Iff.rfl

/-- Dimension positivity $1 \le n$ from `IsIIDLogChiSq`. -/
theorem IsIIDLogChiSq.one_le_n {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y) : 1 ≤ n := h.1

/-- Underlying probability-measure witness from `IsIIDLogChiSq`. -/
theorem IsIIDLogChiSq.isProbabilityMeasure {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y) :
    IsProbabilityMeasure P := h.2.1

/-- Mutual independence of $(Y_{ij})$ from `IsIIDLogChiSq`. -/
theorem IsIIDLogChiSq.iIndepFun {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y) :
    ProbabilityTheory.iIndepFun (fun p : Fin m × Fin k ↦ Y p.1 p.2) P := h.2.2.1

/-- Marginal law `logScaledChiSqLaw n` of each `Y i j` from `IsIIDLogChiSq`. -/
theorem IsIIDLogChiSq.hasLaw {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y)
    (i : Fin m) (j : Fin k) :
    ProbabilityTheory.HasLaw (Y i j) (logScaledChiSqLaw n) P := h.2.2.2 i j

/-- Almost-everywhere measurability of each `Y i j` from `IsIIDLogChiSq`. -/
theorem IsIIDLogChiSq.aemeasurable {m k n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin k → Ω → ℝ} (h : IsIIDLogChiSq n P Y)
    (i : Fin m) (j : Fin k) :
    AEMeasurable (Y i j) P := (h.hasLaw i j).aemeasurable

/-- Canonical product probability measure for i.i.d. `logScaledChiSqLaw n` random variables indexed
by `Fin m × Fin k`. -/
def iidLogChiSqMeasure (m k n : ℕ) : Measure (Fin m × Fin k → ℝ) :=
  Measure.pi fun _ ↦ logScaledChiSqLaw n

theorem iidLogChiSqMeasure_def (m k n : ℕ) :
    iidLogChiSqMeasure m k n = Measure.pi fun _ ↦ logScaledChiSqLaw n := by rfl

/-- `iidLogChiSqMeasure m k n` is a probability measure. -/
instance isProbabilityMeasure_iidLogChiSqMeasure (m k n : ℕ) :
    IsProbabilityMeasure (iidLogChiSqMeasure m k n) := by
  rw [iidLogChiSqMeasure_def]; infer_instance

/-- Canonical coordinate projections on `iidLogChiSqMeasure m k n`. -/
def canonicalLogChiSq (m k : ℕ) (i : Fin m) (j : Fin k) (ω : Fin m × Fin k → ℝ) : ℝ :=
  ω (i, j)

theorem canonicalLogChiSq_def (m k : ℕ) (i : Fin m) (j : Fin k) (ω : Fin m × Fin k → ℝ) :
    canonicalLogChiSq m k i j ω = ω (i, j) := by rfl

@[simp, grind =]
theorem canonicalLogChiSq_apply (m k : ℕ) (i : Fin m) (j : Fin k) (ω : Fin m × Fin k → ℝ) :
    canonicalLogChiSq m k i j ω = ω (i, j) := by rfl

@[fun_prop]
theorem measurable_canonicalLogChiSq (m k : ℕ) (i : Fin m) (j : Fin k) :
    Measurable (canonicalLogChiSq m k i j) :=
  measurable_pi_apply (i, j)

/-- For $1 \le n$, `canonicalLogChiSq m k` on `iidLogChiSqMeasure m k n` satisfies
`IsIIDLogChiSq`. -/
theorem isIIDLogChiSq_canonicalLogChiSq (m k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsIIDLogChiSq n (iidLogChiSqMeasure m k n) (canonicalLogChiSq m k) := by
  refine ⟨hn, inferInstance, ?_, fun i j ↦ ?_⟩
  · rw [iidLogChiSqMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin m × Fin k ↦ logScaledChiSqLaw n)
      (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  · refine ⟨(measurable_canonicalLogChiSq m k i j).aemeasurable, ?_⟩
    rw [iidLogChiSqMeasure_def, show canonicalLogChiSq m k i j = Function.eval (i, j) from rfl]
    exact (measurePreserving_eval (fun _ : Fin m × Fin k ↦ logScaledChiSqLaw n) (i, j)).map_eq

/-- Asymptotic mean parameter $\mu = -\frac{1}{2n}$ of $\frac{1}{2}\log(\frac{1}{n}\chi^2_n)$. -/
def remMu (n : ℕ) : ℝ :=
  -1 / (2 * (n : ℝ))

theorem remMu_def (n : ℕ) : remMu n = -1 / (2 * (n : ℝ)) := by rfl

@[simp, grind =]
theorem remMu_zero : remMu 0 = 0 := by simp [remMu_def]

@[simp, grind =]
theorem two_mul_remMu (n : ℕ) : 2 * remMu n = -1 / (n : ℝ) := by
  rw [remMu_def]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

/-- Asymptotic standard-deviation parameter $\sigma = \frac{1}{\sqrt{2n}}$ of
$\frac{1}{2}\log(\frac{1}{n}\chi^2_n)$. -/
def remSigma (n : ℕ) : ℝ :=
  1 / Real.sqrt (2 * (n : ℝ))

theorem remSigma_def (n : ℕ) : remSigma n = 1 / Real.sqrt (2 * (n : ℝ)) := by rfl

@[simp, grind =]
theorem remSigma_zero : remSigma 0 = 0 := by simp [remSigma_def]

/-- `remSigma n` is always nonnegative. -/
theorem remSigma_nonneg (n : ℕ) : 0 ≤ remSigma n := by rw [remSigma_def]; positivity

/-- For $1 \le n$, `remSigma n` is strictly positive. -/
theorem remSigma_pos {n : ℕ} (hn : 1 ≤ n) : 0 < remSigma n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [remSigma_def]; positivity

@[simp, grind =]
theorem remSigma_sq (n : ℕ) : remSigma n ^ 2 = 1 / (2 * (n : ℝ)) := by
  rw [remSigma_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- Inverse temperature parameter $\beta = \frac{\sqrt{2(N-1)}}{\sqrt{n \log m}}$ governing the
phase transition of the sum-product random matrix ensemble. -/
def remBeta (m n N : ℕ) : ℝ :=
  Real.sqrt (2 * ((N - 1 : ℕ) : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (m : ℝ))

theorem remBeta_def (m n N : ℕ) :
    remBeta m n N =
      Real.sqrt (2 * ((N - 1 : ℕ) : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (m : ℝ)) := by rfl

/-- `remBeta m n N` is always nonnegative. -/
theorem remBeta_nonneg (m n N : ℕ) : 0 ≤ remBeta m n N := by rw [remBeta_def]; positivity

@[simp, grind =]
theorem remBeta_of_le_one_depth (m n : ℕ) {N : ℕ} (hN : N ≤ 1) :
    remBeta m n N = 0 := by simp [remBeta_def, Nat.sub_eq_zero_of_le hN]

private lemma log_natCast_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast hm)

/-- For $2 \le m$, $1 \le n$, and $2 \le N$, `remBeta m n N` is strictly positive. -/
theorem remBeta_pos {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N) :
    0 < remBeta m n N := by
  have hlog : 0 < Real.log (m : ℝ) := log_natCast_pos hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [remBeta_def]; positivity

/-- Identity $\beta^2 \log m = \frac{2(N-1)}{n}$ for $2 \le m$ and $1 \le n$. -/
theorem remBeta_sq {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (N : ℕ) :
    remBeta m n N ^ 2 * Real.log (m : ℝ) = 2 * ((N - 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hlog : 0 < Real.log (m : ℝ) := log_natCast_pos hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [remBeta_def, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- Relation $\beta = \frac{2 \sigma \sqrt{N-1}}{\sqrt{\log m}}$ for $1 \le n$. -/
theorem remBeta_eq_two_mul_remSigma (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    remBeta m n N =
      2 * remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ) / Real.sqrt (Real.log (m : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hn_sq : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [remBeta_def, remSigma_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul hn_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hcoef : Real.sqrt 2 / Real.sqrt (n : ℝ) = 2 * (1 / (Real.sqrt 2 * Real.sqrt (n : ℝ))) := by
    field_simp [h2, hn_sq]
    linarith [hsq2]
  calc
    Real.sqrt 2 * Real.sqrt ((N - 1 : ℕ) : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (m : ℝ))) =
        (Real.sqrt 2 / Real.sqrt (n : ℝ)) * Real.sqrt ((N - 1 : ℕ) : ℝ) /
          Real.sqrt (Real.log (m : ℝ)) := by ring
    _ = 2 * (1 / (Real.sqrt 2 * Real.sqrt (n : ℝ))) * Real.sqrt ((N - 1 : ℕ) : ℝ) /
          Real.sqrt (Real.log (m : ℝ)) := by rw [hcoef]

/-- Identity $\beta \sqrt{\log m} = 2 \sigma \sqrt{N-1}$ for $2 \le m$ and $1 \le n$. -/
theorem remBeta_mul_sqrt_log {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (N : ℕ) :
    remBeta m n N * Real.sqrt (Real.log (m : ℝ)) =
      2 * remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ) := by
  have hlog : 0 < Real.log (m : ℝ) := log_natCast_pos hm
  rw [remBeta_eq_two_mul_remSigma m hn N, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hlog)]

/-- Standardized non-Gaussian REM energy
$E_i = -\frac{\sum_{j=1}^{N-1} Y_{ij} - (N-1)\mu}{\sigma \sqrt{N-1}}$. -/
def remEnergy {m : ℕ} (n N : ℕ) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ)
    (i : Fin m) (ω : Ω) : ℝ :=
  -((∑ j : Fin (N - 1), Y i j ω) - ((N - 1 : ℕ) : ℝ) * remMu n) /
    (remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ))

theorem remEnergy_def {m : ℕ} (n N : ℕ) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ)
    (i : Fin m) (ω : Ω) :
    remEnergy n N Y i ω =
      -((∑ j : Fin (N - 1), Y i j ω) - ((N - 1 : ℕ) : ℝ) * remMu n) /
        (remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ)) := by rfl

/-- Equivalent centered sum representation
$E_i = -\frac{\sqrt{2n} \sum_{j=1}^{N-1} (Y_{ij} + \frac{1}{2n})}{\sqrt{N-1}}$ for $1 \le n$ and
$2 \le N$. -/
theorem remEnergy_eq_sqrt_two_mul {m n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N) {Ω : Type*}
    (Y : Fin m → Fin (N - 1) → Ω → ℝ) (i : Fin m) (ω : Ω) :
    remEnergy n N Y i ω =
      -Real.sqrt (2 * (n : ℝ)) *
        (∑ j : Fin (N - 1), (Y i j ω + 1 / (2 * (n : ℝ)))) /
          Real.sqrt ((N - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hN_ne : Real.sqrt ((N - 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
  have hsum : ∑ j : Fin (N - 1), (Y i j ω + 1 / (2 * (n : ℝ))) =
      (∑ j : Fin (N - 1), Y i j ω) - ((N - 1 : ℕ) : ℝ) * remMu n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      remMu_def]
    ring
  rw [remEnergy_def, hsum, remSigma_def]
  field_simp [hsq_ne, hN_ne]

/-- Measurability of `remEnergy n N Y i` from measurability of the summands `Y i j`. -/
theorem Measurable.remEnergy {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {i : Fin m} (hY : ∀ j, Measurable (Y i j)) :
    Measurable (Papers.arxiv_2607_04047.remEnergy n N Y i) := by
  rw [funext (remEnergy_def n N Y i)]; fun_prop

/-- Almost-everywhere measurability of `remEnergy n N Y i` from a.e. measurability of `Y i j`. -/
theorem AEMeasurable.remEnergy {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} {i : Fin m} (hY : ∀ j, AEMeasurable (Y i j) P) :
    AEMeasurable (Papers.arxiv_2607_04047.remEnergy n N Y i) P := by
  rw [funext (remEnergy_def n N Y i)]; fun_prop

/-- Under `IsIIDLogChiSq n P Y`, each `remEnergy n N Y i` is a.e. measurable. -/
theorem IsIIDLogChiSq.aemeasurable_remEnergy {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i : Fin m) :
    AEMeasurable (remEnergy n N Y i) P :=
  AEMeasurable.remEnergy fun j ↦ h.aemeasurable i j

/-- Under `IsIIDLogChiSq n P Y`, the random energies `(remEnergy n N Y i)_{i : Fin m}` are mutually
independent. -/
theorem IsIIDLogChiSq.iIndepFun_remEnergy {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) :
    ProbabilityTheory.iIndepFun (fun i ↦ remEnergy n N Y i) P := by
  let _ := h.isProbabilityMeasure
  let φ : (Fin (N - 1) → ℝ) → ℝ := fun z ↦
    -((∑ j : Fin (N - 1), z j) - ((N - 1 : ℕ) : ℝ) * remMu n) /
      (remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ))
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  exact (iIndepFun_rows_of_prod h.iIndepFun h.aemeasurable).comp (fun _ ↦ φ) (fun _ ↦ hφ)

/-- Under `IsIIDLogChiSq n P Y`, any two random energies `remEnergy n N Y i` and
`remEnergy n N Y i'` are identically distributed. -/
theorem IsIIDLogChiSq.identDistrib_remEnergy {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Fin m → Fin (N - 1) → Ω → ℝ}
    (h : IsIIDLogChiSq n P Y) (i i' : Fin m) :
    ProbabilityTheory.IdentDistrib (remEnergy n N Y i) (remEnergy n N Y i') P P := by
  let _ := h.isProbabilityMeasure
  let φ : (Fin (N - 1) → ℝ) → ℝ := fun z ↦
    -((∑ j : Fin (N - 1), z j) - ((N - 1 : ℕ) : ℝ) * remMu n) /
      (remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ))
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  have hrow_map (r : Fin m) : P.map (fun ω j ↦ Y r j ω) =
      Measure.pi (fun _ : Fin (N - 1) ↦ logScaledChiSqLaw n) := by
    have hr_indep : ProbabilityTheory.iIndepFun (fun j : Fin (N - 1) ↦ Y r j) P :=
      h.iIndepFun.precomp (g := fun j : Fin (N - 1) ↦ (r, j)) fun _ _ heq ↦ Prod.ext_iff.mp heq |>.2
    rw [hr_indep.map_fun_eq_pi_map fun j ↦ h.aemeasurable r j]
    congr 1; funext j; exact (h.hasLaw r j).map_eq
  have hrow_id : ProbabilityTheory.IdentDistrib
      (fun ω j ↦ Y i j ω) (fun ω j ↦ Y i' j ω) P P :=
    { aemeasurable_fst := aemeasurable_pi_iff.mpr fun j ↦ h.aemeasurable i j
      aemeasurable_snd := aemeasurable_pi_iff.mpr fun j ↦ h.aemeasurable i' j
      map_eq := (hrow_map i).trans (hrow_map i').symm }
  exact hrow_id.comp hφ

/-- Exact exponent relation
$-\beta \sqrt{\log m}\, E_i + 2(N-1)\mu = 2 \sum_{j=1}^{N-1} Y_{ij}$ for $2 \le m$, $1 \le n$, and
$2 \le N$. -/
theorem neg_remBeta_mul_sqrt_log_mul_remEnergy_add {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hN : 2 ≤ N) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (i : Fin m) (ω : Ω) :
    -remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω +
        2 * ((N - 1 : ℕ) : ℝ) * remMu n =
      2 * ∑ j : Fin (N - 1), Y i j ω := by
  have hsig : remSigma n ≠ 0 := (remSigma_pos hn).ne'
  have hN_ne : Real.sqrt ((N - 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
  have hprod : -remBeta m n N * Real.sqrt (Real.log (m : ℝ)) =
      -(2 * remSigma n * Real.sqrt ((N - 1 : ℕ) : ℝ)) := by
    rw [neg_mul, remBeta_mul_sqrt_log hm hn N]
  rw [hprod, remEnergy_def]
  field_simp [hsig, hN_ne]
  ring

/-- Non-Gaussian log-partition quantity
$\mathcal{E} = \log\big(\frac{1}{m} \sum_{i=1}^m e^{2 \sum_{j=1}^{N-1} Y_{ij}}\big)$. -/
def remLogPartition {m N : ℕ} {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.log ((1 / (m : ℝ)) * ∑ i : Fin m, Real.exp (2 * ∑ j : Fin (N - 1), Y i j ω))

theorem remLogPartition_def {m N : ℕ} {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remLogPartition Y ω =
      Real.log ((1 / (m : ℝ)) * ∑ i : Fin m, Real.exp (2 * ∑ j : Fin (N - 1), Y i j ω)) := by rfl

/-- Measurability of `remLogPartition Y` from measurability of all `Y i j`. -/
theorem Measurable.remLogPartition {m N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : ∀ i j, Measurable (Y i j)) :
    Measurable (Papers.arxiv_2607_04047.remLogPartition Y) := by
  rw [funext (remLogPartition_def Y)]; fun_prop

/-- Almost-everywhere measurability of `remLogPartition Y` from a.e. measurability of `Y i j`. -/
theorem AEMeasurable.remLogPartition {m N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : ∀ i j, AEMeasurable (Y i j) P) :
    AEMeasurable (Papers.arxiv_2607_04047.remLogPartition Y) P := by
  rw [funext (remLogPartition_def Y)]; fun_prop

/-- Shifted REM log-partition representation
$\mathcal{E} = \log\big(\frac{1}{m} \sum_{i=1}^m e^{-\beta \sqrt{\log m}\, E_i}\big) + 2(N-1)\mu$
for $2 \le m$, $1 \le n$, and $2 \le N$. -/
theorem remLogPartition_eq_shifted_partition {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remLogPartition Y ω =
      Real.log ((1 / (m : ℝ)) *
        ∑ i : Fin m, Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
          remEnergy n N Y i ω)) +
        2 * ((N - 1 : ℕ) : ℝ) * remMu n := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hsum_pos : 0 < ∑ i : Fin m,
      Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hpart_pos : 0 < (1 / (m : ℝ)) *
      ∑ i : Fin m, Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω) := by positivity
  have hfactor : (1 / (m : ℝ)) * ∑ i : Fin m, Real.exp (2 * ∑ j : Fin (N - 1), Y i j ω) =
      ((1 / (m : ℝ)) * ∑ i : Fin m,
        Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω)) *
        Real.exp (2 * ((N - 1 : ℕ) : ℝ) * remMu n) := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add, neg_remBeta_mul_sqrt_log_mul_remEnergy_add hm hn hN Y i ω]
  rw [remLogPartition_def, hfactor, Real.log_mul hpart_pos.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Partition-function identity
$e^{\mathcal{E} - 2(N-1)\mu} = \frac{1}{m} \sum_{i=1}^m e^{-\beta \sqrt{\log m}\, E_i}$ for
$2 \le m$, $1 \le n$, and $2 \le N$. -/
theorem exp_remLogPartition_sub {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    Real.exp (remLogPartition Y ω - 2 * ((N - 1 : ℕ) : ℝ) * remMu n) =
      (1 / (m : ℝ)) * ∑ i : Fin m,
        Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hsum_pos : 0 < ∑ i : Fin m,
      Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) * remEnergy n N Y i ω) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [remLogPartition_eq_shifted_partition hm hn hN Y ω, add_sub_cancel_right,
    Real.exp_log (by positivity)]

/-- Finite-$m$ REM log-partition approximation
$Z_{m,n,N} = -\frac{N-1}{2n} + \frac{1}{2} \log\big(\frac{1}{m} \sum_{i=1}^m
e^{-\beta \sqrt{\log m}\, E_i}\big)$ to $\log \|X \theta\|$. -/
def remApproxZ {m : ℕ} (n N : ℕ) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  -(((N - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) +
    (1 / 2 : ℝ) * Real.log ((1 / (m : ℝ)) *
      ∑ i : Fin m, Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
        remEnergy n N Y i ω))

theorem remApproxZ_def {m : ℕ} (n N : ℕ) {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remApproxZ n N Y ω =
      -(((N - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) +
        (1 / 2 : ℝ) * Real.log ((1 / (m : ℝ)) *
          ∑ i : Fin m, Real.exp (-remBeta m n N * Real.sqrt (Real.log (m : ℝ)) *
            remEnergy n N Y i ω)) := by rfl

/-- Measurability of `remApproxZ n N Y` from measurability of all `Y i j`. -/
theorem Measurable.remApproxZ {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin m → Fin (N - 1) → Ω → ℝ} (hY : ∀ i j, Measurable (Y i j)) :
    Measurable (Papers.arxiv_2607_04047.remApproxZ n N Y) := by
  have hE (i : Fin m) : Measurable (Papers.arxiv_2607_04047.remEnergy n N Y i) :=
    Measurable.remEnergy (hY i)
  rw [funext (remApproxZ_def n N Y)]; fun_prop

/-- Exact identity $Z_{m,n,N} = \frac{1}{2} \mathcal{E}$ for $2 \le m$, $1 \le n$, and $2 \le N$.
-/
theorem remApproxZ_eq_half_remLogPartition {m n N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 2 ≤ N)
    {Ω : Type*} (Y : Fin m → Fin (N - 1) → Ω → ℝ) (ω : Ω) :
    remApproxZ n N Y ω = (1 / 2 : ℝ) * remLogPartition Y ω := by
  rw [remApproxZ_def, remLogPartition_eq_shifted_partition hm hn hN Y ω, remMu_def]; ring

/-- Limiting renormalized log-partition function $Z$, equal to $0$ when $\beta \le \sqrt{2}$ and
$-\frac{(\beta - \sqrt{2})^2}{4} \log m$ when $\beta > \sqrt{2}$. -/
def remLimitZ (m n N : ℕ) : ℝ :=
  if remBeta m n N ≤ Real.sqrt 2 then 0
  else -((remBeta m n N - Real.sqrt 2) ^ 2 / 4) * Real.log (m : ℝ)

theorem remLimitZ_def (m n N : ℕ) :
    remLimitZ m n N =
      if remBeta m n N ≤ Real.sqrt 2 then 0
      else -((remBeta m n N - Real.sqrt 2) ^ 2 / 4) * Real.log (m : ℝ) := by rfl

@[simp, grind =]
theorem remLimitZ_of_le {m n N : ℕ} (hβ : remBeta m n N ≤ Real.sqrt 2) :
    remLimitZ m n N = 0 := by rw [remLimitZ_def, ite_eq_left hβ]

@[simp, grind =]
theorem remLimitZ_of_gt {m n N : ℕ} (hβ : Real.sqrt 2 < remBeta m n N) :
    remLimitZ m n N = -((remBeta m n N - Real.sqrt 2) ^ 2 / 4) * Real.log (m : ℝ) := by
  rw [remLimitZ_def, ite_eq_right (not_le.mpr hβ)]

/-- `remLimitZ m n N` is always nonpositive. -/
theorem remLimitZ_nonpos (m n N : ℕ) : remLimitZ m n N ≤ 0 := by
  rw [remLimitZ_def]
  split_ifs with hβ
  · exact le_rfl
  · rcases m with _ | _ | m'
    · simp
    · simp
    · have hlog : 0 ≤ Real.log ((m' + 2 : ℕ) : ℝ) := (log_natCast_pos (by omega)).le
      nlinarith [sq_nonneg (remBeta (m' + 2) n N - Real.sqrt 2)]

/-- Limiting log-partition approximation $\bar{\mathcal{E}}$, equal to $0$ when
$\beta \le \sqrt{2}$ and $-\frac{(\beta - \sqrt{2})^2}{2} \log m$ when $\beta > \sqrt{2}$. -/
def remBarE (m n N : ℕ) : ℝ :=
  if remBeta m n N ≤ Real.sqrt 2 then 0
  else -((remBeta m n N - Real.sqrt 2) ^ 2 / 2) * Real.log (m : ℝ)

theorem remBarE_def (m n N : ℕ) :
    remBarE m n N =
      if remBeta m n N ≤ Real.sqrt 2 then 0
      else -((remBeta m n N - Real.sqrt 2) ^ 2 / 2) * Real.log (m : ℝ) := by rfl

@[simp, grind =]
theorem remBarE_of_le {m n N : ℕ} (hβ : remBeta m n N ≤ Real.sqrt 2) :
    remBarE m n N = 0 := by rw [remBarE_def, ite_eq_left hβ]

@[simp, grind =]
theorem remBarE_of_gt {m n N : ℕ} (hβ : Real.sqrt 2 < remBeta m n N) :
    remBarE m n N = -((remBeta m n N - Real.sqrt 2) ^ 2 / 2) * Real.log (m : ℝ) := by
  rw [remBarE_def, ite_eq_right (not_le.mpr hβ)]

/-- Exact scaling relation $\bar{\mathcal{E}} = 2 Z$ between `remBarE` and `remLimitZ`. -/
theorem remBarE_eq_two_mul_remLimitZ (m n N : ℕ) :
    remBarE m n N = 2 * remLimitZ m n N := by
  rw [remBarE_def, remLimitZ_def]; split_ifs <;> ring

/-- Unshifted Gaussian REM formula for $\bar{\mathcal{E}}$:
$2(N-1)\mu + \frac{\beta^2 \log m}{2}$ for $\beta \le \sqrt{2}$, and
$2(N-1)\mu + \sqrt{2}\beta \log m - \log m$ for $\beta > \sqrt{2}$ (when $2 \le m$ and $1 \le n$).
-/
theorem remBarE_eq_conj_form {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (N : ℕ) :
    remBarE m n N =
      if remBeta m n N ≤ Real.sqrt 2 then
        2 * ((N - 1 : ℕ) : ℝ) * remMu n + remBeta m n N ^ 2 * Real.log (m : ℝ) / 2
      else
        2 * ((N - 1 : ℕ) : ℝ) * remMu n + Real.sqrt 2 * remBeta m n N * Real.log (m : ℝ) -
          Real.log (m : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmu : 2 * ((N - 1 : ℕ) : ℝ) * remMu n = -(remBeta m n N ^ 2 * Real.log (m : ℝ)) / 2 := by
    rw [remBeta_sq hm hn N, remMu_def]; field_simp [hn_ne]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [remBarE_def]
  split_ifs with hβ
  · linarith
  · rw [hmu]
    calc
      -((remBeta m n N - Real.sqrt 2) ^ 2 / 2) * Real.log (m : ℝ) =
          (-remBeta m n N ^ 2 / 2 + Real.sqrt 2 * remBeta m n N - Real.sqrt 2 ^ 2 / 2) *
            Real.log (m : ℝ) := by ring
      _ = -(remBeta m n N ^ 2 * Real.log (m : ℝ)) / 2 +
            Real.sqrt 2 * remBeta m n N * Real.log (m : ℝ) - Real.log (m : ℝ) := by
          rw [hsq2]; ring

/-- Threshold equivalence $\beta \le \sqrt{2} \iff \frac{N-1}{n} \le \log m$ for $2 \le m$ and
$1 \le n$. -/
theorem remBeta_le_sqrt_two_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (N : ℕ) :
    remBeta m n N ≤ Real.sqrt 2 ↔ ((N - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.log (m : ℝ) := by
  have hlog : 0 < Real.log (m : ℝ) := log_natCast_pos hm
  have hsq : remBeta m n N ≤ Real.sqrt 2 ↔ remBeta m n N ^ 2 ≤ Real.sqrt 2 ^ 2 :=
    ⟨fun h ↦ sq_le_sq' (by linarith [remBeta_nonneg m n N, Real.sqrt_nonneg 2]) h,
     fun h ↦ le_of_sq_le_sq h (Real.sqrt_nonneg 2)⟩
  rw [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul : remBeta m n N ^ 2 ≤ 2 ↔ remBeta m n N ^ 2 * Real.log (m : ℝ) ≤ 2 * Real.log (m : ℝ) :=
    ⟨fun h ↦ mul_le_mul_of_nonneg_right h hlog.le, fun h ↦ le_of_mul_le_mul_right h hlog⟩
  rw [hmul, remBeta_sq hm hn N, mul_div_assoc]
  constructor <;> intro h <;> linarith

/-- Ratio-of-scales representation of $\bar{\mathcal{E}}$: $0$ when $\frac{N-1}{n} \le \log m$, and
$-\big(\sqrt{(N-1)/n} - \sqrt{\log m}\big)^2$ when $\frac{N-1}{n} > \log m$ (for $2 \le m$ and
$1 \le n$). -/
theorem remBarE_eq_ratio_form {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (N : ℕ) :
    remBarE m n N =
      if ((N - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.log (m : ℝ) then 0
      else -(Real.sqrt (((N - 1 : ℕ) : ℝ) / (n : ℝ)) - Real.sqrt (Real.log (m : ℝ))) ^ 2 := by
  have hlog : 0 < Real.log (m : ℝ) := log_natCast_pos hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [remBarE_def, if_congr (remBeta_le_sqrt_two_iff hm hn N) rfl rfl]
  split_ifs with hle
  · rfl
  · have hprod : (remBeta m n N - Real.sqrt 2) * Real.sqrt (Real.log (m : ℝ)) =
        Real.sqrt 2 * (Real.sqrt (((N - 1 : ℕ) : ℝ) / (n : ℝ)) -
          Real.sqrt (Real.log (m : ℝ))) := by
      rw [sub_mul, remBeta_def, Real.sqrt_mul hn_pos.le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.sqrt_ne_zero'.mpr hlog),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc,
        Real.sqrt_div (Nat.cast_nonneg _), mul_sub]
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hprod
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith

/-- Derrida's limiting normalized free energy for the classical Gaussian REM at temperature $T$
and energy scale $J$: $-T \log 2 - \frac{J^2}{4T}$ when $T > \frac{J}{2 \sqrt{\log 2}}$, and
$-J \sqrt{\log 2}$ otherwise. -/
def derridaLimit (T J : ℝ) : ℝ :=
  if J / (2 * Real.sqrt (Real.log 2)) < T then -T * Real.log 2 - J ^ 2 / (4 * T)
  else -J * Real.sqrt (Real.log 2)

theorem derridaLimit_def (T J : ℝ) :
    derridaLimit T J =
      if J / (2 * Real.sqrt (Real.log 2)) < T then -T * Real.log 2 - J ^ 2 / (4 * T)
      else -J * Real.sqrt (Real.log 2) := by rfl

/-- Algebraic consistency between `derridaLimit` and `remBarE` away from the critical point
$\beta = \sqrt{2}$ under Derrida's reparameterization $J = \sqrt{2 \log 2}\, \beta T$ with $T > 0$,
$2 \le m$, and $1 \le n$. -/
theorem derridaLimit_consistency {m n N : ℕ} {T J : ℝ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hT : 0 < T) (hJ : J = Real.sqrt (2 * Real.log 2) * remBeta m n N * T)
    (hβ_ne : remBeta m n N ≠ Real.sqrt 2) :
    (-derridaLimit T J / (T * Real.log 2) - 1) * Real.log (m : ℝ) +
        2 * ((N - 1 : ℕ) : ℝ) * remMu n =
      remBarE m n N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq_log2 : Real.sqrt (Real.log 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hlog2
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hJ_div : J / (2 * Real.sqrt (Real.log 2)) = (remBeta m n N / Real.sqrt 2) * T := by
    rw [hJ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hsq_log2, h2_ne]; rw [hsq2]; ring
  have hthresh : (J / (2 * Real.sqrt (Real.log 2)) < T) ↔ remBeta m n N < Real.sqrt 2 := by
    rw [hJ_div]
    constructor
    · intro h
      exact (div_lt_one (by positivity)).mp (lt_of_mul_lt_mul_right (by simpa using h) hT.le)
    · intro h
      simpa using mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr h) hT
  rw [remBarE_eq_conj_form hm hn N, derridaLimit_def]
  by_cases hlt : remBeta m n N < Real.sqrt 2
  · rw [ite_eq_left (hthresh.mpr hlt), ite_eq_left hlt.le, hJ]
    have hJ2 : (Real.sqrt (2 * Real.log 2) * remBeta m n N * T) ^ 2 =
        2 * Real.log 2 * remBeta m n N ^ 2 * T ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hJ2]; field_simp [hT.ne', hlog2.ne']; ring
  · have hgt : Real.sqrt 2 < remBeta m n N := lt_of_le_of_ne (not_lt.mp hlt) hβ_ne.symm
    rw [ite_eq_right (fun h ↦ hlt (hthresh.mp h)), ite_eq_right (not_le.mpr hgt), hJ,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
      Real.mul_self_sqrt hlog2.le
    have hprod : -(Real.sqrt 2 * Real.sqrt (Real.log 2) * remBeta m n N * T) *
        Real.sqrt (Real.log 2) = -(Real.sqrt 2 * remBeta m n N * (T * Real.log 2)) := by
      calc
        -(Real.sqrt 2 * Real.sqrt (Real.log 2) * remBeta m n N * T) * Real.sqrt (Real.log 2) =
            -(Real.sqrt 2 * remBeta m n N * T *
              (Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2))) := by ring
        _ = -(Real.sqrt 2 * remBeta m n N * (T * Real.log 2)) := by rw [hsq]; ring
    rw [hprod]; field_simp [hT.ne', hlog2.ne']; ring

end NonGaussianREM

end Papers.arxiv_2607_04047

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.Estimators
public import Papers.arxiv_2608_16838.BinaryDPI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Uniqueness of DMI at Six Samples

Section 3.3 and Appendix A.3 construction of an explicit binary-alphabet mutual information with a
6-sample unbiased estimator that is not a scalar multiple of Determinant Mutual Information (DMI),
for Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner, "Sample Complexity of Peer
Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `marginalFactor`, `sixSampleMIExt`, `sixSampleMI`, `sixSampleMI_eq_ext`,
  `sixSampleMI_transposePMF`, `sixSampleMI_rowPerm`, `sixSampleMI_colPerm`:
  the 6-sample non-DMI mutual information function, its degree-6 homogeneous extension, and
  transpose / permutation symmetries.
* `twoSampleMarginalEstimator`, `isUnbiasedEstimator_twoSampleMarginalEstimator`:
  2-sample unbiased estimator for the marginal-imbalance factor (`app-fixed-sample-proofs.tex`).
* `sixSampleEstimator`, `isUnbiasedEstimator_sixSampleEstimator`:
  6-sample unbiased estimator combining Kong's 4-sample binary DMI estimator with the 2-sample
  marginal estimator.
* `differentiable_sixSampleMI_ext`, `fderiv_sixSampleMI_ext_colShiftDir`,
  `isMutualInformation_sixSampleMI`, `sixSampleMI_not_scalar_multiple_dmiNormalized`,
  `sixSampleMI_not_scalar_multiple_dmi`, `dmi_not_unique_at_six_samples`:
  proof that `sixSampleMI` is a mutual information, admits a 6-sample unbiased estimator, and is
  not a scalar multiple of DMI.

## Source correspondence

* `arxiv-main.tex`: Section 3.3.
* `app-fixed-sample-proofs.tex`: Appendix A.3 (2-sample marginal estimator lemma, and proof of
  `Theorem 16`).

## Source remarks

In `Definition 50` (`app-fixed-sample-proofs.tex`), step (1) writes
$(X_1, \dots, X_6)$ as a minor typographical slip for the first four samples $(X_1, \dots, X_4)$
passed to a 4-sample binary DMI estimator independently of $(X_5, X_6)$ in step (2). In the
succinct partial-derivative display of the proof of `Theorem 16`,
the cofactor factor $\jointdistributionentry{3-i}{3-j}$ is written as
$\jointdistributionentry{i}{j}$; the expanded four-entry formulas and directional derivative
simplification are exact. All results are proved under standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open ProbabilityTheory

public section

/-! ### The 6-Sample Non-DMI Mutual Information Function and Its Symmetries -/

section DefinitionAndSymmetry

/-- The marginal-imbalance factor multiplying binary normalized DMI in the 6-sample counterexample:
$1 + (F_{00} + F_{01} - F_{10} - F_{11})^2 + (F_{00} + F_{10} - F_{01} - F_{11})^2$. -/
def marginalFactor (F : PMF (Fin 2 × Fin 2)) : ℝ :=
  1 + (jointMatrix F 0 0 + jointMatrix F 0 1 - jointMatrix F 1 0 - jointMatrix F 1 1) ^ 2 +
    (jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1) ^ 2

/-- Homogeneous degree-6 polynomial extension of `sixSampleMI` to all $2 \times 2$ real matrices
(`app-fixed-sample-proofs.tex`). -/
def sixSampleMIExt (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  16 * M.det ^ 2 *
    ((M 0 0 + M 0 1 + M 1 0 + M 1 1) ^ 2 +
      (M 0 0 + M 0 1 - M 1 0 - M 1 1) ^ 2 +
      (M 0 0 + M 1 0 - M 0 1 - M 1 1) ^ 2)

/-- The 6-sample non-DMI binary mutual information:
$16 \det(F)^2 (1 + (F_{00} + F_{01} - F_{10} - F_{11})^2 + (F_{00} + F_{10} - F_{01} - F_{11})^2)$.
-/
def sixSampleMI (F : PMF (Fin 2 × Fin 2)) : ℝ :=
  16 * (jointMatrix F).det ^ 2 *
    (1 + (jointMatrix F 0 0 + jointMatrix F 0 1 - jointMatrix F 1 0 - jointMatrix F 1 1) ^ 2 +
      (jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1) ^ 2)

lemma marginalFactor_def (F : PMF (Fin 2 × Fin 2)) :
    marginalFactor F =
      1 + (jointMatrix F 0 0 + jointMatrix F 0 1 - jointMatrix F 1 0 - jointMatrix F 1 1) ^ 2 +
        (jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1) ^ 2 :=
  (rfl)

lemma sixSampleMI_ext_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sixSampleMIExt M =
      16 * M.det ^ 2 *
        ((M 0 0 + M 0 1 + M 1 0 + M 1 1) ^ 2 +
          (M 0 0 + M 0 1 - M 1 0 - M 1 1) ^ 2 +
          (M 0 0 + M 1 0 - M 0 1 - M 1 1) ^ 2) :=
  (rfl)

lemma sixSampleMI_def (F : PMF (Fin 2 × Fin 2)) :
    sixSampleMI F =
      16 * (jointMatrix F).det ^ 2 *
        (1 + (jointMatrix F 0 0 + jointMatrix F 0 1 - jointMatrix F 1 0 - jointMatrix F 1 1) ^ 2 +
          (jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1) ^ 2) :=
  (rfl)

lemma sixSampleMI_eq_dmiNormalized_mul_marginalFactor (F : PMF (Fin 2 × Fin 2)) :
    sixSampleMI F = dmiNormalized F * marginalFactor F := by
  simp only [sixSampleMI_def, dmiNormalized_def, dmi_def, marginalFactor_def]

lemma sum_jointMatrix_fin_two (F : PMF (Fin 2 × Fin 2)) :
    jointMatrix F 0 0 + jointMatrix F 0 1 + jointMatrix F 1 0 + jointMatrix F 1 1 = 1 := by
  simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F

/-- On every $2 \times 2$ joint distribution, `sixSampleMI` agrees with its homogeneous degree-6
polynomial extension `sixSampleMIExt`. -/
lemma sixSampleMI_eq_ext (F : PMF (Fin 2 × Fin 2)) :
    sixSampleMI F = sixSampleMIExt (jointMatrix F) := by
  rw [sixSampleMI_def, sixSampleMI_ext_def, sum_jointMatrix_fin_two F, one_pow]

lemma sixSampleMI_ext_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sixSampleMIExt Mᵀ = sixSampleMIExt M := by
  simp only [sixSampleMI_ext_def, Matrix.det_transpose, Matrix.transpose_apply]
  ring

/-- `sixSampleMI` is symmetric under transposing row and column actions. -/
lemma sixSampleMI_transposePMF (F : PMF (Fin 2 × Fin 2)) :
    sixSampleMI (transposePMF F) = sixSampleMI F := by
  rw [sixSampleMI_eq_ext, sixSampleMI_eq_ext, jointMatrix_transposePMF, sixSampleMI_ext_transpose]

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · left
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · by_cases h1 : σ 1 = 0
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · have hlt := (σ 1).isLt
        have hne : (σ 1).1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
        change (σ 1).1 = 1
        omega
  · right
    have h0val : (σ 0).1 = 1 := by
      have hlt := (σ 0).isLt
      have hne : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      omega
    have h0' : σ 0 = 1 := Fin.ext h0val
    ext i
    fin_cases i
    · simpa using h0val
    · by_cases h1 : σ 1 = 1
      · exact absurd (σ.injective (h1.trans h0'.symm)) (by decide)
      · have hlt := (σ 1).isLt
        have hne : (σ 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
        have h1val : (σ 1).1 = 0 := by omega
        simpa using h1val

private lemma sixSampleMI_ext_permMatrix_mul (σ : Equiv.Perm (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sixSampleMIExt (σ.permMatrix ℝ * M) = sixSampleMIExt M := by
  rcases perm_fin_two_cases σ with rfl | rfl
  · simp [Matrix.permMatrix_one]
  · rw [← swapMatrix_eq_permMatrix]
    have h00 : (swapMatrix * M) 0 0 = M 1 0 := by
      simp [swapMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (swapMatrix * M) 0 1 = M 1 1 := by
      simp [swapMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (swapMatrix * M) 1 0 = M 0 0 := by
      simp [swapMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (swapMatrix * M) 1 1 = M 0 1 := by
      simp [swapMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [sixSampleMI_ext_def, Matrix.det_fin_two, h00, h01, h10, h11]
    ring

/-- `sixSampleMI` is invariant under row permutations. -/
lemma sixSampleMI_rowPerm (σ : Equiv.Perm (Fin 2)) (F : PMF (Fin 2 × Fin 2)) :
    sixSampleMI (rowGarble (σ.permMatrix ℝ)
      (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic) F) =
      sixSampleMI F := by
  rw [sixSampleMI_eq_ext, sixSampleMI_eq_ext, jointMatrix_rowGarble]
  exact sixSampleMI_ext_permMatrix_mul σ (jointMatrix F)

/-- `sixSampleMI` is invariant under column permutations. -/
lemma sixSampleMI_colPerm (τ : Equiv.Perm (Fin 2)) (F : PMF (Fin 2 × Fin 2)) :
    sixSampleMI (colGarble F (τ.permMatrix ℝ)
      (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic)) =
      sixSampleMI F := by
  rw [← sixSampleMI_transposePMF, transposePMF_colGarble]
  have htr :
      rowGarble (τ.permMatrix ℝ)ᵀ
        ((transpose_isColStochasticRect_iff (τ.permMatrix ℝ)).mpr
          (isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic))
        (transposePMF F) =
      rowGarble (τ⁻¹.permMatrix ℝ)
        (isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic)
        (transposePMF F) :=
    jointMatrix_injective (by simp [Matrix.transpose_permMatrix])
  rw [htr, sixSampleMI_rowPerm, sixSampleMI_transposePMF]

end DefinitionAndSymmetry

/-! ### 2-Sample Marginal Estimator and 6-Sample Unbiased Estimator -/

section Estimators

private def finSumAddEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) where
  toFun
    | Sum.inl t => ⟨t.1, by omega⟩
    | Sum.inr t => ⟨t.1 + a, by omega⟩
  invFun t := if h : t.1 < a then Sum.inl ⟨t.1, h⟩ else Sum.inr ⟨t.1 - a, by omega⟩
  left_inv x := by
    cases x with
    | inl t =>
      dsimp only
      simp [t.isLt]
    | inr t =>
      dsimp only
      have hnot : ¬ (t.1 + a < a) := by omega
      simp [hnot]
  right_inv t := by
    dsimp only
    have ht := t.isLt
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp; omega)

private def splitAddEquiv (a b : ℕ) {α : Type*} :
    (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun seq := (fun t ↦ seq ⟨t.1, by omega⟩, fun t ↦ seq ⟨t.1 + a, by omega⟩)
  invFun p t := if h : t.1 < a then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - a, by omega⟩
  left_inv seq := by
    ext t
    dsimp only
    have ht := t.isLt
    split_ifs with h
    · rfl
    · congr 1
      exact Fin.ext (by dsimp; omega)
  right_inv p := by
    ext t
    · dsimp only
      simp [t.isLt]
    · dsimp only
      have hnot : ¬ (t.1 + a < a) := by omega
      simp [hnot]

private lemma sampleExpectation_add_mul {a b n m : ℕ} (F : PMF (Fin n × Fin m))
    (g₁ : (Fin a → Fin n × Fin m) → ℝ) (g₂ : (Fin b → Fin n × Fin m) → ℝ) :
    sampleExpectation (a + b) F
        (fun seq ↦ g₁ (fun t : Fin a ↦ seq ⟨t.1, by omega⟩) *
          g₂ (fun t : Fin b ↦ seq ⟨t.1 + a, by omega⟩)) =
      sampleExpectation a F g₁ * sampleExpectation b F g₂ := by
  rw [sampleExpectation_def]
  have hsum :
      (∑ seq : Fin (a + b) → Fin n × Fin m,
        (∏ t : Fin (a + b), jointMatrix F (seq t).1 (seq t).2) *
          (g₁ (fun t : Fin a ↦ seq ⟨t.1, by omega⟩) *
            g₂ (fun t : Fin b ↦ seq ⟨t.1 + a, by omega⟩))) =
      ∑ p : (Fin a → Fin n × Fin m) × (Fin b → Fin n × Fin m),
        ((∏ t : Fin a, jointMatrix F (p.1 t).1 (p.1 t).2) * g₁ p.1) *
          ((∏ t : Fin b, jointMatrix F (p.2 t).1 (p.2 t).2) * g₂ p.2) := by
    refine Fintype.sum_equiv (splitAddEquiv a b) _ _ fun seq ↦ ?_
    have hprod :
        (∏ t : Fin (a + b), jointMatrix F (seq t).1 (seq t).2) =
          (∏ t : Fin a, jointMatrix F ((splitAddEquiv a b seq).1 t).1
              ((splitAddEquiv a b seq).1 t).2) *
            (∏ t : Fin b, jointMatrix F ((splitAddEquiv a b seq).2 t).1
              ((splitAddEquiv a b seq).2 t).2) := by
      rw [← Fintype.prod_equiv (finSumAddEquiv a b)
        (fun x ↦ jointMatrix F (seq (finSumAddEquiv a b x)).1 (seq (finSumAddEquiv a b x)).2)
        (fun t ↦ jointMatrix F (seq t).1 (seq t).2) (fun _ ↦ rfl)]
      rw [Fintype.prod_sum_type]
      rfl
    have h1 : (splitAddEquiv a b seq).1 = fun t : Fin a ↦ seq ⟨t.1, by omega⟩ := rfl
    have h2 : (splitAddEquiv a b seq).2 = fun t : Fin b ↦ seq ⟨t.1 + a, by omega⟩ := rfl
    rw [hprod, h1, h2]
    ring
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sampleExpectation_def, sampleExpectation_def]

/-- 2-sample unbiased estimator for the marginal-imbalance factor (`app-fixed-sample-proofs.tex`):
$1 + (\mathbf{1}[I_1 = 0] - \mathbf{1}[I_1 = 1])(\mathbf{1}[I_2 = 0] - \mathbf{1}[I_2 = 1]) +
(\mathbf{1}[J_1 = 0] - \mathbf{1}[J_1 = 1])(\mathbf{1}[J_2 = 0] - \mathbf{1}[J_2 = 1])$. -/
def twoSampleMarginalEstimator (seq : Fin 2 → Fin 2 × Fin 2) : ℝ :=
  let r (t : Fin 2) : ℝ := if (seq t).1 = 0 then 1 else -1
  let c (t : Fin 2) : ℝ := if (seq t).2 = 0 then 1 else -1
  1 + r 0 * r 1 + c 0 * c 1

lemma twoSampleMarginalEstimator_def (seq : Fin 2 → Fin 2 × Fin 2) :
    twoSampleMarginalEstimator seq =
      1 + (if (seq 0).1 = 0 then (1 : ℝ) else -1) * (if (seq 1).1 = 0 then 1 else -1) +
        (if (seq 0).2 = 0 then (1 : ℝ) else -1) * (if (seq 1).2 = 0 then 1 else -1) :=
  (rfl)

private lemma sampleExpectation_one_eq (F : PMF (Fin 2 × Fin 2)) (f : Fin 2 × Fin 2 → ℝ) :
    sampleExpectation 1 F (fun s ↦ f (s 0)) =
      ∑ p : Fin 2 × Fin 2, jointMatrix F p.1 p.2 * f p := by
  rw [sampleExpectation_def]
  let e : (Fin 1 → Fin 2 × Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun s ↦ s 0
      invFun := fun p _ ↦ p
      left_inv := fun s ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  simp [e]

private lemma sampleExpectation_two_prod (F : PMF (Fin 2 × Fin 2)) (f : Fin 2 × Fin 2 → ℝ) :
    sampleExpectation 2 F (fun seq ↦ f (seq 0) * f (seq 1)) =
      (∑ p : Fin 2 × Fin 2, jointMatrix F p.1 p.2 * f p) ^ 2 := by
  have h := sampleExpectation_add_mul (a := 1) (b := 1) F
    (fun s ↦ f (s 0)) (fun s ↦ f (s 0))
  have hfun :
      (fun seq : Fin 2 → Fin 2 × Fin 2 ↦ f (seq 0) * f (seq 1)) =
        (fun seq : Fin (1 + 1) → Fin 2 × Fin 2 ↦
          f (seq ⟨(0 : Fin 1).1, by omega⟩) * f (seq ⟨(0 : Fin 1).1 + 1, by omega⟩)) := rfl
  rw [hfun, h, sampleExpectation_one_eq, sq]

/-- The 2-sample estimator `twoSampleMarginalEstimator` is an unbiased estimator of
`marginalFactor` (`app-fixed-sample-proofs.tex`). -/
theorem isUnbiasedEstimator_twoSampleMarginalEstimator :
    IsUnbiasedEstimator twoSampleMarginalEstimator marginalFactor := by
  rw [isUnbiasedEstimator_iff]
  intro F
  let rf : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
  let cf : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else -1
  have hfun : twoSampleMarginalEstimator =
      fun seq ↦ (1 + rf (seq 0) * rf (seq 1)) + cf (seq 0) * cf (seq 1) := by
    funext seq
    exact twoSampleMarginalEstimator_def seq
  rw [hfun, sampleExpectation_add, sampleExpectation_add, sampleExpectation_const,
    sampleExpectation_two_prod, sampleExpectation_two_prod, marginalFactor_def]
  have hrf : (∑ p : Fin 2 × Fin 2, jointMatrix F p.1 p.2 * rf p) =
      jointMatrix F 0 0 + jointMatrix F 0 1 - jointMatrix F 1 0 - jointMatrix F 1 1 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, rf]
    ring
  have hcf : (∑ p : Fin 2 × Fin 2, jointMatrix F p.1 p.2 * cf p) =
      jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, cf]
    ring
  rw [hrf, hcf]

/-- Six-sample mutual information estimator: multiply Kong's
4-sample binary DMI estimator on the first 4 samples `(seq 0, ..., seq 3)` by the 2-sample
marginal estimator on the last 2 samples `(seq 4, seq 5)`. (Step (1) of `Definition 50` in
`app-fixed-sample-proofs.tex` writes `(X_1, ..., X_6)` as a minor typographical slip for the
first 4 samples `(X_1, ..., X_4)`.) -/
def sixSampleEstimator (seq : Fin 6 → Fin 2 × Fin 2) : ℝ :=
  kongEstimatorBinary 2 (fun t : Fin 4 ↦ seq ⟨t.1, by omega⟩) *
    twoSampleMarginalEstimator (fun t : Fin 2 ↦ seq ⟨t.1 + 4, by omega⟩)

lemma sixSampleEstimator_def (seq : Fin 6 → Fin 2 × Fin 2) :
    sixSampleEstimator seq =
      kongEstimatorBinary 2 (fun t : Fin 4 ↦ seq ⟨t.1, by omega⟩) *
        twoSampleMarginalEstimator (fun t : Fin 2 ↦ seq ⟨t.1 + 4, by omega⟩) :=
  (rfl)

/-- `sixSampleEstimator` is a 6-sample unbiased estimator of `sixSampleMI`. -/
theorem isUnbiasedEstimator_sixSampleEstimator :
    IsUnbiasedEstimator sixSampleEstimator sixSampleMI := by
  rw [isUnbiasedEstimator_iff]
  intro F
  have hkong := (isUnbiasedEstimator_iff _ _).mp
    (isUnbiasedEstimator_kongEstimatorBinary (r := 2) le_rfl) F
  have hmarg := (isUnbiasedEstimator_iff _ _).mp
    isUnbiasedEstimator_twoSampleMarginalEstimator F
  rw [sixSampleMI_eq_dmiNormalized_mul_marginalFactor, hkong, hmarg]
  have h := sampleExpectation_add_mul (a := 4) (b := 2) F
    (kongEstimatorBinary 2) twoSampleMarginalEstimator
  have hfun :
      (fun seq : Fin (4 + 2) → Fin 2 × Fin 2 ↦
        kongEstimatorBinary 2 (fun t : Fin 4 ↦ seq ⟨t.1, by omega⟩) *
          twoSampleMarginalEstimator (fun t : Fin 2 ↦ seq ⟨t.1 + 4, by omega⟩)) =
      sixSampleEstimator :=
    funext fun seq ↦ (sixSampleEstimator_def seq).symm
  rw [hfun] at h
  exact h.symm

end Estimators

/-! ### Differentiability, Data Processing Inequality, and Non-Uniqueness -/

section NonUniqueness

private def coordCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coordCLM_apply (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    coordCLM i j M = M i j :=
  rfl

private lemma hasFDerivAt_coord (i j : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X i j) (coordCLM i j) M :=
  (coordCLM i j).hasFDerivAt

private lemma differentiableAt_sixSampleMI_ext (M : Matrix (Fin 2) (Fin 2) ℝ) :
    DifferentiableAt ℝ sixSampleMIExt M := by
  have h00 := hasFDerivAt_coord 0 0 M
  have h01 := hasFDerivAt_coord 0 1 M
  have h10 := hasFDerivAt_coord 1 0 M
  have h11 := hasFDerivAt_coord 1 1 M
  have hdet : HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X.det)
      ((M 0 0 • coordCLM 1 1 + M 1 1 • coordCLM 0 0) -
        (M 0 1 • coordCLM 1 0 + M 1 0 • coordCLM 0 1)) M := by
    have h : HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0 * X 1 1 - X 0 1 * X 1 0) _ M :=
      (h00.mul h11).sub (h01.mul h10)
    have hfun : (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0 * X 1 1 - X 0 1 * X 1 0) =
        fun X ↦ X.det := funext fun X ↦ (Matrix.det_fin_two X).symm
    rwa [hfun] at h
  have hdet2 : HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ 16 * X.det ^ 2) _ M :=
    (hdet.pow 2).const_mul 16
  have hS : HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0 + X 0 1 + X 1 0 + X 1 1) _ M :=
    ((h00.add h01).add h10).add h11
  have hR : HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0 + X 0 1 - X 1 0 - X 1 1) _ M :=
    ((h00.add h01).sub h10).sub h11
  have hC : HasFDerivAt (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0 + X 1 0 - X 0 1 - X 1 1) _ M :=
    ((h00.add h10).sub h01).sub h11
  have hQ : HasFDerivAt
      (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        (X 0 0 + X 0 1 + X 1 0 + X 1 1) ^ 2 +
          (X 0 0 + X 0 1 - X 1 0 - X 1 1) ^ 2 +
          (X 0 0 + X 1 0 - X 0 1 - X 1 1) ^ 2) _ M :=
    ((hS.pow 2).add (hR.pow 2)).add (hC.pow 2)
  have hfull : HasFDerivAt
      (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
        16 * X.det ^ 2 *
          ((X 0 0 + X 0 1 + X 1 0 + X 1 1) ^ 2 +
            (X 0 0 + X 0 1 - X 1 0 - X 1 1) ^ 2 +
            (X 0 0 + X 1 0 - X 0 1 - X 1 1) ^ 2)) _ M :=
    hdet2.mul hQ
  have heq : (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
      16 * X.det ^ 2 *
        ((X 0 0 + X 0 1 + X 1 0 + X 1 1) ^ 2 +
          (X 0 0 + X 0 1 - X 1 0 - X 1 1) ^ 2 +
          (X 0 0 + X 1 0 - X 0 1 - X 1 1) ^ 2)) = sixSampleMIExt :=
    funext fun X ↦ (sixSampleMI_ext_def X).symm
  rw [heq] at hfull
  exact hfull.differentiableAt

/-- The homogeneous degree-6 extension `sixSampleMIExt` is everywhere Fréchet differentiable. -/
theorem differentiable_sixSampleMI_ext : Differentiable ℝ sixSampleMIExt :=
  differentiableAt_sixSampleMI_ext

/-- Directional derivative of `sixSampleMIExt` along `colShiftDir (jointMatrix F)` in completed-
square form (`app-fixed-sample-proofs.tex`). -/
theorem fderiv_sixSampleMI_ext_colShiftDir (F : PMF (Fin 2 × Fin 2)) :
    fderiv ℝ sixSampleMIExt (jointMatrix F) (colShiftDir (jointMatrix F)) =
      32 * (jointMatrix F).det ^ 2 *
        (-(jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1) ^ 2 -
          7 / 8 - 8 * (jointMatrix F 0 0 + jointMatrix F 0 1 - 5 / 8) ^ 2) := by
  set M := jointMatrix F
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • colShiftDir M) (colShiftDir M) 0 := by
    have hL := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (colShiftDir M)).hasFDerivAt (x := (0 : ℝ))
    have hfun : ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight (colShiftDir M)) =
        fun s : ℝ ↦ s • colShiftDir M := funext fun _ ↦ rfl
    simpa [hfun, one_smul] using hL.hasDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ M + s • colShiftDir M) (colShiftDir M) 0 :=
    hsmul.const_add M
  have hfd₀ := (differentiable_sixSampleMI_ext
    (M + (0 : ℝ) • colShiftDir M)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hfd : HasDerivAt (fun s : ℝ ↦ sixSampleMIExt (M + s • colShiftDir M))
      (fderiv ℝ sixSampleMIExt M (colShiftDir M)) 0 := by
    rw [zero_smul, add_zero] at hfd₀
    exact hfd₀
  have hc : ∀ (c d : ℝ), HasDerivAt (fun s : ℝ ↦ c + s * d) d 0 := fun c d ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have h00 : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 0 0) (M 1 0) 0 := by
    simpa [colShiftDir_def] using hc (M 0 0) (M 1 0)
  have h01 : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 0 1) (M 1 1) 0 := by
    simpa [colShiftDir_def] using hc (M 0 1) (M 1 1)
  have h10 : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 1 0) (-M 1 0) 0 := by
    simpa [colShiftDir_def] using hc (M 1 0) (-M 1 0)
  have h11 : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 1 1) (-M 1 1) 0 := by
    simpa [colShiftDir_def] using hc (M 1 1) (-M 1 1)
  have hdet : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M).det)
      (-(M.det)) 0 := by
    have h1 := (h00.fun_mul h11).fun_sub (h01.fun_mul h10)
    have hfun : (fun s : ℝ ↦
        (M + s • colShiftDir M) 0 0 * (M + s • colShiftDir M) 1 1 -
        (M + s • colShiftDir M) 0 1 * (M + s • colShiftDir M) 1 0) =
        fun s : ℝ ↦ (M + s • colShiftDir M).det :=
      funext fun s ↦ (Matrix.det_fin_two _).symm
    rw [hfun] at h1
    convert h1 using 1
    simp [Matrix.det_fin_two]
    ring
  have hdet2 : HasDerivAt (fun s : ℝ ↦ 16 * (M + s • colShiftDir M).det ^ 2)
      (16 * (↑2 * M.det ^ (2 - 1) * -(M.det))) 0 := by
    simpa using (hdet.fun_pow 2).const_mul 16
  have hS : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 0 0 +
      (M + s • colShiftDir M) 0 1 + (M + s • colShiftDir M) 1 0 +
      (M + s • colShiftDir M) 1 1) (M 1 0 + M 1 1 + -M 1 0 + -M 1 1) 0 :=
    ((h00.fun_add h01).fun_add h10).fun_add h11
  have hR : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 0 0 +
      (M + s • colShiftDir M) 0 1 - (M + s • colShiftDir M) 1 0 -
      (M + s • colShiftDir M) 1 1) (M 1 0 + M 1 1 - -M 1 0 - -M 1 1) 0 :=
    ((h00.fun_add h01).fun_sub h10).fun_sub h11
  have hC : HasDerivAt (fun s : ℝ ↦ (M + s • colShiftDir M) 0 0 +
      (M + s • colShiftDir M) 1 0 - (M + s • colShiftDir M) 0 1 -
      (M + s • colShiftDir M) 1 1) (M 1 0 + -M 1 0 - M 1 1 - -M 1 1) 0 :=
    ((h00.fun_add h10).fun_sub h01).fun_sub h11
  have hQ : HasDerivAt (fun s : ℝ ↦
      ((M + s • colShiftDir M) 0 0 + (M + s • colShiftDir M) 0 1 +
        (M + s • colShiftDir M) 1 0 + (M + s • colShiftDir M) 1 1) ^ 2 +
      ((M + s • colShiftDir M) 0 0 + (M + s • colShiftDir M) 0 1 -
        (M + s • colShiftDir M) 1 0 - (M + s • colShiftDir M) 1 1) ^ 2 +
      ((M + s • colShiftDir M) 0 0 + (M + s • colShiftDir M) 1 0 -
        (M + s • colShiftDir M) 0 1 - (M + s • colShiftDir M) 1 1) ^ 2) _ 0 :=
    ((hS.fun_pow 2).fun_add (hR.fun_pow 2)).fun_add (hC.fun_pow 2)
  have hmul := hdet2.fun_mul hQ
  have heq : (fun s : ℝ ↦
      16 * (M + s • colShiftDir M).det ^ 2 *
        (((M + s • colShiftDir M) 0 0 + (M + s • colShiftDir M) 0 1 +
          (M + s • colShiftDir M) 1 0 + (M + s • colShiftDir M) 1 1) ^ 2 +
        ((M + s • colShiftDir M) 0 0 + (M + s • colShiftDir M) 0 1 -
          (M + s • colShiftDir M) 1 0 - (M + s • colShiftDir M) 1 1) ^ 2 +
        ((M + s • colShiftDir M) 0 0 + (M + s • colShiftDir M) 1 0 -
          (M + s • colShiftDir M) 0 1 - (M + s • colShiftDir M) 1 1) ^ 2)) =
      fun s : ℝ ↦ sixSampleMIExt (M + s • colShiftDir M) :=
    funext fun s ↦ (sixSampleMI_ext_def _).symm
  rw [heq] at hmul
  rw [hfd.unique hmul]
  have hsum := sum_jointMatrix_fin_two F
  have h11_eq : M 1 1 = 1 - M 0 0 - M 0 1 - M 1 0 := by linarith
  simp only [zero_smul, add_zero, Nat.add_one_sub_one, pow_one, Matrix.det_fin_two, h11_eq]
  ring

lemma fderiv_sixSampleMI_ext_colShiftDir_nonpos (F : PMF (Fin 2 × Fin 2)) :
    fderiv ℝ sixSampleMIExt (jointMatrix F) (colShiftDir (jointMatrix F)) ≤ 0 := by
  rw [fderiv_sixSampleMI_ext_colShiftDir F]
  have hdet : 0 ≤ 32 * (jointMatrix F).det ^ 2 := by positivity
  have hfac :
      -(jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1) ^ 2 -
        7 / 8 - 8 * (jointMatrix F 0 0 + jointMatrix F 0 1 - 5 / 8) ^ 2 ≤ 0 := by
    nlinarith [
      sq_nonneg (jointMatrix F 0 0 + jointMatrix F 1 0 - jointMatrix F 0 1 - jointMatrix F 1 1),
      sq_nonneg (jointMatrix F 0 0 + jointMatrix F 0 1 - 5 / 8)]
  exact mul_nonpos_of_nonneg_of_nonpos hdet hfac

/-- `sixSampleMI` satisfies the mutual information axioms. -/
theorem isMutualInformation_sixSampleMI : IsMutualInformation sixSampleMI := by
  have hrow_dpi :
      ∀ (F : PMF (Fin 2 × Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsColStochasticRect S),
        sixSampleMI (rowGarble S hS F) ≤ sixSampleMI F := by
    have hiff := binary_alphabet_row_dpi_iff_deriv sixSampleMIExt differentiable_sixSampleMI_ext
    have h_ext :
        ∀ (F : PMF (Fin 2 × Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsColStochasticRect S),
          sixSampleMIExt (jointMatrix (rowGarble S hS F)) ≤ sixSampleMIExt (jointMatrix F) :=
      hiff.mpr ⟨fun F σ ↦ by
          rw [← sixSampleMI_eq_ext, ← sixSampleMI_eq_ext]
          exact sixSampleMI_rowPerm σ F,
        fderiv_sixSampleMI_ext_colShiftDir_nonpos⟩
    intro F S hS
    rw [sixSampleMI_eq_ext, sixSampleMI_eq_ext]
    exact h_ext F S hS
  rw [isMutualInformation_iff]
  refine ⟨hrow_dpi, fun F T hT ↦ ?_, fun F hF ↦ ?_⟩
  · have h := hrow_dpi (transposePMF F) Tᵀ ((transpose_isColStochasticRect_iff T).mpr hT)
    rw [← transposePMF_colGarble, sixSampleMI_transposePMF, sixSampleMI_transposePMF] at h
    exact h
  · have hdmi0 : dmiNormalized F = 0 :=
      ((isMutualInformation_iff dmiNormalized).mp isMutualInformation_dmiNormalized).2.2 F hF
    rw [sixSampleMI_eq_dmiNormalized_mul_marginalFactor, hdmi0, zero_mul]

/-- `sixSampleMI` is not a scalar multiple of binary normalized DMI `dmiNormalized`. -/
theorem sixSampleMI_not_scalar_multiple_dmiNormalized :
    ¬ ∃ c : ℝ, ∀ F : PMF (Fin 2 × Fin 2), sixSampleMI F = c * dmiNormalized F := by
  rintro ⟨c, hc⟩
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  have hM₁ : IsJointMatrix M₁ := by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [M₁]
    · simp [Fin.sum_univ_two, M₁]
      norm_num
  let F₁ : PMF (Fin 2 × Fin 2) := ofJointMatrix M₁ hM₁
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 0; 0, 1 / 4]
  have hM₂ : IsJointMatrix M₂ := by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [M₂]
    · simp [Fin.sum_univ_two, M₂]
      norm_num
  let F₂ : PMF (Fin 2 × Fin 2) := ofJointMatrix M₂ hM₂
  have h1 := hc F₁
  have h2 := hc F₂
  have hd1 : dmiNormalized F₁ = 1 := by
    rw [dmiNormalized_def, dmi_def, jointMatrix_ofJointMatrix, Matrix.det_fin_two]
    simp [M₁]
    norm_num
  have hs1 : sixSampleMI F₁ = 1 := by
    rw [sixSampleMI_def, jointMatrix_ofJointMatrix, Matrix.det_fin_two]
    simp [M₁]
    norm_num
  have hd2 : dmiNormalized F₂ = 9 / 16 := by
    rw [dmiNormalized_def, dmi_def, jointMatrix_ofJointMatrix, Matrix.det_fin_two]
    simp [M₂]
    norm_num
  have hs2 : sixSampleMI F₂ = 27 / 32 := by
    rw [sixSampleMI_def, jointMatrix_ofJointMatrix, Matrix.det_fin_two]
    simp [M₂]
    norm_num
  rw [hd1, hs1] at h1
  rw [hd2, hs2] at h2
  linarith

/-- `sixSampleMI` is not a scalar multiple of unnormalized binary DMI `dmi`. -/
theorem sixSampleMI_not_scalar_multiple_dmi :
    ¬ ∃ c : ℝ, ∀ F : PMF (Fin 2 × Fin 2), sixSampleMI F = c * dmi F := by
  rintro ⟨c, hc⟩
  apply sixSampleMI_not_scalar_multiple_dmiNormalized
  refine ⟨c / 16, fun F ↦ ?_⟩
  rw [hc F, dmiNormalized_def]
  ring

/-- Non-uniqueness of DMI at 6 samples:
in a $2 \times 2$ action space, `sixSampleMI` is a mutual information, admits a 6-sample unbiased
estimator, and is not equal to DMI up to a scalar multiple. -/
theorem dmi_not_unique_at_six_samples :
    IsMutualInformation sixSampleMI ∧
      (∃ g : (Fin 6 → Fin 2 × Fin 2) → ℝ, IsUnbiasedEstimator g sixSampleMI) ∧
      (¬ ∃ c : ℝ, ∀ F : PMF (Fin 2 × Fin 2), sixSampleMI F = c * dmiNormalized F) :=
  ⟨isMutualInformation_sixSampleMI,
    ⟨sixSampleEstimator, isUnbiasedEstimator_sixSampleEstimator⟩,
    sixSampleMI_not_scalar_multiple_dmiNormalized⟩

end NonUniqueness

end

end Papers.arxiv_2608_16838

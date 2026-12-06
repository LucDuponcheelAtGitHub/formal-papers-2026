module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel

/-!
# Core Definitions for Stochastic Bidiagonal Factorizations of Markov Chains

Core semi-infinite and finite banded matrix algebra, leading principal truncations, positive
and stochastic bidiagonal factorizations, and Markov-chain generating functions for
*Spectral theory for Markov chains with transition matrix admitting a stochastic bidiagonal
factorization* (`arXiv:2601.10890`). All declarations are proved under standard Lean axioms.

## Main declarations

* Semi-infinite matrix algebra: `IsBanded`, `semiMul`, `semiOne`, `semiDiag`, `semiMulVec`,
  `semiVecMul`, `onesVec`, `semiPow`, `semiListProd`.
* Leading principal truncations: `truncMat`, `truncMat_semiMul_of_lower`,
  `truncMat_semiMul_of_upper`, `truncMat_semiPow_eq_pow`.
* Bidiagonal matrices & factorizations: `lowerBidiag`, `upperBidiag`, `unitLowerBidiagSemi`,
  `unitUpperBidiagSemi`, `IsPosLowerBidiag`, `IsPosUpperBidiag`, `IsNormPosLowerBidiag`,
  `IsNormPosUpperBidiag`, `IsFinPosLowerBidiag`, `IsFinPosUpperBidiag`,
  `IsFinNormPosLowerBidiag`, `IsFinNormPosUpperBidiag`, `PosBidiagFactorization`,
  `NormPosBidiagFactorization`, `StochBidiagFactorization`, `FinPosBidiagFactorization`,
  `FinNormPosBidiagFactorization`, `FinStochBidiagFactorization`.
* Markov bridge & generating functions: `isStochasticMatrix_iff_kernel`, `matrixPow_eq_pow`,
  `firstPassageEvent`, `firstPassageProb`, `transGenFun`, `firstPassageGenFun`.
-/

@[expose] public section

namespace Papers.arxiv_2601_10890

open ProbabilityTheory MeasureTheory Function
open scoped BigOperators ENNReal

/-! ### 1. Semi-infinite banded and row-finite matrix operations -/

/-- A semi-infinite real matrix `T : ℕ → ℕ → ℝ` is `(p, q)`-banded if `T i j = 0` whenever
`j + p < i` or `i + q < j`. -/
def IsBanded (p q : ℕ) (T : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, (j + p < i ∨ i + q < j) → T i j = 0
theorem isBanded_def (p q : ℕ) (T : ℕ → ℕ → ℝ) :
    IsBanded p q T = ∀ i j, (j + p < i ∨ i + q < j) → T i j = 0 := rfl
theorem isBanded_iff {p q : ℕ} {T : ℕ → ℕ → ℝ} :
    IsBanded p q T ↔ ∀ i j, (j + p < i ∨ i + q < j) → T i j = 0 := Iff.rfl
theorem IsBanded.eq_zero_of_add_lt_left {p q : ℕ} {T : ℕ → ℕ → ℝ} (hT : IsBanded p q T)
    {i j : ℕ} (h : j + p < i) : T i j = 0 := hT i j (Or.inl h)
theorem IsBanded.eq_zero_of_add_lt_right {p q : ℕ} {T : ℕ → ℕ → ℝ} (hT : IsBanded p q T)
    {i j : ℕ} (h : i + q < j) : T i j = 0 := hT i j (Or.inr h)
theorem IsBanded.isRowFiniteMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ} (hT : IsBanded p q T) :
    Kernel.IsRowFiniteMatrix T := fun i ↦
  (Set.finite_Iic (i + q)).subset fun j hj ↦ by
    change j ≤ i + q; by_contra hlt; exact hj (hT.eq_zero_of_add_lt_right (Nat.lt_of_not_ge hlt))
theorem tsum_mul_eq_sum_of_isRowFiniteMatrix {A : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (f : ℕ → ℝ) (i : ℕ) : ∑' k, A i k * f k = ∑ k ∈ (hA i).toFinset, A i k * f k :=
  tsum_eq_sum fun k hk ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hk; simp [hk]

/-- Product of two semi-infinite real matrices via `tsum`. -/
noncomputable def semiMul (A B : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑' k, A i k * B k j
theorem semiMul_def (A B : ℕ → ℕ → ℝ) : semiMul A B = fun i j ↦ ∑' k, A i k * B k j := rfl
@[simp] theorem semiMul_apply (A B : ℕ → ℕ → ℝ) (i j : ℕ) :
    semiMul A B i j = ∑' k, A i k * B k j := rfl

/-- Semi-infinite identity matrix. -/
def semiOne (i j : ℕ) : ℝ := if i = j then 1 else 0
theorem semiOne_def : semiOne = fun i j ↦ if i = j then 1 else 0 := rfl
@[simp] theorem semiOne_apply (i j : ℕ) : semiOne i j = if i = j then 1 else 0 := rfl
theorem isBanded_semiOne : IsBanded 0 0 semiOne := fun i j hij ↦ by simp [show i ≠ j by omega]
theorem isRowFiniteMatrix_semiOne : Kernel.IsRowFiniteMatrix semiOne :=
  isBanded_semiOne.isRowFiniteMatrix
theorem isStochasticMatrix_semiOne : Kernel.IsStochasticMatrix semiOne := by
  refine ⟨fun i j ↦ by simp only [semiOne_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  rw [show semiOne i = fun j ↦ if j = i then (1 : ℝ) else 0 from
    funext fun j ↦ by simp [semiOne_apply, eq_comm]]
  exact ⟨(hasSum_ite_eq i (1 : ℝ)).summable, (hasSum_ite_eq i (1 : ℝ)).tsum_eq⟩

/-- Semi-infinite diagonal matrix `δ(v)` with diagonal entries `v`. -/
def semiDiag (v : ℕ → ℝ) (i j : ℕ) : ℝ := if i = j then v i else 0
theorem semiDiag_def (v : ℕ → ℝ) : semiDiag v = fun i j ↦ if i = j then v i else 0 := rfl
@[simp] theorem semiDiag_apply (v : ℕ → ℝ) (i j : ℕ) :
    semiDiag v i j = if i = j then v i else 0 := rfl
theorem isBanded_semiDiag (v : ℕ → ℝ) : IsBanded 0 0 (semiDiag v) := fun i j hij ↦ by
  simp [show i ≠ j by omega]
theorem isRowFiniteMatrix_semiDiag (v : ℕ → ℝ) : Kernel.IsRowFiniteMatrix (semiDiag v) :=
  (isBanded_semiDiag v).isRowFiniteMatrix

/-- Right action of a semi-infinite matrix on a column vector `v : ℕ → ℝ`. -/
noncomputable def semiMulVec (A : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := ∑' j, A i j * v j
theorem semiMulVec_def (A : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :
    semiMulVec A v = fun i ↦ ∑' j, A i j * v j := rfl
@[simp] theorem semiMulVec_apply (A : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (i : ℕ) :
    semiMulVec A v i = ∑' j, A i j * v j := rfl

/-- Left action of a row vector `v : ℕ → ℝ` on a semi-infinite matrix. -/
noncomputable def semiVecMul (v : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (j : ℕ) : ℝ := ∑' i, v i * A i j
theorem semiVecMul_def (v : ℕ → ℝ) (A : ℕ → ℕ → ℝ) :
    semiVecMul v A = fun j ↦ ∑' i, v i * A i j := rfl
@[simp] theorem semiVecMul_apply (v : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (j : ℕ) :
    semiVecMul v A j = ∑' i, v i * A i j := rfl

/-- The all-ones semi-infinite vector `e`. -/
def onesVec : ℕ → ℝ := fun _ ↦ 1
theorem onesVec_def : onesVec = fun _ ↦ 1 := rfl
@[simp] theorem onesVec_apply (i : ℕ) : onesVec i = 1 := rfl

@[simp] theorem semiOne_mul (A : ℕ → ℕ → ℝ) : semiMul semiOne A = A := by
  ext i j; simp [semiMul_apply, semiOne_apply, ite_mul, tsum_ite_eq']
@[simp] theorem semiMul_one (A : ℕ → ℕ → ℝ) : semiMul A semiOne = A := by
  ext i j; simp [semiMul_apply, semiOne_apply, mul_ite, tsum_ite_eq]
theorem semiDiag_mul (v : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (i j : ℕ) :
    semiMul (semiDiag v) A i j = v i * A i j := by
  simp [semiMul_apply, semiDiag_apply, ite_mul, tsum_ite_eq']
theorem semiMul_diag (A : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (i j : ℕ) :
    semiMul A (semiDiag v) i j = A i j * v j := by
  simp [semiMul_apply, semiDiag_apply, mul_ite, tsum_ite_eq]
theorem semiDiag_mul_semiDiag (v w : ℕ → ℝ) :
    semiMul (semiDiag v) (semiDiag w) = semiDiag (fun i ↦ v i * w i) := by
  ext i j; rw [semiDiag_mul, semiDiag_apply, semiDiag_apply]; split_ifs <;> simp

private lemma biUnion_support_zero {A B : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (hB : Kernel.IsRowFiniteMatrix B) (i : ℕ) {k l : ℕ}
    (hl : l ∉ (hA i).toFinset.biUnion fun m ↦ (hB m).toFinset) : A i k * B k l = 0 := by
  by_cases hk : A i k = 0
  · simp [hk]
  · by_cases hBl : B k l = 0
    · simp [hBl]
    · exact (hl (Finset.mem_biUnion.mpr ⟨k, (Set.Finite.mem_toFinset (hA i)).mpr hk,
        (Set.Finite.mem_toFinset (hB k)).mpr hBl⟩)).elim

theorem semiMul_isRowFiniteMatrix {A B : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (hB : Kernel.IsRowFiniteMatrix B) : Kernel.IsRowFiniteMatrix (semiMul A B) := by
  classical
  intro i
  refine ((hA i).toFinset.biUnion fun k ↦ (hB k).toFinset).finite_toSet.subset fun l hl ↦ ?_
  by_contra hlU; apply hl; rw [semiMul_apply]
  exact (tsum_congr fun k ↦ biUnion_support_zero hA hB i hlU).trans tsum_zero

theorem semiMul_isBanded {p₁ q₁ p₂ q₂ : ℕ} {A B : ℕ → ℕ → ℝ}
    (hA : IsBanded p₁ q₁ A) (hB : IsBanded p₂ q₂ B) :
    IsBanded (p₁ + p₂) (q₁ + q₂) (semiMul A B) := fun i j hij ↦ by
  rw [semiMul_apply]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rcases hij with hlt | hgt
  · if hk : k + p₁ < i then simp [hA.eq_zero_of_add_lt_left hk]
    else simp [hB.eq_zero_of_add_lt_left (by omega : j + p₂ < k)]
  · if hk : i + q₁ < k then simp [hA.eq_zero_of_add_lt_right hk]
    else simp [hB.eq_zero_of_add_lt_right (by omega : k + q₂ < j)]

theorem semiMul_assoc {A B C : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (hB : Kernel.IsRowFiniteMatrix B) : semiMul (semiMul A B) C = semiMul A (semiMul B C) := by
  classical
  ext i j
  let s : Finset ℕ := (hA i).toFinset
  let U : Finset ℕ := s.biUnion fun k ↦ (hB k).toFinset
  have hLHS : semiMul (semiMul A B) C i j = ∑ l ∈ U, (∑ k ∈ s, A i k * B k l) * C l j := by
    rw [semiMul_apply, tsum_eq_sum (s := U)]
    · exact Finset.sum_congr rfl fun l _ ↦ by
        rw [semiMul_apply, tsum_mul_eq_sum_of_isRowFiniteMatrix hA]
    · intro l hlU
      rw [show semiMul A B i l = 0 from
        (tsum_congr fun k ↦ biUnion_support_zero hA hB i hlU).trans tsum_zero, zero_mul]
  have hRHS : semiMul A (semiMul B C) i j = ∑ k ∈ s, A i k * ∑ l ∈ U, B k l * C l j := by
    rw [semiMul_apply, tsum_mul_eq_sum_of_isRowFiniteMatrix hA]
    refine Finset.sum_congr rfl fun k hks ↦ ?_
    rw [semiMul_apply, tsum_eq_sum (s := U)]
    intro l hlU; if hBl : B k l = 0 then simp [hBl]
    else
      exact (hlU (Finset.mem_biUnion.mpr
        ⟨k, hks, (Set.Finite.mem_toFinset (hB k)).mpr hBl⟩)).elim
  rw [hLHS, hRHS]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

theorem semiMulVec_semiMul {A B : ℕ → ℕ → ℝ} (hA : Kernel.IsRowFiniteMatrix A)
    (hB : Kernel.IsRowFiniteMatrix B) (v : ℕ → ℝ) :
    semiMulVec (semiMul A B) v = semiMulVec A (semiMulVec B v) :=
  funext fun i ↦ by
    simpa [semiMul_apply, semiMulVec_apply] using
      congrFun (congrFun (semiMul_assoc hA hB (C := fun k _ ↦ v k)) i) 0

theorem isStochasticMatrix_iff_semiMulVec_ones {T : ℕ → ℕ → ℝ}
    (hT : Kernel.IsRowFiniteMatrix T) :
    Kernel.IsStochasticMatrix T ↔ (∀ i j, 0 ≤ T i j) ∧ semiMulVec T onesVec = onesVec := by
  rw [Kernel.isStochasticMatrix_iff]
  exact ⟨fun ⟨hnn, hrow⟩ ↦ ⟨hnn, funext fun i ↦ by simp [semiMulVec_apply, (hrow i).2]⟩,
    fun ⟨hnn, hones⟩ ↦ ⟨hnn, fun i ↦
      ⟨by simpa using Kernel.summable_mul_of_isRowFiniteMatrix hT onesVec i,
        by simpa [semiMulVec_apply] using congrFun hones i⟩⟩⟩

theorem semiMul_stochastic {A B : ℕ → ℕ → ℝ}
    (hA : Kernel.IsRowFiniteMatrix A) (hB : Kernel.IsRowFiniteMatrix B)
    (hAs : Kernel.IsStochasticMatrix A) (hBs : Kernel.IsStochasticMatrix B) :
    Kernel.IsStochasticMatrix (semiMul A B) := by
  rw [isStochasticMatrix_iff_semiMulVec_ones (semiMul_isRowFiniteMatrix hA hB)]
  refine ⟨fun i j ↦ tsum_nonneg fun k ↦ mul_nonneg (hAs.nonneg i k) (hBs.nonneg k j), ?_⟩
  rw [semiMulVec_semiMul hA hB onesVec, ((isStochasticMatrix_iff_semiMulVec_ones hB).mp hBs).2,
    ((isStochasticMatrix_iff_semiMulVec_ones hA).mp hAs).2]

/-- Powers of a semi-infinite real matrix defined recursively by `semiMul`. -/
noncomputable def semiPow (T : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => semiOne
  | k + 1 => semiMul (semiPow T k) T
@[simp] theorem semiPow_zero (T : ℕ → ℕ → ℝ) : semiPow T 0 = semiOne := rfl
theorem semiPow_succ_right (T : ℕ → ℕ → ℝ) (k : ℕ) :
    semiPow T (k + 1) = semiMul (semiPow T k) T := rfl
@[simp] theorem semiPow_one (T : ℕ → ℕ → ℝ) : semiPow T 1 = T := semiOne_mul T
theorem semiPow_isRowFiniteMatrix {T : ℕ → ℕ → ℝ} (hT : Kernel.IsRowFiniteMatrix T) :
    ∀ k, Kernel.IsRowFiniteMatrix (semiPow T k)
  | 0 => isRowFiniteMatrix_semiOne
  | k + 1 => semiMul_isRowFiniteMatrix (semiPow_isRowFiniteMatrix hT k) hT
theorem semiPow_isBanded {p q : ℕ} {T : ℕ → ℕ → ℝ} (hT : IsBanded p q T) :
    ∀ k, IsBanded (k * p) (k * q) (semiPow T k)
  | 0 => by simpa using isBanded_semiOne
  | k + 1 => by
    rw [semiPow_succ_right, Nat.succ_mul, Nat.succ_mul]
    exact semiMul_isBanded (semiPow_isBanded hT k) hT
theorem semiPow_succ_left {T : ℕ → ℕ → ℝ} (hT : Kernel.IsRowFiniteMatrix T) :
    ∀ k, semiPow T (k + 1) = semiMul T (semiPow T k)
  | 0 => by simp
  | k + 1 => by
    calc semiPow T (k + 2)
        = semiMul (semiPow T (k + 1)) T := rfl
      _ = semiMul (semiMul T (semiPow T k)) T := by rw [semiPow_succ_left hT k]
      _ = semiMul T (semiMul (semiPow T k) T) := semiMul_assoc hT (semiPow_isRowFiniteMatrix hT k)
      _ = semiMul T (semiPow T (k + 1)) := rfl
theorem semiPow_add {T : ℕ → ℕ → ℝ} (hT : Kernel.IsRowFiniteMatrix T) (m : ℕ) :
    ∀ n, semiPow T (m + n) = semiMul (semiPow T m) (semiPow T n)
  | 0 => by simp
  | n + 1 => by
    rw [← Nat.add_assoc, semiPow_succ_right, semiPow_add hT m n,
      semiMul_assoc (semiPow_isRowFiniteMatrix hT m) (semiPow_isRowFiniteMatrix hT n),
      ← semiPow_succ_right]
theorem semiPow_eq_matrixPow {T : ℕ → ℕ → ℝ} (hT : Kernel.IsStochasticMatrix T) :
    ∀ k, semiPow T k = Kernel.matrixPow T k
  | 0 => funext fun i ↦ funext fun j ↦ by
    rw [semiPow_zero, semiOne_apply, Kernel.matrixPow_zero_eq_ite]
  | k + 1 => funext fun i ↦ funext fun j ↦ by
    rw [semiPow_succ_right, semiMul_apply, semiPow_eq_matrixPow hT k,
      Kernel.matrixPow_succ_right hT]

/-- Product of a finite list of semi-infinite matrices via `semiMul`. -/
noncomputable def semiListProd : List (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ)
  | [] => semiOne
  | A :: l => semiMul A (semiListProd l)
@[simp] theorem semiListProd_nil : semiListProd [] = semiOne := rfl
@[simp] theorem semiListProd_cons (A : ℕ → ℕ → ℝ) (l : List (ℕ → ℕ → ℝ)) :
    semiListProd (A :: l) = semiMul A (semiListProd l) := rfl
theorem semiListProd_singleton (A : ℕ → ℕ → ℝ) : semiListProd [A] = A := semiMul_one A
theorem semiListProd_isRowFiniteMatrix :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, Kernel.IsRowFiniteMatrix A) →
      Kernel.IsRowFiniteMatrix (semiListProd l)
  | [], _ => isRowFiniteMatrix_semiOne
  | A :: l, hl => semiMul_isRowFiniteMatrix (hl A List.mem_cons_self)
      (semiListProd_isRowFiniteMatrix l fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
theorem semiListProd_append :
    ∀ (l₁ l₂ : List (ℕ → ℕ → ℝ)), (∀ A ∈ l₁, Kernel.IsRowFiniteMatrix A) →
      semiListProd (l₁ ++ l₂) = semiMul (semiListProd l₁) (semiListProd l₂)
  | [], _, _ => by simp
  | A :: l₁, l₂, hl₁ => by
    have hl₁' : ∀ B ∈ l₁, Kernel.IsRowFiniteMatrix B := fun B hB ↦ hl₁ B (List.mem_cons_of_mem A hB)
    rw [List.cons_append, semiListProd_cons, semiListProd_cons, semiListProd_append l₁ l₂ hl₁',
      semiMul_assoc (hl₁ A List.mem_cons_self) (semiListProd_isRowFiniteMatrix l₁ hl₁')]
theorem semiListProd_isBanded {p q : ℕ} :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, IsBanded p q A) →
      IsBanded (l.length * p) (l.length * q) (semiListProd l)
  | [], _ => by simpa using isBanded_semiOne
  | A :: l, hl => by
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul, Nat.add_comm (l.length * p),
      Nat.add_comm (l.length * q), semiListProd_cons]
    exact semiMul_isBanded (hl A List.mem_cons_self)
      (semiListProd_isBanded l fun B hB ↦ hl B (List.mem_cons_of_mem A hB))
theorem semiListProd_stochastic :
    ∀ (l : List (ℕ → ℕ → ℝ)), (∀ A ∈ l, Kernel.IsRowFiniteMatrix A) →
      (∀ A ∈ l, Kernel.IsStochasticMatrix A) → Kernel.IsStochasticMatrix (semiListProd l)
  | [], _, _ => isStochasticMatrix_semiOne
  | A :: l, hfin, hstoch =>
    semiMul_stochastic (hfin A List.mem_cons_self)
      (semiListProd_isRowFiniteMatrix l fun B hB ↦ hfin B (List.mem_cons_of_mem A hB))
      (hstoch A List.mem_cons_self)
      (semiListProd_stochastic l (fun B hB ↦ hfin B (List.mem_cons_of_mem A hB))
        (fun B hB ↦ hstoch B (List.mem_cons_of_mem A hB)))

/-! ### 2. Leading principal truncations -/

/-- Leading `(N + 1) × (N + 1)` principal truncation of a semi-infinite matrix `T`. -/
def truncMat (N : ℕ) (T : ℕ → ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦ T i.1 j.1
theorem truncMat_def (N : ℕ) (T : ℕ → ℕ → ℝ) : truncMat N T = fun i j ↦ T i.1 j.1 := rfl
@[simp] theorem truncMat_apply (N : ℕ) (T : ℕ → ℕ → ℝ) (i j : Fin (N + 1)) :
    truncMat N T i j = T i.1 j.1 := rfl
@[simp] theorem truncMat_semiOne (N : ℕ) : truncMat N semiOne = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]
theorem truncMat_semiDiag (N : ℕ) (v : ℕ → ℝ) :
    truncMat N (semiDiag v) = Matrix.diagonal (fun i : Fin (N + 1) ↦ v i.1) := by
  ext i j; simp [Matrix.diagonal_apply, Fin.ext_iff]
theorem truncMat_semiMul_of_lower (N : ℕ) {A B : ℕ → ℕ → ℝ} (hA : ∀ i j, i < j → A i j = 0) :
    truncMat N (semiMul A B) = truncMat N A * truncMat N B := by
  ext i j
  rw [truncMat_apply, semiMul_apply, Matrix.mul_apply, tsum_eq_sum (s := Finset.range (N + 1))]
  · simp_rw [truncMat_apply]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ A i.1 k * B k j.1) (N + 1)).symm
  · intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [hA i.1 k (lt_of_lt_of_le i.2 hk)]
theorem truncMat_semiMul_of_upper (N : ℕ) {A B : ℕ → ℕ → ℝ} (hB : ∀ i j, j < i → B i j = 0) :
    truncMat N (semiMul A B) = truncMat N A * truncMat N B := by
  ext i j
  rw [truncMat_apply, semiMul_apply, Matrix.mul_apply, tsum_eq_sum (s := Finset.range (N + 1))]
  · simp_rw [truncMat_apply]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ A i.1 k * B k j.1) (N + 1)).symm
  · intro k hk; rw [Finset.mem_range, not_lt] at hk; simp [hB k j.1 (lt_of_lt_of_le j.2 hk)]
theorem truncMat_semiPow_eq_pow {p q N : ℕ} {T : ℕ → ℕ → ℝ} (hT : IsBanded p q T) :
    ∀ (k : ℕ) {i j : Fin (N + 1)}, i.1 + k * q ≤ N →
      ((truncMat N T) ^ k) i j = semiPow T k i.1 j.1
  | 0, i, j, _ => by simp [Matrix.one_apply, Fin.ext_iff]
  | k + 1, i, j, hi => by
    rw [pow_succ', Matrix.mul_apply, semiPow_succ_left hT.isRowFiniteMatrix k, semiMul_apply,
      tsum_eq_sum (s := Finset.range (N + 1)), ← Fin.sum_univ_eq_sum_range]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      if hm : i.1 + q < m.1 then simp [hT.eq_zero_of_add_lt_right hm]
      else
        have hk : i.1 + (k + 1) * q = i.1 + q + k * q := by ring
        rw [truncMat_apply, truncMat_semiPow_eq_pow hT k (by omega : m.1 + k * q ≤ N)]
    · intro m hm; rw [Finset.mem_range, not_lt] at hm
      have hk : i.1 + q ≤ i.1 + (k + 1) * q :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left q (Nat.succ_pos k)) i.1
      simp [hT.eq_zero_of_add_lt_right (by omega : i.1 + q < m)]

/-! ### 3. Positive and stochastic bidiagonal matrices and factorizations -/

/-- Semi-infinite lower bidiagonal matrix with diagonal `d` and subdiagonal `s`. -/
def lowerBidiag (d s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then d i else if i = j + 1 then s j else 0
theorem lowerBidiag_def (d s : ℕ → ℝ) :
    lowerBidiag d s = fun i j ↦ if i = j then d i else if i = j + 1 then s j else 0 := rfl
@[simp] theorem lowerBidiag_apply (d s : ℕ → ℝ) (i j : ℕ) :
    lowerBidiag d s i j = if i = j then d i else if i = j + 1 then s j else 0 := rfl
theorem isBanded_lowerBidiag (d s : ℕ → ℝ) : IsBanded 1 0 (lowerBidiag d s) := fun i j hij ↦ by
  simp [show i ≠ j by omega, show i ≠ j + 1 by omega]

/-- Semi-infinite upper bidiagonal matrix with diagonal `d` and superdiagonal `u`. -/
def upperBidiag (d u : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then d i else if j = i + 1 then u i else 0
theorem upperBidiag_def (d u : ℕ → ℝ) :
    upperBidiag d u = fun i j ↦ if i = j then d i else if j = i + 1 then u i else 0 := rfl
@[simp] theorem upperBidiag_apply (d u : ℕ → ℝ) (i j : ℕ) :
    upperBidiag d u i j = if i = j then d i else if j = i + 1 then u i else 0 := rfl
theorem isBanded_upperBidiag (d u : ℕ → ℝ) : IsBanded 0 1 (upperBidiag d u) := fun i j hij ↦ by
  simp [show i ≠ j by omega, show j ≠ i + 1 by omega]

/-- Unit-diagonal semi-infinite lower bidiagonal matrix with subdiagonal `s`. -/
def unitLowerBidiagSemi (s : ℕ → ℝ) : ℕ → ℕ → ℝ := lowerBidiag (fun _ ↦ 1) s
theorem unitLowerBidiagSemi_def (s : ℕ → ℝ) :
    unitLowerBidiagSemi s = lowerBidiag (fun _ ↦ 1) s := rfl
@[simp] theorem unitLowerBidiagSemi_apply (s : ℕ → ℝ) (i j : ℕ) :
    unitLowerBidiagSemi s i j = if i = j then 1 else if i = j + 1 then s j else 0 := rfl

/-- Unit-diagonal semi-infinite upper bidiagonal matrix with superdiagonal `u`. -/
def unitUpperBidiagSemi (u : ℕ → ℝ) : ℕ → ℕ → ℝ := upperBidiag (fun _ ↦ 1) u
theorem unitUpperBidiagSemi_def (u : ℕ → ℝ) :
    unitUpperBidiagSemi u = upperBidiag (fun _ ↦ 1) u := rfl
@[simp] theorem unitUpperBidiagSemi_apply (u : ℕ → ℝ) (i j : ℕ) :
    unitUpperBidiagSemi u i j = if i = j then 1 else if j = i + 1 then u i else 0 := rfl

/-- Predicate that a semi-infinite matrix is positive lower bidiagonal. -/
def IsPosLowerBidiag (L : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, 0 < L i i) ∧ (∀ i, 0 < L (i + 1) i) ∧ (∀ i j, i ≠ j → i ≠ j + 1 → L i j = 0)
theorem isPosLowerBidiag_iff {L : ℕ → ℕ → ℝ} : IsPosLowerBidiag L ↔
    (∀ i, 0 < L i i) ∧ (∀ i, 0 < L (i + 1) i) ∧ (∀ i j, i ≠ j → i ≠ j + 1 → L i j = 0) := Iff.rfl
theorem IsPosLowerBidiag.isBanded {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L) :
    IsBanded 1 0 L := fun i j hij ↦ hL.2.2 i j (by omega) (by omega)
theorem IsPosLowerBidiag.isRowFiniteMatrix {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L) :
    Kernel.IsRowFiniteMatrix L := hL.isBanded.isRowFiniteMatrix
theorem IsPosLowerBidiag.eq_zero_of_lt {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L)
    {i j : ℕ} (h : i < j) : L i j = 0 := hL.2.2 i j (by omega) (by omega)
theorem IsPosLowerBidiag.nonneg {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L) (i j : ℕ) :
    0 ≤ L i j := by
  if h1 : i = j then subst h1; exact le_of_lt (hL.1 i)
  else if h2 : i = j + 1 then subst h2; exact le_of_lt (hL.2.1 j)
  else rw [hL.2.2 i j h1 h2]

/-- Predicate that a semi-infinite matrix is positive upper bidiagonal. -/
def IsPosUpperBidiag (U : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, 0 < U i i) ∧ (∀ i, 0 < U i (i + 1)) ∧ (∀ i j, i ≠ j → j ≠ i + 1 → U i j = 0)
theorem isPosUpperBidiag_iff {U : ℕ → ℕ → ℝ} : IsPosUpperBidiag U ↔
    (∀ i, 0 < U i i) ∧ (∀ i, 0 < U i (i + 1)) ∧ (∀ i j, i ≠ j → j ≠ i + 1 → U i j = 0) := Iff.rfl
theorem IsPosUpperBidiag.isBanded {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U) :
    IsBanded 0 1 U := fun i j hij ↦ hU.2.2 i j (by omega) (by omega)
theorem IsPosUpperBidiag.isRowFiniteMatrix {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U) :
    Kernel.IsRowFiniteMatrix U := hU.isBanded.isRowFiniteMatrix
theorem IsPosUpperBidiag.eq_zero_of_lt {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U)
    {i j : ℕ} (h : j < i) : U i j = 0 := hU.2.2 i j (by omega) (by omega)
theorem IsPosUpperBidiag.nonneg {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U) (i j : ℕ) :
    0 ≤ U i j := by
  if h1 : i = j then subst h1; exact le_of_lt (hU.1 i)
  else if h2 : j = i + 1 then subst h2; exact le_of_lt (hU.2.1 i)
  else rw [hU.2.2 i j h1 h2]

/-- Predicate that a semi-infinite matrix is normalized positive lower bidiagonal. -/
def IsNormPosLowerBidiag (L : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, L i i = 1) ∧ (∀ i, 0 < L (i + 1) i) ∧ (∀ i j, i ≠ j → i ≠ j + 1 → L i j = 0)
theorem isNormPosLowerBidiag_iff {L : ℕ → ℕ → ℝ} : IsNormPosLowerBidiag L ↔
    (∀ i, L i i = 1) ∧ (∀ i, 0 < L (i + 1) i) ∧ (∀ i j, i ≠ j → i ≠ j + 1 → L i j = 0) := Iff.rfl
theorem IsNormPosLowerBidiag.isPosLowerBidiag {L : ℕ → ℕ → ℝ} (hL : IsNormPosLowerBidiag L) :
    IsPosLowerBidiag L := ⟨fun i ↦ by rw [hL.1 i]; norm_num, hL.2.1, hL.2.2⟩

/-- Predicate that a semi-infinite matrix is normalized positive upper bidiagonal. -/
def IsNormPosUpperBidiag (U : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, U i i = 1) ∧ (∀ i, 0 < U i (i + 1)) ∧ (∀ i j, i ≠ j → j ≠ i + 1 → U i j = 0)
theorem isNormPosUpperBidiag_iff {U : ℕ → ℕ → ℝ} : IsNormPosUpperBidiag U ↔
    (∀ i, U i i = 1) ∧ (∀ i, 0 < U i (i + 1)) ∧ (∀ i j, i ≠ j → j ≠ i + 1 → U i j = 0) := Iff.rfl
theorem IsNormPosUpperBidiag.isPosUpperBidiag {U : ℕ → ℕ → ℝ} (hU : IsNormPosUpperBidiag U) :
    IsPosUpperBidiag U := ⟨fun i ↦ by rw [hU.1 i]; norm_num, hU.2.1, hU.2.2⟩

/-- Predicate that an `(N + 1) × (N + 1)` matrix is positive lower bidiagonal. -/
def IsFinPosLowerBidiag {N : ℕ} (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  (∀ i, 0 < L i i) ∧ (∀ i : Fin N, 0 < L i.succ i.castSucc) ∧
    (∀ i j, i.1 ≠ j.1 → i.1 ≠ j.1 + 1 → L i j = 0)
theorem isFinPosLowerBidiag_iff {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} :
    IsFinPosLowerBidiag L ↔ (∀ i, 0 < L i i) ∧ (∀ i : Fin N, 0 < L i.succ i.castSucc) ∧
      (∀ i j, i.1 ≠ j.1 → i.1 ≠ j.1 + 1 → L i j = 0) := Iff.rfl

/-- Predicate that an `(N + 1) × (N + 1)` matrix is positive upper bidiagonal. -/
def IsFinPosUpperBidiag {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  (∀ i, 0 < U i i) ∧ (∀ i : Fin N, 0 < U i.castSucc i.succ) ∧
    (∀ i j, i.1 ≠ j.1 → j.1 ≠ i.1 + 1 → U i j = 0)
theorem isFinPosUpperBidiag_iff {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} :
    IsFinPosUpperBidiag U ↔ (∀ i, 0 < U i i) ∧ (∀ i : Fin N, 0 < U i.castSucc i.succ) ∧
      (∀ i j, i.1 ≠ j.1 → j.1 ≠ i.1 + 1 → U i j = 0) := Iff.rfl

/-- Predicate that an `(N + 1) × (N + 1)` matrix is normalized positive lower bidiagonal. -/
def IsFinNormPosLowerBidiag {N : ℕ} (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  (∀ i, L i i = 1) ∧ (∀ i : Fin N, 0 < L i.succ i.castSucc) ∧
    (∀ i j, i.1 ≠ j.1 → i.1 ≠ j.1 + 1 → L i j = 0)
theorem isFinNormPosLowerBidiag_iff {N : ℕ} {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} :
    IsFinNormPosLowerBidiag L ↔ (∀ i, L i i = 1) ∧ (∀ i : Fin N, 0 < L i.succ i.castSucc) ∧
      (∀ i j, i.1 ≠ j.1 → i.1 ≠ j.1 + 1 → L i j = 0) := Iff.rfl
theorem IsFinNormPosLowerBidiag.isFinPosLowerBidiag {N : ℕ}
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hL : IsFinNormPosLowerBidiag L) :
    IsFinPosLowerBidiag L := ⟨fun i ↦ by rw [hL.1 i]; norm_num, hL.2.1, hL.2.2⟩

/-- Predicate that an `(N + 1) × (N + 1)` matrix is normalized positive upper bidiagonal. -/
def IsFinNormPosUpperBidiag {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  (∀ i, U i i = 1) ∧ (∀ i : Fin N, 0 < U i.castSucc i.succ) ∧
    (∀ i j, i.1 ≠ j.1 → j.1 ≠ i.1 + 1 → U i j = 0)
theorem isFinNormPosUpperBidiag_iff {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} :
    IsFinNormPosUpperBidiag U ↔ (∀ i, U i i = 1) ∧ (∀ i : Fin N, 0 < U i.castSucc i.succ) ∧
      (∀ i j, i.1 ≠ j.1 → j.1 ≠ i.1 + 1 → U i j = 0) := Iff.rfl
theorem IsFinNormPosUpperBidiag.isFinPosUpperBidiag {N : ℕ}
    {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hU : IsFinNormPosUpperBidiag U) :
    IsFinPosUpperBidiag U := ⟨fun i ↦ by rw [hU.1 i]; norm_num, hU.2.1, hU.2.2⟩

theorem IsPosLowerBidiag.truncMat {L : ℕ → ℕ → ℝ} (hL : IsPosLowerBidiag L) (N : ℕ) :
    IsFinPosLowerBidiag (truncMat N L) :=
  ⟨fun i ↦ hL.1 i.1, fun i ↦ hL.2.1 i.1, fun i j h1 h2 ↦ hL.2.2 i.1 j.1 h1 h2⟩
theorem IsPosUpperBidiag.truncMat {U : ℕ → ℕ → ℝ} (hU : IsPosUpperBidiag U) (N : ℕ) :
    IsFinPosUpperBidiag (truncMat N U) :=
  ⟨fun i ↦ hU.1 i.1, fun i ↦ hU.2.1 i.1, fun i j h1 h2 ↦ hU.2.2 i.1 j.1 h1 h2⟩
theorem IsNormPosLowerBidiag.truncMat {L : ℕ → ℕ → ℝ} (hL : IsNormPosLowerBidiag L) (N : ℕ) :
    IsFinNormPosLowerBidiag (truncMat N L) :=
  ⟨fun i ↦ hL.1 i.1, fun i ↦ hL.2.1 i.1, fun i j h1 h2 ↦ hL.2.2 i.1 j.1 h1 h2⟩
theorem IsNormPosUpperBidiag.truncMat {U : ℕ → ℕ → ℝ} (hU : IsNormPosUpperBidiag U) (N : ℕ) :
    IsFinNormPosUpperBidiag (truncMat N U) :=
  ⟨fun i ↦ hU.1 i.1, fun i ↦ hU.2.1 i.1, fun i j h1 h2 ↦ hU.2.2 i.1 j.1 h1 h2⟩

private lemma isBanded_ofFn_lower {p : ℕ} {L : Fin p → ℕ → ℕ → ℝ}
    (hL : ∀ r, IsPosLowerBidiag (L r)) : IsBanded p 0 (semiListProd (List.ofFn L)) := by
  simpa [List.length_ofFn] using semiListProd_isBanded (p := 1) (q := 0) (List.ofFn L)
    fun A hA ↦ by rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (hL r).isBanded
private lemma isBanded_ofFn_upper_rev {q : ℕ} {U : Fin q → ℕ → ℕ → ℝ}
    (hU : ∀ s, IsPosUpperBidiag (U s)) : IsBanded 0 q (semiListProd (List.ofFn U).reverse) := by
  simpa [List.length_reverse, List.length_ofFn] using semiListProd_isBanded (p := 0) (q := 1)
    (List.ofFn U).reverse fun A hA ↦ by
      rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩; exact (hU s).isBanded

/-- Positive bidiagonal factorization `T = L_1 ⋯ L_p U_q ⋯ U_1` of a semi-infinite matrix. -/
structure PosBidiagFactorization (p q : ℕ) (T : ℕ → ℕ → ℝ) where
  /-- Lower positive bidiagonal factors. -/ L : Fin p → ℕ → ℕ → ℝ
  /-- Upper positive bidiagonal factors. -/ U : Fin q → ℕ → ℕ → ℝ
  /-- Positivity of lower factors. -/ hL : ∀ r, IsPosLowerBidiag (L r)
  /-- Positivity of upper factors. -/ hU : ∀ s, IsPosUpperBidiag (U s)
  /-- Factorization identity. -/
  factor_eq : T = semiMul (semiListProd (List.ofFn L)) (semiListProd (List.ofFn U).reverse)
theorem PosBidiagFactorization.isBanded {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) : IsBanded p q T := by
  rw [F.factor_eq]; simpa using semiMul_isBanded (isBanded_ofFn_lower F.hL)
    (isBanded_ofFn_upper_rev F.hU)
theorem PosBidiagFactorization.isRowFiniteMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : PosBidiagFactorization p q T) : Kernel.IsRowFiniteMatrix T := F.isBanded.isRowFiniteMatrix

/-- Normalized positive bidiagonal factorization `T = L_1 ⋯ L_p δ(Δ) U_q ⋯ U_1`. -/
structure NormPosBidiagFactorization (p q : ℕ) (T : ℕ → ℕ → ℝ) where
  /-- Normalized lower positive bidiagonal factors. -/ L : Fin p → ℕ → ℕ → ℝ
  /-- Strictly positive diagonal entries. -/ Δ : ℕ → ℝ
  /-- Normalized upper positive bidiagonal factors. -/ U : Fin q → ℕ → ℕ → ℝ
  /-- Normalized positivity of lower factors. -/ hL : ∀ r, IsNormPosLowerBidiag (L r)
  /-- Positivity of diagonal entries. -/ hΔ : ∀ i, 0 < Δ i
  /-- Normalized positivity of upper factors. -/ hU : ∀ s, IsNormPosUpperBidiag (U s)
  /-- Factorization identity. -/
  factor_eq : T = semiMul (semiListProd (List.ofFn L))
    (semiMul (semiDiag Δ) (semiListProd (List.ofFn U).reverse))
theorem NormPosBidiagFactorization.isBanded {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : IsBanded p q T := by
  rw [F.factor_eq]
  simpa using semiMul_isBanded (isBanded_ofFn_lower fun r ↦ (F.hL r).isPosLowerBidiag)
    (semiMul_isBanded (isBanded_semiDiag F.Δ)
      (isBanded_ofFn_upper_rev fun s ↦ (F.hU s).isPosUpperBidiag))
theorem NormPosBidiagFactorization.isRowFiniteMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) : Kernel.IsRowFiniteMatrix T :=
  F.isBanded.isRowFiniteMatrix

/-- Stochastic bidiagonal factorization of a semi-infinite transition matrix. -/
structure StochBidiagFactorization (p q : ℕ) (T : ℕ → ℕ → ℝ) extends
    PosBidiagFactorization p q T where
  /-- Lower factors are stochastic. -/ hL_stoch : ∀ r, Kernel.IsStochasticMatrix (L r)
  /-- Upper factors are stochastic. -/ hU_stoch : ∀ s, Kernel.IsStochasticMatrix (U s)
theorem StochBidiagFactorization.isStochasticMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : StochBidiagFactorization p q T) : Kernel.IsStochasticMatrix T := by
  rw [F.factor_eq]
  have hLf : ∀ A ∈ List.ofFn F.L, Kernel.IsRowFiniteMatrix A := fun A hA ↦ by
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (F.hL r).isRowFiniteMatrix
  have hUf : ∀ A ∈ (List.ofFn F.U).reverse, Kernel.IsRowFiniteMatrix A := fun A hA ↦ by
    rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩
    exact (F.hU s).isRowFiniteMatrix
  exact semiMul_stochastic (semiListProd_isRowFiniteMatrix _ hLf)
    (semiListProd_isRowFiniteMatrix _ hUf)
    (semiListProd_stochastic _ hLf fun A hA ↦ by
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact F.hL_stoch r)
    (semiListProd_stochastic _ hUf fun A hA ↦ by
      rw [List.mem_reverse] at hA; rcases List.mem_ofFn.mp hA with ⟨s, rfl⟩; exact F.hU_stoch s)

/-- Positive bidiagonal factorization of a finite `(N + 1) × (N + 1)` matrix. -/
structure FinPosBidiagFactorization (N p q : ℕ)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) where
  /-- Finite lower positive bidiagonal factors. -/ L : Fin p → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  /-- Finite upper positive bidiagonal factors. -/ U : Fin q → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  /-- Positivity of lower factors. -/ hL : ∀ r, IsFinPosLowerBidiag (L r)
  /-- Positivity of upper factors. -/ hU : ∀ s, IsFinPosUpperBidiag (U s)
  /-- Factorization identity. -/
  factor_eq : A = (List.ofFn L).prod * (List.ofFn U).reverse.prod

/-- Normalized positive bidiagonal factorization of a finite `(N + 1) × (N + 1)` matrix. -/
structure FinNormPosBidiagFactorization (N p q : ℕ)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) where
  /-- Finite normalized lower factors. -/ L : Fin p → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  /-- Strictly positive diagonal entries. -/ Δ : Fin (N + 1) → ℝ
  /-- Finite normalized upper factors. -/ U : Fin q → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  /-- Normalized positivity of lower factors. -/ hL : ∀ r, IsFinNormPosLowerBidiag (L r)
  /-- Positivity of diagonal entries. -/ hΔ : ∀ i, 0 < Δ i
  /-- Normalized positivity of upper factors. -/ hU : ∀ s, IsFinNormPosUpperBidiag (U s)
  /-- Factorization identity. -/
  factor_eq : A = (List.ofFn L).prod * Matrix.diagonal Δ * (List.ofFn U).reverse.prod

/-- Stochastic bidiagonal factorization of a finite `(N + 1) × (N + 1)` matrix. -/
structure FinStochBidiagFactorization (N p q : ℕ)
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) extends
    FinPosBidiagFactorization N p q A where
  /-- Lower factors are stochastic. -/ hL_stoch : ∀ r, ProbabilityTheory.IsStochasticMatrix (L r)
  /-- Upper factors are stochastic. -/ hU_stoch : ∀ s, ProbabilityTheory.IsStochasticMatrix (U s)

private lemma isStochasticMatrix_listProd {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ (l : List (Matrix S S ℝ)), (∀ M ∈ l, ProbabilityTheory.IsStochasticMatrix M) →
      ProbabilityTheory.IsStochasticMatrix l.prod
  | [], _ => ProbabilityTheory.isStochasticMatrix_one
  | M :: l, hl => (hl M List.mem_cons_self).mul
      (isStochasticMatrix_listProd l fun B hB ↦ hl B (List.mem_cons_of_mem M hB))
theorem FinStochBidiagFactorization.isStochasticMatrix {N p q : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (F : FinStochBidiagFactorization N p q A) :
    ProbabilityTheory.IsStochasticMatrix A := by
  rw [F.factor_eq]
  refine (isStochasticMatrix_listProd _ fun M hM ↦ ?_).mul
    (isStochasticMatrix_listProd _ fun M hM ↦ ?_)
  · rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact F.hL_stoch r
  · rw [List.mem_reverse] at hM; rcases List.mem_ofFn.mp hM with ⟨s, rfl⟩; exact F.hU_stoch s

/-! ### 4. Markov chain bridge and generating functions -/

/-- A finite matrix `P : Matrix S S ℝ` is stochastic iff `fun i j ↦ P i j` is kernel-stochastic. -/
theorem isStochasticMatrix_iff_kernel {S : Type*} [Fintype S] (P : Matrix S S ℝ) :
    ProbabilityTheory.IsStochasticMatrix P ↔ Kernel.IsStochasticMatrix (fun i j ↦ P i j) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff, Kernel.isStochasticMatrix_iff]
  exact ⟨fun ⟨hnn, hsum⟩ ↦ ⟨hnn, fun i ↦
      ⟨(hasSum_fintype (P i)).summable, (tsum_fintype (P i)).trans (hsum i)⟩⟩,
    fun ⟨hnn, hsum⟩ ↦ ⟨hnn, fun i ↦ (tsum_fintype (P i)).symm.trans (hsum i).2⟩⟩
theorem isStochasticMatrix_to_kernel {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    Kernel.IsStochasticMatrix (fun i j ↦ P i j) := (isStochasticMatrix_iff_kernel P).mp hP
theorem matrixPow_eq_pow {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ∀ r i j, Kernel.matrixPow (fun x y ↦ P x y) r i j = (P ^ r) i j
  | 0, i, j => by rw [Kernel.matrixPow_zero_eq_ite, pow_zero, Matrix.one_apply]
  | r + 1, i, j => by
    rw [Kernel.matrixPow_succ_right (isStochasticMatrix_to_kernel hP), tsum_fintype,
      pow_succ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [matrixPow_eq_pow hP r i k]

/-- The event that a trajectory first hits state `j` at step `r ≥ 1` (and empty for `r = 0`). -/
def firstPassageEvent {V : Type*} (j : V) (r : ℕ) : Set (ℕ → V) :=
  if r = 0 then ∅ else {ω : ℕ → V | ω r = j ∧ ∀ k, 1 ≤ k → k < r → ω k ≠ j}
@[simp] theorem firstPassageEvent_zero {V : Type*} (j : V) : firstPassageEvent j 0 = ∅ := by
  simp [firstPassageEvent]
theorem firstPassageEvent_of_pos {V : Type*} (j : V) {r : ℕ} (hr : 0 < r) :
    firstPassageEvent j r = {ω : ℕ → V | ω r = j ∧ ∀ k, 1 ≤ k → k < r → ω k ≠ j} :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hr)
theorem measurableSet_firstPassageEvent {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (j : V) (r : ℕ) : MeasurableSet (firstPassageEvent j r) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [firstPassageEvent_of_pos j (Nat.pos_of_ne_zero hr),
      show {ω : ℕ → V | ω r = j ∧ ∀ k, 1 ≤ k → k < r → ω k ≠ j} =
        ((fun ω : ℕ → V ↦ ω r) ⁻¹' {j}) ∩
          ⋂ k ∈ Finset.Ico 1 r, (fun ω : ℕ → V ↦ ω k) ⁻¹' ({j} : Set V)ᶜ from
        Set.ext fun _ ↦ by simp [Finset.mem_Ico]]
    exact ((measurable_pi_apply r) (measurableSet_singleton j)).inter
      (Finset.measurableSet_biInter _ fun k _ ↦
        (measurable_pi_apply k) (measurableSet_singleton j).compl)
theorem pairwise_disjoint_firstPassageEvent {V : Type*} (j : V) :
    Pairwise (Disjoint on firstPassageEvent j) := by
  have aux : ∀ {a b : ℕ}, a < b → Disjoint (firstPassageEvent j a) (firstPassageEvent j b) := by
    intro a b hab; rw [Set.disjoint_left]; intro ω ha hb
    by_cases ha0 : a = 0
    · subst ha0; simp at ha
    · rw [firstPassageEvent_of_pos j (Nat.pos_of_ne_zero ha0)] at ha
      rw [firstPassageEvent_of_pos j (lt_of_le_of_lt (Nat.zero_le a) hab)] at hb
      exact hb.2 a (Nat.pos_of_ne_zero ha0) hab ha.1
  exact fun _ _ hne ↦ (Nat.lt_or_gt_of_ne hne).elim aux (fun h ↦ (aux h).symm)

section MarkovGenFun
variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- First-passage probability `f^r_{i,j} = Pr(X_r = j, X_{r-1} ≠ j, …, X_1 ≠ j | X_0 = i)` for
`r ≥ 1`, and `0` for `r = 0`. -/
noncomputable def firstPassageProb (P : V → V → ℝ) (r : ℕ) (i j : V) : ℝ :=
  (Kernel.pathLaw P i).real (firstPassageEvent j r)
theorem firstPassageProb_def (P : V → V → ℝ) (r : ℕ) (i j : V) :
    firstPassageProb P r i j = (Kernel.pathLaw P i).real (firstPassageEvent j r) := rfl
@[simp] theorem firstPassageProb_zero (P : V → V → ℝ) (i j : V) :
    firstPassageProb P 0 i j = 0 := by simp [firstPassageProb]
theorem firstPassageProb_of_pos (P : V → V → ℝ) {r : ℕ} (hr : 0 < r) (i j : V) :
    firstPassageProb P r i j = (Kernel.pathLaw P i).real
      {ω : ℕ → V | ω r = j ∧ ∀ k, 1 ≤ k → k < r → ω k ≠ j} := by
  rw [firstPassageProb_def, firstPassageEvent_of_pos j hr]
theorem firstPassageProb_nonneg (P : V → V → ℝ) (r : ℕ) (i j : V) :
    0 ≤ firstPassageProb P r i j := by
  rw [firstPassageProb_def, Measure.real_def]; exact ENNReal.toReal_nonneg
theorem firstPassageProb_le_one {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (r : ℕ) (i j : V) : firstPassageProb P r i j ≤ 1 := by
  have : IsProbabilityMeasure (Kernel.pathLaw P i) := Kernel.isProbabilityMeasure_pathLaw hP i
  rw [firstPassageProb_def, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
theorem firstPassageProb_le_matrixPow {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (r : ℕ) (i j : V) : firstPassageProb P r i j ≤ Kernel.matrixPow P r i j := by
  by_cases hr : r = 0
  · subst hr; rw [firstPassageProb_zero]; exact Kernel.matrixPow_nonneg P 0 i j
  · have : IsProbabilityMeasure (Kernel.pathLaw P i) := Kernel.isProbabilityMeasure_pathLaw hP i
    rw [firstPassageProb_of_pos P (Nat.pos_of_ne_zero hr), Measure.real_def,
      Kernel.matrixPow_def, ← Kernel.pathLaw_apply_coord hP r i j]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h ↦ h.1)
theorem firstPassageProb_one {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P) (i j : V) :
    firstPassageProb P 1 i j = P i j := by
  rw [firstPassageProb_of_pos P Nat.one_pos,
    show {ω : ℕ → V | ω 1 = j ∧ ∀ k, 1 ≤ k → k < 1 → ω k ≠ j} = {ω : ℕ → V | ω 1 = j} from
      Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hk1 hk2 ↦ by omega⟩⟩,
    Measure.real_def, Kernel.pathLaw_apply_coord hP 1 i j, ← Kernel.matrixPow_def,
    Kernel.matrixPow_one hP]

/-- Transition probability generating function `P_{i,j}(s) = ∑_{r=0}^∞ P^r_{i,j} s^r`. -/
noncomputable def transGenFun (P : V → V → ℝ) (i j : V) (s : ℝ) : ℝ :=
  ∑' r : ℕ, Kernel.matrixPow P r i j * s ^ r
theorem transGenFun_def (P : V → V → ℝ) (i j : V) (s : ℝ) :
    transGenFun P i j s = ∑' r : ℕ, Kernel.matrixPow P r i j * s ^ r := rfl
theorem transGenFun_eq_tsum_pow {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (i j : S) (s : ℝ) :
    transGenFun (fun x y ↦ P x y) i j s = ∑' r : ℕ, (P ^ r) i j * s ^ r := by
  rw [transGenFun_def]; exact tsum_congr fun r ↦ by rw [matrixPow_eq_pow hP r i j]

/-- First-passage probability generating function `F_{i,j}(s) = ∑_{r=0}^∞ f^r_{i,j} s^r`. -/
noncomputable def firstPassageGenFun (P : V → V → ℝ) (i j : V) (s : ℝ) : ℝ :=
  ∑' r : ℕ, firstPassageProb P r i j * s ^ r
theorem firstPassageGenFun_def (P : V → V → ℝ) (i j : V) (s : ℝ) :
    firstPassageGenFun P i j s = ∑' r : ℕ, firstPassageProb P r i j * s ^ r := rfl

end MarkovGenFun
end Papers.arxiv_2601_10890

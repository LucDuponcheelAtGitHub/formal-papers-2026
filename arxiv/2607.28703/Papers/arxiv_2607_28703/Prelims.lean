module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, Mahmudul Hasan, "Costs of
   Arbitrary Real Matrix Factorizations for Pure-DP Continual Counting", arXiv:2607.28703 (v2),
   https://arxiv.org/abs/2607.28703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FactorizationNorm
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Preliminaries for Arbitrary Real Matrix Factorizations in Continual Counting

This module establishes the core definitions, norm comparisons, factorization costs,
$p$-nuclear powers, aggregate column widths, and non-vacuity witnesses for the study of
arbitrary real matrix factorizations of the continual-counting prefix matrix $T_n$.

## Main declarations

- `prefixMatrix`, `det_prefixMatrix`, `rank_prefixMatrix`, `prefixMatrix_ne_zero`: the
  $n \times n$ lower-triangular prefix-sum matrix $T_n(i, j) = \mathbf{1}\{j \le i\}$.
- `vecL1Norm`, `frobeniusNorm`, `normTwoToInfty`, `normOneToOne`, `normOneToTwo`,
  `normOneToTwo_le_normOneToOne`, `frobDivSqrt_le_normTwoToInfty`: vector/matrix norms and
  row/column inequalities.
- `cfrob`, `ctwo`, `gammaFrob`, `gammaTwo`, `cfrob_le_ctwo`, `gammaTwo_le_ctwo`,
  `gammaFrob_le_cfrob`, `cfrob_submatrix_le`, `ctwo_submatrix_le`: pure-DP and approximate-DP
  matrix factorization costs and submatrix contraction bounds.
- `finiteNuclearPower`, `toLinftyToL2CLM`, `grothendieckNuclearPower`,
  `finiteNuclearPower_eq_grothendieckNuclearPower`: finite and countable Grothendieck $p$-nuclear
  powers and their equivalence for $0 < p < 1$.
- `aggregateColumnWidth`, `nuclearOneNorm`, `nuclearOneNorm_eq_sum_col_norm`,
  `aggregateColumnWidth_eq_inf_nuclearOneNorm_sub`: aggregate column widths $D_k(A)$ and their
  identification with nuclear-norm approximation numbers.
- Non-vacuity witnesses for $T_2$ (`cfrob`, `ctwo`, $D_1(T_2)$, $\nucpow_p(T_2)$, $\nu_1(T_2)$).

## Source correspondence

- `Paper.tex`:
  - Eq. `(1.1)` (`\label{eq:prefix-matrix}`): `prefixMatrix`.
  - Eqs. `(1.2)`--`(1.3)` (`\label{eq:cf-def}`, `\label{eq:c2-def}`): `cfrob`, `ctwo`.
  - Eqs. `(1.8)`--`(1.9)` (`\label{eq:gamma-def}`, `\label{eq:gamma-le-c}`): `gammaTwo`,
    `gammaFrob`, `gammaTwo_le_ctwo`, `gammaFrob_le_cfrob`.
  - Eqs. `(3.1)`--`(3.2)` (`\label{eq:operator-norms}`, `\label{eq:frob-row}`): `normTwoToInfty`,
    `normOneToOne`, `frobDivSqrt_le_normTwoToInfty`, `cfrob_le_ctwo`.
  - Definition `3.8` (`\label{def:nuclear}`): `finiteNuclearPower`.
  - Eq. `(3.12)` (`\label{eq:grothendieck}`) and Prop. `3.9` (`\label{prop:finite-countable}`):
    `grothendieckNuclearPower`, `finiteNuclearPower_eq_grothendieckNuclearPower`.
  - Definition `3.10` (`\label{def:width}`): `aggregateColumnWidth`.
  - Eqs. `(B.1)`--`(B.2)` (`\label{eq:nuclear-column-norm}`,
    `\label{eq:width-as-approximation-number}`): `nuclearOneNorm`, `nuclearOneNorm_eq_sum_col_norm`,
    `aggregateColumnWidth_eq_inf_nuclearOneNorm_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2607_28703

open Finset Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

private lemma sum_comp_le_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {g : α → β} (hg : Function.Injective g) {f : β → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ x : α, f (g x) ≤ ∑ y : β, f y := by
  classical
  calc ∑ x : α, f (g x)
      = ∑ y ∈ Finset.univ.image g, f y := (Finset.sum_image fun _ _ _ _ h ↦ hg h).symm
    _ ≤ ∑ y : β, f y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ hf y

private lemma ofLp_sum_smul {p : ℝ≥0∞} {m r : ℕ} (c : Fin r → ℝ)
    (u : Fin r → PiLp p (fun _ : Fin m ↦ ℝ)) (i : Fin m) :
    (∑ q : Fin r, c q • u q).ofLp i = ∑ q : Fin r, c q * (u q).ofLp i := by
  induction r with
  | zero => simp
  | succ r' ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ih]

/-! ### 1. Prefix-Sum Matrix $T_n$ -/

section PrefixMatrix

/-- The $n \times n$ lower-triangular prefix-sum matrix $T_n(i, j) = \mathbf{1}\{j \le i\}$. -/
def prefixMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Definitional expansion of `prefixMatrix`. -/
theorem prefixMatrix_def (n : ℕ) :
    prefixMatrix n = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := rfl

/-- Entrywise evaluation of `prefixMatrix`. -/
@[simp, grind =] theorem prefixMatrix_apply (n : ℕ) (i j : Fin n) :
    prefixMatrix n i j = if j ≤ i then 1 else 0 := rfl

/-- Lower-triangular entries (`j ≤ i`) of `prefixMatrix n` equal `1`. -/
theorem prefixMatrix_apply_of_le {n : ℕ} {i j : Fin n} (h : j ≤ i) :
    prefixMatrix n i j = 1 := by simp [h]

/-- Strictly upper-triangular entries (`i < j`) of `prefixMatrix n` equal `0`. -/
theorem prefixMatrix_apply_of_gt {n : ℕ} {i j : Fin n} (h : i < j) :
    prefixMatrix n i j = 0 := by simp [not_le_of_gt h]

/-- Every entry of `prefixMatrix n` is nonnegative. -/
theorem prefixMatrix_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ prefixMatrix n i j := by
  rw [prefixMatrix_apply]; split_ifs <;> norm_num

/-- Restricting `prefixMatrix N` to its leading `n × n` principal submatrix (`n ≤ N`) yields
`prefixMatrix n`. -/
theorem prefixMatrix_submatrix_castLE {n N : ℕ} (h : n ≤ N) :
    (prefixMatrix N).submatrix (Fin.castLE h) (Fin.castLE h) = prefixMatrix n := by
  ext i j; simp [Fin.castLE_le_castLE_iff]

/-- For `1 ≤ n`, `prefixMatrix n` is nonzero. -/
theorem prefixMatrix_ne_zero {n : ℕ} (hn : 1 ≤ n) : prefixMatrix n ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩; simp at h0

/-- The determinant of `prefixMatrix n` is `1`. -/
@[simp] theorem det_prefixMatrix (n : ℕ) : (prefixMatrix n).det = 1 := by
  rw [← Matrix.det_transpose]
  have htri : (prefixMatrix n)ᵀ.IsUpperTriangular := fun _ _ hij ↦ prefixMatrix_apply_of_gt hij
  rw [Matrix.det_of_isUpperTriangular htri]; simp

/-- The rank of `prefixMatrix n` is `n`. -/
@[simp] theorem rank_prefixMatrix (n : ℕ) : (prefixMatrix n).rank = n := by
  rw [Matrix.rank_of_det_ne_zero (by rw [det_prefixMatrix]; exact one_ne_zero), Fintype.card_fin]

end PrefixMatrix

/-! ### 2. Matrix Norms and Row/Column Inequalities -/

section MatrixNorms

/-- The $\ell_1$ norm $\|v\|_1 = \sum_j |v_j|$ of a finite real vector. -/
def vecL1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ j : ι, |v j|

/-- Definitional expansion of `vecL1Norm`. -/
theorem vecL1Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecL1Norm v = ∑ j : ι, |v j| := rfl

/-- Evaluation of `vecL1Norm` as a sum of absolute entries. -/
theorem vecL1Norm_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecL1Norm v = ∑ j : ι, |v j| := rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The zero vector has $\ell_1$ norm `0`. -/
@[simp] theorem vecL1Norm_zero {ι : Type*} [Fintype ι] : vecL1Norm (0 : ι → ℝ) = 0 := by
  simp [vecL1Norm_def]

private lemma vecL1Norm_single_one {n : ℕ} (j : Fin n) :
    vecL1Norm (Pi.single j (1 : ℝ)) = 1 := by
  rw [vecL1Norm_def, Finset.sum_eq_single j (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius norm $\|L\|_{\mathrm{F}} = (\sum_{i, j} L_{i, j}^2)^{1/2}$ of a finite real
matrix. -/
def frobeniusNorm (L : Matrix m n ℝ) : ℝ :=
  @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm L

/-- Definitional expansion of `frobeniusNorm`. -/
theorem frobeniusNorm_def (L : Matrix m n ℝ) :
    frobeniusNorm L = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm L := rfl

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg (L : Matrix m n ℝ) : 0 ≤ frobeniusNorm L := by
  let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_nonneg L

/-- Squared Frobenius norm equals the sum of squared entries. -/
theorem frobeniusNorm_sq_eq_sum_sq (L : Matrix m n ℝ) :
    frobeniusNorm L ^ 2 = ∑ i : m, ∑ j : n, L i j ^ 2 := by
  let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  change ‖L‖ ^ 2 = _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Frobenius norm equals the square root of the sum of squared entries. -/
theorem frobeniusNorm_eq_sqrt_sum_sq (L : Matrix m n ℝ) :
    frobeniusNorm L = Real.sqrt (∑ i : m, ∑ j : n, L i j ^ 2) := by
  rw [← frobeniusNorm_sq_eq_sum_sq, Real.sqrt_sq (frobeniusNorm_nonneg L)]

/-- Squared Frobenius norm equals the sum of squared Euclidean row norms. -/
theorem frobeniusNorm_sq_eq_sum_row_norm_sq (L : Matrix m n ℝ) :
    frobeniusNorm L ^ 2 = ∑ i : m, ‖WithLp.toLp 2 (L i)‖ ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp

/-- Squared Frobenius norm equals the sum of squared Euclidean column norms. -/
theorem frobeniusNorm_sq_eq_sum_col_norm_sq (L : Matrix m n ℝ) :
    frobeniusNorm L ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ L i j)‖ ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp

/-- The zero matrix has Frobenius norm `0`. -/
@[simp] theorem frobeniusNorm_zero : frobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNorm_eq_sqrt_sum_sq]

/-- Negation invariance of `frobeniusNorm`. -/
@[simp] theorem frobeniusNorm_neg (L : Matrix m n ℝ) : frobeniusNorm (-L) = frobeniusNorm L := by
  simp [frobeniusNorm_eq_sqrt_sum_sq]

/-- Positive-homogeneous scaling of `frobeniusNorm`. -/
@[simp] theorem frobeniusNorm_smul (c : ℝ) (L : Matrix m n ℝ) :
    frobeniusNorm (c • L) = |c| * frobeniusNorm L := by
  rw [frobeniusNorm_eq_sqrt_sum_sq, frobeniusNorm_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg c)]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]

/-- Transpose invariance of `frobeniusNorm`. -/
@[simp] theorem frobeniusNorm_transpose (L : Matrix m n ℝ) :
    frobeniusNorm Lᵀ = frobeniusNorm L := by
  rw [frobeniusNorm_eq_sqrt_sum_sq, frobeniusNorm_eq_sqrt_sum_sq, Finset.sum_comm]; simp

/-- Restricting a matrix along injective row and column maps does not increase `frobeniusNorm`. -/
theorem frobeniusNorm_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    (L : Matrix m n ℝ) {f : m' → m} {g : n' → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    frobeniusNorm (L.submatrix f g) ≤ frobeniusNorm L := by
  rw [frobeniusNorm_eq_sqrt_sum_sq, frobeniusNorm_eq_sqrt_sum_sq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i' : m', ∑ j' : n', L (f i') (g j') ^ 2
      ≤ ∑ i' : m', ∑ j : n, L (f i') j ^ 2 :=
        Finset.sum_le_sum fun i' _ ↦ sum_comp_le_of_injective hg fun _ ↦ sq_nonneg _
    _ ≤ ∑ i : m, ∑ j : n, L i j ^ 2 :=
        sum_comp_le_of_injective hf fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Maximum Euclidean row norm $\|L\|_{2 \to \infty} = \max_i \|L_{i, \cdot}\|_2$. -/
def normTwoToInfty (L : Matrix m n ℝ) : ℝ := L.maxRowEuclideanNorm

/-- Definitional expansion of `normTwoToInfty`. -/
theorem normTwoToInfty_def (L : Matrix m n ℝ) : normTwoToInfty L = L.maxRowEuclideanNorm := rfl

/-- Nonnegativity of `normTwoToInfty`. -/
theorem normTwoToInfty_nonneg (L : Matrix m n ℝ) : 0 ≤ normTwoToInfty L :=
  L.maxRowEuclideanNorm_nonneg

/-- Every Euclidean row norm is bounded above by `normTwoToInfty L`. -/
theorem sqrt_sum_sq_row_le_normTwoToInfty (L : Matrix m n ℝ) (i : m) :
    Real.sqrt (∑ j : n, L i j ^ 2) ≤ normTwoToInfty L := by
  simpa [normTwoToInfty_def] using L.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i

/-- Every squared Euclidean row sum is bounded above by `normTwoToInfty L ^ 2`. -/
theorem sum_sq_row_le_normTwoToInfty_sq (L : Matrix m n ℝ) (i : m) :
    ∑ j : n, L i j ^ 2 ≤ normTwoToInfty L ^ 2 := by
  simpa [normTwoToInfty_def] using L.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i

/-- Upper-bound characterization of `normTwoToInfty` for nonnegative bounds `c`. -/
theorem normTwoToInfty_le_iff (L : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    normTwoToInfty L ≤ c ↔ ∀ i : m, Real.sqrt (∑ j : n, L i j ^ 2) ≤ c := by
  simpa [normTwoToInfty_def] using L.maxRowEuclideanNorm_le_iff hc

/-- Every `PiLp 2` row norm is bounded above by `normTwoToInfty L`. -/
theorem norm_row_le_normTwoToInfty (L : Matrix m n ℝ) (i : m) :
    ‖WithLp.toLp 2 (L i)‖ ≤ normTwoToInfty L := by
  rw [EuclideanSpace.norm_eq]; simpa using sqrt_sum_sq_row_le_normTwoToInfty L i

/-- The zero matrix has `normTwoToInfty` equal to `0`. -/
@[simp] theorem normTwoToInfty_zero : normTwoToInfty (0 : Matrix m n ℝ) = 0 := by
  rw [normTwoToInfty_def, Matrix.maxRowEuclideanNorm_zero]

/-- Restricting a matrix along an arbitrary row map and an injective column map does not
increase `normTwoToInfty`. -/
theorem normTwoToInfty_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    (L : Matrix m n ℝ) (f : m' → m) {g : n' → n} (hg : Function.Injective g) :
    normTwoToInfty (L.submatrix f g) ≤ normTwoToInfty L := by
  rw [normTwoToInfty_le_iff _ (normTwoToInfty_nonneg L)]
  exact fun i' ↦ (Real.sqrt_le_sqrt (sum_comp_le_of_injective hg fun _ ↦ sq_nonneg _)).trans
    (sqrt_sum_sq_row_le_normTwoToInfty L (f i'))

/-- Maximum $\ell_1$ column norm $\|R\|_{1 \to 1} = \max_j \|R_{\cdot, j}\|_1$. -/
def normOneToOne (R : Matrix m n ℝ) : ℝ := R.l1OpNorm

/-- Definitional expansion of `normOneToOne`. -/
theorem normOneToOne_def (R : Matrix m n ℝ) : normOneToOne R = R.l1OpNorm := rfl

/-- Nonnegativity of `normOneToOne`. -/
theorem normOneToOne_nonneg (R : Matrix m n ℝ) : 0 ≤ normOneToOne R := R.l1OpNorm_nonneg

/-- Every column $\ell_1$ sum is bounded above by `normOneToOne R`. -/
theorem sum_abs_col_le_normOneToOne (R : Matrix m n ℝ) (j : n) :
    ∑ i : m, |R i j| ≤ normOneToOne R := by
  rw [normOneToOne_def, Matrix.l1OpNorm_eq_sup_sum]
  have hs : ∑ i : m, |R i j| = ↑(∑ i : m, ‖R i j‖₊) := by simp [Real.norm_eq_abs]
  rw [hs]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun c : n ↦ ∑ i : m, ‖R i c‖₊) (Finset.mem_univ j))

/-- Upper-bound characterization of `normOneToOne` for nonnegative bounds `c`. -/
theorem normOneToOne_le_iff (R : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    normOneToOne R ≤ c ↔ ∀ j : n, ∑ i : m, |R i j| ≤ c := by
  refine ⟨fun h j ↦ (sum_abs_col_le_normOneToOne R j).trans h, fun h ↦ ?_⟩
  rw [normOneToOne_def, Matrix.l1OpNorm_eq_sup_sum, ← NNReal.coe_mk c hc, NNReal.coe_le_coe,
    Finset.sup_le_iff]
  intro j _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]; simpa [Real.norm_eq_abs] using h j

/-- On a nonempty column index type, some column attains `normOneToOne R`. -/
theorem exists_col_sum_abs_eq_normOneToOne [Nonempty n] (R : Matrix m n ℝ) :
    ∃ j : n, ∑ i : m, |R i j| = normOneToOne R := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j₀, Finset.mem_univ j₀⟩
    (fun c : n ↦ ∑ i : m, ‖R i c‖₊)
  refine ⟨j, ?_⟩
  rw [normOneToOne_def, Matrix.l1OpNorm_eq_sup_sum, hj, NNReal.coe_sum]; simp [Real.norm_eq_abs]

/-- Every matrix entry is bounded in absolute value by `normOneToOne R`. -/
theorem abs_apply_le_normOneToOne (R : Matrix m n ℝ) (i : m) (j : n) :
    |R i j| ≤ normOneToOne R :=
  (Finset.single_le_sum (fun r _ ↦ abs_nonneg (R r j)) (Finset.mem_univ i)).trans
    (sum_abs_col_le_normOneToOne R j)

/-- The zero matrix has `normOneToOne` equal to `0`. -/
@[simp] theorem normOneToOne_zero : normOneToOne (0 : Matrix m n ℝ) = 0 := by
  rw [normOneToOne_def, Matrix.l1OpNorm_eq_sup_sum]; simp

/-- Restricting a matrix along an injective row map and an arbitrary column map does not
increase `normOneToOne`. -/
theorem normOneToOne_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    (R : Matrix m n ℝ) {f : m' → m} (hf : Function.Injective f) (g : n' → n) :
    normOneToOne (R.submatrix f g) ≤ normOneToOne R := by
  rw [normOneToOne_le_iff _ (normOneToOne_nonneg R)]
  exact fun j' ↦ (sum_comp_le_of_injective hf fun _ ↦ abs_nonneg _).trans
    (sum_abs_col_le_normOneToOne R (g j'))

/-- Maximum Euclidean column norm $\|R\|_{1 \to 2} = \max_j \|R_{\cdot, j}\|_2$. -/
def normOneToTwo (R : Matrix m n ℝ) : ℝ := R.maxColEuclideanNorm

/-- Definitional expansion of `normOneToTwo`. -/
theorem normOneToTwo_def (R : Matrix m n ℝ) : normOneToTwo R = R.maxColEuclideanNorm := rfl

/-- Nonnegativity of `normOneToTwo`. -/
theorem normOneToTwo_nonneg (R : Matrix m n ℝ) : 0 ≤ normOneToTwo R :=
  R.maxColEuclideanNorm_nonneg

/-- Every Euclidean column norm is bounded above by `normOneToTwo R`. -/
theorem sqrt_sum_sq_col_le_normOneToTwo (R : Matrix m n ℝ) (j : n) :
    Real.sqrt (∑ i : m, R i j ^ 2) ≤ normOneToTwo R := by
  simpa [normOneToTwo_def] using R.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j

/-- Every squared Euclidean column sum is bounded above by `normOneToTwo R ^ 2`. -/
theorem sum_sq_col_le_normOneToTwo_sq (R : Matrix m n ℝ) (j : n) :
    ∑ i : m, R i j ^ 2 ≤ normOneToTwo R ^ 2 := by
  simpa [normOneToTwo_def] using R.sum_norm_sq_col_le_maxColEuclideanNorm_sq j

/-- Upper-bound characterization of `normOneToTwo` for nonnegative bounds `c`. -/
theorem normOneToTwo_le_iff (R : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) :
    normOneToTwo R ≤ c ↔ ∀ j : n, Real.sqrt (∑ i : m, R i j ^ 2) ≤ c := by
  simpa [normOneToTwo_def] using R.maxColEuclideanNorm_le_iff hc

/-- Every `PiLp 2` column norm is bounded above by `normOneToTwo R`. -/
theorem norm_col_le_normOneToTwo (R : Matrix m n ℝ) (j : n) :
    ‖WithLp.toLp 2 (fun i : m ↦ R i j)‖ ≤ normOneToTwo R := by
  rw [EuclideanSpace.norm_eq]; simpa using sqrt_sum_sq_col_le_normOneToTwo R j

/-- The zero matrix has `normOneToTwo` equal to `0`. -/
@[simp] theorem normOneToTwo_zero : normOneToTwo (0 : Matrix m n ℝ) = 0 := by
  rw [normOneToTwo_def, Matrix.maxColEuclideanNorm_zero]

/-- Columnwise $\ell_2 \le \ell_1$ comparison: $\|R\|_{1 \to 2} \le \|R\|_{1 \to 1}$. -/
theorem normOneToTwo_le_normOneToOne (R : Matrix m n ℝ) :
    normOneToTwo R ≤ normOneToOne R := by
  rw [normOneToTwo_le_iff R (normOneToOne_nonneg R)]
  intro j
  have hsq : ∑ i : m, R i j ^ 2 ≤ (∑ i : m, |R i j|) ^ 2 := by
    calc ∑ i : m, R i j ^ 2
        = ∑ i : m, |R i j| * |R i j| := by simp [sq]
      _ ≤ ∑ i : m, |R i j| * (∑ r : m, |R r j|) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun r _ ↦ abs_nonneg (R r j)) (Finset.mem_univ i))
            (abs_nonneg (R i j))
      _ = (∑ i : m, |R i j|) ^ 2 := by rw [← Finset.sum_mul, sq]
  calc Real.sqrt (∑ i : m, R i j ^ 2)
      ≤ Real.sqrt ((∑ i : m, |R i j|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i : m, |R i j| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ ≤ normOneToOne R := sum_abs_col_le_normOneToOne R j

/-- Restricting a matrix along an injective row map and an arbitrary column map does not
increase `normOneToTwo`. -/
theorem normOneToTwo_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n']
    (R : Matrix m n ℝ) {f : m' → m} (hf : Function.Injective f) (g : n' → n) :
    normOneToTwo (R.submatrix f g) ≤ normOneToTwo R := by
  rw [normOneToTwo_le_iff _ (normOneToTwo_nonneg R)]
  exact fun j' ↦ (Real.sqrt_le_sqrt (sum_comp_le_of_injective hf fun _ ↦ sq_nonneg _)).trans
    (sqrt_sum_sq_col_le_normOneToTwo R (g j'))

/-- Normalized Frobenius row-energy bound:
$\|L\|_{\mathrm{F}} / \sqrt{n} \le \|L\|_{2 \to \infty}$. -/
theorem frobDivSqrt_le_normTwoToInfty {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ) :
    frobeniusNorm L / Real.sqrt n ≤ normTwoToInfty L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normTwoToInfty_nonneg]
  · have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : frobeniusNorm L ^ 2 ≤ (normTwoToInfty L * Real.sqrt n) ^ 2 := by
      rw [frobeniusNorm_sq_eq_sum_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ∑ j : Fin r, L i j ^ 2
          ≤ ∑ _i : Fin n, normTwoToInfty L ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ sum_sq_row_le_normTwoToInfty_sq L i
        _ = normTwoToInfty L ^ 2 * n := by simp [mul_comm]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (normTwoToInfty_nonneg L) hsqrt_pos.le)).2

end MatrixNorms

/-! ### 3. Matrix Factorization Costs and Submatrix Restrictions -/

section FactorizationCosts

private def factorCostInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (cost : ∀ r : ℕ, Matrix (Fin n) (Fin r) ℝ → Matrix (Fin r) (Fin n) ℝ → ℝ) : ℝ :=
  sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
    L * R = M ∧ x = cost r L R }

private lemma factorCostInf_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (cost : ∀ r : ℕ, Matrix (Fin n) (Fin r) ℝ → Matrix (Fin r) (Fin n) ℝ → ℝ)
    (hnonneg : ∀ r L R, 0 ≤ cost r L R) :
    0 ≤ factorCostInf M cost :=
  Real.sInf_nonneg fun _ ⟨r, L, R, _, hx⟩ ↦ hx ▸ hnonneg r L R

private lemma factorCostInf_le_of_mul_eq {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (cost : ∀ r : ℕ, Matrix (Fin n) (Fin r) ℝ → Matrix (Fin r) (Fin n) ℝ → ℝ)
    (hnonneg : ∀ r L R, 0 ≤ cost r L R)
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ} (hLR : L * R = M) :
    factorCostInf M cost ≤ cost r L R :=
  csInf_le ⟨0, by rintro _ ⟨r', L', R', _, rfl⟩; exact hnonneg r' L' R'⟩ ⟨r, L, R, hLR, rfl⟩

private lemma le_factorCostInf_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (cost : ∀ r : ℕ, Matrix (Fin n) (Fin r) ℝ → Matrix (Fin r) (Fin n) ℝ → ℝ)
    (hnonneg : ∀ r L R, 0 ≤ cost r L R) {a : ℝ} :
    a ≤ factorCostInf M cost ↔
      ∀ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M → a ≤ cost r L R := by
  refine ⟨fun h r L R hLR ↦ h.trans (factorCostInf_le_of_mul_eq cost hnonneg hLR), fun h ↦ ?_⟩
  exact le_csInf ⟨_, n, M, 1, Matrix.mul_one M, rfl⟩
    fun _ ⟨r, L, R, hLR, hx⟩ ↦ hx ▸ h r L R hLR

private lemma exists_factorization_cost_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (cost : ∀ r : ℕ, Matrix (Fin n) (Fin r) ℝ → Matrix (Fin r) (Fin n) ℝ → ℝ) {b : ℝ}
    (hb : factorCostInf M cost < b) :
    ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = M ∧ cost r L R < b := by
  have hne : { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = M ∧ x = cost r L R }.Nonempty := ⟨_, n, M, 1, Matrix.mul_one M, rfl⟩
  obtain ⟨_, ⟨r, L, R, hLR, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
  exact ⟨r, L, R, hLR, hlt⟩

private lemma frobDivSqrt_mul_nonneg {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (frobeniusNorm L / Real.sqrt n) * x :=
  mul_nonneg (div_nonneg (frobeniusNorm_nonneg L) (Real.sqrt_nonneg n)) hx

/-- Normalized Frobenius pure-DP factorization cost
$\cfrob(M) = \inf_{M = L R} \frac{\|L\|_{\mathrm{F}}}{\sqrt{n}} \|R\|_{1 \to 1}$
over all finite real factorizations $M = L R$. -/
def cfrob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
    L * R = M ∧ x = (frobeniusNorm L / Real.sqrt n) * normOneToOne R }

/-- Definitional expansion of `cfrob`. -/
theorem cfrob_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    cfrob M =
      sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M ∧ x = (frobeniusNorm L / Real.sqrt n) * normOneToOne R } := rfl

/-- Nonnegativity of `cfrob`. -/
theorem cfrob_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ cfrob M :=
  factorCostInf_nonneg M _ fun _ L R ↦ frobDivSqrt_mul_nonneg L (normOneToOne_nonneg R)

/-- Any finite factorization `L * R = M` bounds `cfrob M` above by
`(frobeniusNorm L / Real.sqrt n) * normOneToOne R`. -/
theorem cfrob_le_of_mul_eq {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ} (hLR : L * R = M) :
    cfrob M ≤ (frobeniusNorm L / Real.sqrt n) * normOneToOne R :=
  factorCostInf_le_of_mul_eq _
    (fun _ L' R' ↦ frobDivSqrt_mul_nonneg L' (normOneToOne_nonneg R')) hLR

/-- Lower-bound characterization of `cfrob`. -/
theorem le_cfrob_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} :
    a ≤ cfrob M ↔
      ∀ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M → a ≤ (frobeniusNorm L / Real.sqrt n) * normOneToOne R :=
  le_factorCostInf_iff M _ fun _ L R ↦ frobDivSqrt_mul_nonneg L (normOneToOne_nonneg R)

/-- Existence of a factorization achieving `cfrob M` within any strict upper bound. -/
theorem exists_factorization_cfrob_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {b : ℝ}
    (hb : cfrob M < b) :
    ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = M ∧ (frobeniusNorm L / Real.sqrt n) * normOneToOne R < b :=
  exists_factorization_cost_lt M _ hb

/-- Maximum-row pure-DP factorization cost
$\ctwo(M) = \inf_{M = L R} \|L\|_{2 \to \infty} \|R\|_{1 \to 1}$
over all finite real factorizations $M = L R$. -/
def ctwo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
    L * R = M ∧ x = normTwoToInfty L * normOneToOne R }

/-- Definitional expansion of `ctwo`. -/
theorem ctwo_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ctwo M =
      sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M ∧ x = normTwoToInfty L * normOneToOne R } := rfl

/-- Nonnegativity of `ctwo`. -/
theorem ctwo_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ ctwo M :=
  factorCostInf_nonneg M _ fun _ L R ↦ mul_nonneg (normTwoToInfty_nonneg L) (normOneToOne_nonneg R)

/-- Any finite factorization `L * R = M` bounds `ctwo M` above by
`normTwoToInfty L * normOneToOne R`. -/
theorem ctwo_le_of_mul_eq {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ} (hLR : L * R = M) :
    ctwo M ≤ normTwoToInfty L * normOneToOne R :=
  factorCostInf_le_of_mul_eq _ (fun _ L' R' ↦
    mul_nonneg (normTwoToInfty_nonneg L') (normOneToOne_nonneg R')) hLR

/-- Lower-bound characterization of `ctwo`. -/
theorem le_ctwo_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} :
    a ≤ ctwo M ↔
      ∀ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M → a ≤ normTwoToInfty L * normOneToOne R :=
  le_factorCostInf_iff M _ fun _ L R ↦ mul_nonneg (normTwoToInfty_nonneg L) (normOneToOne_nonneg R)

/-- Existence of a factorization achieving `ctwo M` within any strict upper bound. -/
theorem exists_factorization_ctwo_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {b : ℝ}
    (hb : ctwo M < b) :
    ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
      L * R = M ∧ normTwoToInfty L * normOneToOne R < b :=
  exists_factorization_cost_lt M _ hb

/-- Normalized Frobenius Euclidean-sensitivity factorization cost
$\gfrob(M) = \inf_{M = L R} \frac{\|L\|_{\mathrm{F}}}{\sqrt{n}} \|R\|_{1 \to 2}$. -/
def gammaFrob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
    L * R = M ∧ x = (frobeniusNorm L / Real.sqrt n) * normOneToTwo R }

/-- Definitional expansion of `gammaFrob`. -/
theorem gammaFrob_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    gammaFrob M =
      sInf { x : ℝ | ∃ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M ∧ x = (frobeniusNorm L / Real.sqrt n) * normOneToTwo R } := rfl

/-- Nonnegativity of `gammaFrob`. -/
theorem gammaFrob_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ gammaFrob M :=
  factorCostInf_nonneg M _ fun _ L R ↦ frobDivSqrt_mul_nonneg L (normOneToTwo_nonneg R)

/-- Any finite factorization `L * R = M` bounds `gammaFrob M` above by
`(frobeniusNorm L / Real.sqrt n) * normOneToTwo R`. -/
theorem gammaFrob_le_of_mul_eq {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ} (hLR : L * R = M) :
    gammaFrob M ≤ (frobeniusNorm L / Real.sqrt n) * normOneToTwo R :=
  factorCostInf_le_of_mul_eq _
    (fun _ L' R' ↦ frobDivSqrt_mul_nonneg L' (normOneToTwo_nonneg R')) hLR

/-- Lower-bound characterization of `gammaFrob`. -/
theorem le_gammaFrob_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} :
    a ≤ gammaFrob M ↔
      ∀ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M → a ≤ (frobeniusNorm L / Real.sqrt n) * normOneToTwo R :=
  le_factorCostInf_iff M _ fun _ L R ↦ frobDivSqrt_mul_nonneg L (normOneToTwo_nonneg R)

/-- Maximum-row Euclidean-sensitivity factorization norm $\gamma_2(M)$. -/
def gammaTwo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := M.gammaTwoNorm

/-- Definitional expansion of `gammaTwo`. -/
theorem gammaTwo_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : gammaTwo M = M.gammaTwoNorm := rfl

/-- Nonnegativity of `gammaTwo`. -/
theorem gammaTwo_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ gammaTwo M :=
  M.gammaTwoNorm_nonneg

/-- Any finite factorization `L * R = M` bounds `gammaTwo M` above by
`normTwoToInfty L * normOneToTwo R`. -/
theorem gammaTwo_le_of_mul_eq {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin n) ℝ} (hLR : L * R = M) :
    gammaTwo M ≤ normTwoToInfty L * normOneToTwo R := M.gammaTwoNorm_le_mul_of_eq hLR

/-- Lower-bound characterization of `gammaTwo`. -/
theorem le_gammaTwo_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} :
    a ≤ gammaTwo M ↔
      ∀ (r : ℕ) (L : Matrix (Fin n) (Fin r) ℝ) (R : Matrix (Fin r) (Fin n) ℝ),
        L * R = M → a ≤ normTwoToInfty L * normOneToTwo R := by
  rw [gammaTwo_def, Matrix.gammaTwoNorm_def]
  refine ⟨fun h r L R hLR ↦ h.trans (Matrix.gammaTwoNorm_le_mul_of_eq hLR), fun h ↦ ?_⟩
  exact le_csInf ⟨_, n, M, 1, Matrix.mul_one M, rfl⟩ fun _ ⟨r, L, R, hLR, hx⟩ ↦ hx ▸ h r L R hLR

/-- Normalized Frobenius cost never exceeds maximum-row cost: $\cfrob(M) \le \ctwo(M)$. -/
theorem cfrob_le_ctwo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : cfrob M ≤ ctwo M := by
  rw [le_ctwo_iff]; exact fun r L R hLR ↦ (cfrob_le_of_mul_eq hLR).trans
    (mul_le_mul_of_nonneg_right (frobDivSqrt_le_normTwoToInfty L) (normOneToOne_nonneg R))

/-- Euclidean factorization norm never exceeds pure-DP maximum-row cost:
$\gamma_2(M) \le \ctwo(M)$. -/
theorem gammaTwo_le_ctwo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : gammaTwo M ≤ ctwo M := by
  rw [le_ctwo_iff]; exact fun r L R hLR ↦ (gammaTwo_le_of_mul_eq hLR).trans
    (mul_le_mul_of_nonneg_left (normOneToTwo_le_normOneToOne R) (normTwoToInfty_nonneg L))

/-- Euclidean Frobenius factorization cost never exceeds pure-DP Frobenius cost:
$\gfrob(M) \le \cfrob(M)$. -/
theorem gammaFrob_le_cfrob {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : gammaFrob M ≤ cfrob M := by
  rw [le_cfrob_iff]; exact fun r L R hLR ↦ (gammaFrob_le_of_mul_eq hLR).trans
    (mul_le_mul_of_nonneg_left (normOneToTwo_le_normOneToOne R)
      (div_nonneg (frobeniusNorm_nonneg L) (Real.sqrt_nonneg n)))

/-- Euclidean Frobenius factorization cost never exceeds $\gamma_2(M)$. -/
theorem gammaFrob_le_gammaTwo {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    gammaFrob M ≤ gammaTwo M := by
  rw [le_gammaTwo_iff]; exact fun r L R hLR ↦ (gammaFrob_le_of_mul_eq hLR).trans
    (mul_le_mul_of_nonneg_right (frobDivSqrt_le_normTwoToInfty L) (normOneToTwo_nonneg R))

/-- Restricting an $N \times N$ matrix along an injective row map $f$ and an arbitrary column map
$g$ satisfies $\sqrt{n}\,\cfrob(M[f, g]) \le \sqrt{N}\,\cfrob(M)$. -/
theorem sqrt_mul_cfrob_submatrix_le {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {f g : Fin n → Fin N} (hf : Function.Injective f) :
    Real.sqrt n * cfrob (M.submatrix f g) ≤ Real.sqrt N * cfrob M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul]
    exact mul_nonneg (Real.sqrt_nonneg N) (cfrob_nonneg M)
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact (f ⟨0, hn⟩).elim0
    · have hn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
      rw [mul_comm (Real.sqrt N), ← div_le_iff₀ hN_pos, le_cfrob_iff]
      intro r L R hLR
      have hmul : L.submatrix f id * R.submatrix id g = M.submatrix f g := by
        ext i j; simp [← hLR, Matrix.mul_apply]
      have hcost : (frobeniusNorm (L.submatrix f id) / Real.sqrt n) *
          normOneToOne (R.submatrix id g) ≤ (frobeniusNorm L / Real.sqrt n) * normOneToOne R :=
        mul_le_mul (div_le_div_of_nonneg_right
          (frobeniusNorm_submatrix_le L hf Function.injective_id) hn_pos.le)
          (normOneToOne_submatrix_le R Function.injective_id g) (normOneToOne_nonneg _)
          (div_nonneg (frobeniusNorm_nonneg L) hn_pos.le)
      rw [div_le_iff₀ hN_pos]
      exact (mul_le_mul_of_nonneg_left ((cfrob_le_of_mul_eq hmul).trans hcost) hn_pos.le).trans_eq
        (by field_simp [hn_pos.ne', hN_pos.ne'])

/-- Restricting an $N \times N$ matrix along an injective row map $f$ and an arbitrary column map
$g$ ($1 \le n$) satisfies $\cfrob(M[f, g]) \le \sqrt{N / n}\,\cfrob(M)$. -/
theorem cfrob_submatrix_le {n N : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin N) (Fin N) ℝ)
    {f g : Fin n → Fin N} (hf : Function.Injective f) :
    cfrob (M.submatrix f g) ≤ Real.sqrt ((N : ℝ) / n) * cfrob M := by
  have hn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [Real.sqrt_div (Nat.cast_nonneg N), div_mul_eq_mul_div, le_div_iff₀ hn_pos, mul_comm]
  exact sqrt_mul_cfrob_submatrix_le M hf

/-- Restricting an $N \times N$ matrix along arbitrary maps $f, g : \mathrm{Fin}\,n \to
\mathrm{Fin}\,N$ does not increase $\ctwo$: $\ctwo(M[f, g]) \le \ctwo(M)$. -/
theorem ctwo_submatrix_le {n N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (f g : Fin n → Fin N) :
    ctwo (M.submatrix f g) ≤ ctwo M := by
  rw [le_ctwo_iff]
  intro r L R hLR
  have hmul : L.submatrix f id * R.submatrix id g = M.submatrix f g := by
    ext i j; simp [← hLR, Matrix.mul_apply]
  exact (ctwo_le_of_mul_eq hmul).trans
    (mul_le_mul (normTwoToInfty_submatrix_le L f Function.injective_id)
      (normOneToOne_submatrix_le R Function.injective_id g)
      (normOneToOne_nonneg _) (normTwoToInfty_nonneg L))

end FactorizationCosts

/-! ### 4. Finite $p$-Nuclear Power and Countable Grothendieck Convention -/

section NuclearPower

/-- Finite $p$-nuclear power
$\nucpow_p(A) = \inf_{A = \sum_{q=1}^r u_q v_q^{\mathsf{T}}}
\sum_{q=1}^r (\|u_q\|_2 \|v_q\|_1)^p$ over exact finite rank-one decompositions. -/
def finiteNuclearPower {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) : ℝ :=
  sInf { x : ℝ | ∃ (r : ℕ) (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ),
    A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q) ∧
      x = ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p }

/-- Definitional expansion of `finiteNuclearPower`. -/
theorem finiteNuclearPower_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    finiteNuclearPower A p =
      sInf { x : ℝ | ∃ (r : ℕ) (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ),
        A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q) ∧
          x = ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p } := rfl

private lemma sum_atom_nonneg {m n r : ℕ} (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) (p : ℝ) :
    0 ≤ ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p :=
  Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg
    (mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg (v q))) p

private lemma eq_sum_vecMulVec_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A = ∑ j : Fin n, Matrix.vecMulVec (fun i : Fin m ↦ A i j) (Pi.single j (1 : ℝ)) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single j (fun _ _ h ↦ by rw [Pi.single_eq_of_ne h.symm, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

/-- Nonnegativity of `finiteNuclearPower`. -/
theorem finiteNuclearPower_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    0 ≤ finiteNuclearPower A p :=
  Real.sInf_nonneg fun _ ⟨_, u, v, _, hx⟩ ↦ hx ▸ sum_atom_nonneg u v p

/-- Any finite rank-one decomposition `A = ∑ q, vecMulVec (u q) (v q)` bounds
`finiteNuclearPower A p` above by the sum of `p`-th powers of atom costs. -/
theorem finiteNuclearPower_le_of_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    {u : Fin r → Fin m → ℝ} {v : Fin r → Fin n → ℝ}
    (hA : A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q)) :
    finiteNuclearPower A p ≤
      ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p :=
  csInf_le ⟨0, by rintro _ ⟨_, u', v', _, rfl⟩; exact sum_atom_nonneg u' v' p⟩
    ⟨r, u, v, hA, rfl⟩

/-- Lower-bound characterization of `finiteNuclearPower`. -/
theorem le_finiteNuclearPower_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p a : ℝ) :
    a ≤ finiteNuclearPower A p ↔
      ∀ (r : ℕ) (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ),
        A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q) →
          a ≤ ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p := by
  refine ⟨fun h r u v hA ↦ h.trans (finiteNuclearPower_le_of_eq A p hA), fun h ↦ ?_⟩
  exact le_csInf
    ⟨_, n, (fun j i ↦ A i j), (fun j ↦ Pi.single j (1 : ℝ)), eq_sum_vecMulVec_cols A, rfl⟩
    fun _ ⟨r, u, v, hA, hx⟩ ↦ hx ▸ h r u v hA

/-- Rank-one upper bound on `finiteNuclearPower`. -/
theorem finiteNuclearPower_vecMulVec_le {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (p : ℝ) :
    finiteNuclearPower (Matrix.vecMulVec u v) p ≤
      (‖WithLp.toLp 2 u‖ * vecL1Norm v) ^ p := by
  simpa using finiteNuclearPower_le_of_eq (Matrix.vecMulVec u v) p
    (u := fun _ : Fin 1 ↦ u) (v := fun _ : Fin 1 ↦ v) (by simp)

/-- Restricting a matrix along injective row and column maps does not increase
`finiteNuclearPower` for `0 ≤ p`. -/
theorem finiteNuclearPower_submatrix_le {M N m n : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {p : ℝ} (hp : 0 ≤ p) {f : Fin m → Fin M} {g : Fin n → Fin N}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    finiteNuclearPower (A.submatrix f g) p ≤ finiteNuclearPower A p := by
  rw [le_finiteNuclearPower_iff]
  intro r u v hA
  have hsub : A.submatrix f g = ∑ q : Fin r, Matrix.vecMulVec (u q ∘ f) (v q ∘ g) := by
    ext i j; simp [hA, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine (finiteNuclearPower_le_of_eq (A.submatrix f g) p hsub).trans
    (Finset.sum_le_sum fun q _ ↦ Real.rpow_le_rpow
      (mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg _)) (mul_le_mul ?_ ?_
        (vecL1Norm_nonneg _) (norm_nonneg _)) hp)
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (by
      simpa [Real.norm_eq_abs] using sum_comp_le_of_injective hf fun i' ↦ sq_nonneg (u q i'))
  · simp only [vecL1Norm_apply]
    exact sum_comp_le_of_injective hg fun j' ↦ abs_nonneg (v q j')

/-- The continuous linear operator $\ell_\infty^n \to \ell_2^m$ induced by a real matrix
$A \in \mathbb{R}^{m \times n}$ via $x \mapsto A x$. -/
def toLinftyToL2CLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Coordinatewise evaluation of `toLinftyToL2CLM`. -/
@[simp, grind =] theorem toLinftyToL2CLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) (i : Fin m) :
    (toLinftyToL2CLM A x).ofLp i = ∑ j : Fin n, A i j * x.ofLp j := rfl

/-- Applying `toLinftyToL2CLM A` to the $j$-th standard basis vector of $\ell_\infty^n$
produces the $j$-th column of $A$ in $\ell_2^m$. -/
@[simp] theorem toLinftyToL2CLM_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    toLinftyToL2CLM A (PiLp.single ⊤ j (1 : ℝ)) = WithLp.toLp 2 (fun i : Fin m ↦ A i j) := by
  ext i; rw [toLinftyToL2CLM_apply, Finset.sum_eq_single j (fun _ _ h ↦ by simp [h])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

/-- Countable Grothendieck $p$-nuclear power $\nu_p(A)^p$ of $A \in \mathbb{R}^{m \times n}$
viewed as an operator $\ell_\infty^n \to \ell_2^m$, defined as the infimum of
$\sum_{k=0}^\infty \tau_k^p$ over countable representations
$A x = \sum_{k=0}^\infty \tau_k \langle x, x_k^* \rangle y_k$ with $\|x_k^*\| \le 1$,
$\|y_k\| \le 1$, and $\tau_k \ge 0$. -/
def grothendieckNuclearPower {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) : ℝ :=
  sInf { s : ℝ | ∃ (τ : ℕ → ℝ) (xStar : ℕ → StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
      (y : ℕ → PiLp 2 (fun _ : Fin m ↦ ℝ)),
    (∀ k, 0 ≤ τ k) ∧ Summable (fun k ↦ (τ k) ^ p) ∧
    (∀ k, ‖xStar k‖ ≤ 1) ∧ (∀ k, ‖y k‖ ≤ 1) ∧
    (∀ x, HasSum (fun k ↦ (τ k * xStar k x) • y k) (toLinftyToL2CLM A x)) ∧
    s = ∑' k, (τ k) ^ p }

/-- Definitional expansion of `grothendieckNuclearPower`. -/
theorem grothendieckNuclearPower_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    grothendieckNuclearPower A p =
      sInf { s : ℝ | ∃ (τ : ℕ → ℝ) (xStar : ℕ → StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
          (y : ℕ → PiLp 2 (fun _ : Fin m ↦ ℝ)),
        (∀ k, 0 ≤ τ k) ∧ Summable (fun k ↦ (τ k) ^ p) ∧
        (∀ k, ‖xStar k‖ ≤ 1) ∧ (∀ k, ‖y k‖ ≤ 1) ∧
        (∀ x, HasSum (fun k ↦ (τ k * xStar k x) • y k) (toLinftyToL2CLM A x)) ∧
        s = ∑' k, (τ k) ^ p } := rfl

/-- Nonnegativity of `grothendieckNuclearPower`. -/
theorem grothendieckNuclearPower_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    0 ≤ grothendieckNuclearPower A p :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hτ, _, _, _, _, hs⟩ ↦
    hs ▸ tsum_nonneg fun k ↦ Real.rpow_nonneg (hτ k) p

/-- Upper bound on `grothendieckNuclearPower` from any countable Grothendieck representation. -/
theorem grothendieckNuclearPower_le_of_hasSum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    (τ : ℕ → ℝ) (xStar : ℕ → StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
    (y : ℕ → PiLp 2 (fun _ : Fin m ↦ ℝ))
    (hτ : ∀ k, 0 ≤ τ k) (hsum : Summable (fun k ↦ (τ k) ^ p))
    (hx : ∀ k, ‖xStar k‖ ≤ 1) (hy : ∀ k, ‖y k‖ ≤ 1)
    (hhas : ∀ x, HasSum (fun k ↦ (τ k * xStar k x) • y k) (toLinftyToL2CLM A x)) :
    grothendieckNuclearPower A p ≤ ∑' k, (τ k) ^ p :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hτ', _, _, _, _, hs⟩ ↦
      hs ▸ tsum_nonneg fun k ↦ Real.rpow_nonneg (hτ' k) p⟩
    ⟨τ, xStar, y, hτ, hsum, hx, hy, hhas, rfl⟩

private def dualFromVec {n : ℕ} (v : Fin n → ℝ) :
    StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ j : Fin n, v j * x.ofLp j
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Finset.mul_sum, RingHom.id_apply, smul_eq_mul, PiLp.smul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }

private lemma opNorm_dualFromVec_le {n : ℕ} (v : Fin n → ℝ) :
    ‖dualFromVec v‖ ≤ vecL1Norm v := by
  refine ContinuousLinearMap.opNorm_le_bound _ (vecL1Norm_nonneg v) fun x ↦ ?_
  change |∑ j : Fin n, v j * x.ofLp j| ≤ vecL1Norm v * ‖x‖
  calc |∑ j : Fin n, v j * x.ofLp j|
      ≤ ∑ j : Fin n, |v j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |v j| * |x.ofLp j| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul (v j) (x.ofLp j)
    _ ≤ ∑ j : Fin n, |v j| * ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg (v j))
    _ = vecL1Norm v * ‖x‖ := by rw [← Finset.sum_mul, vecL1Norm_def]

private lemma exists_grothendieck_of_finite {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp : 0 < p)
    {u : Fin r → Fin m → ℝ} {v : Fin r → Fin n → ℝ}
    (hA : A = ∑ q : Fin r, Matrix.vecMulVec (u q) (v q)) :
    ∃ (τ : ℕ → ℝ) (xStar : ℕ → StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)))
      (y : ℕ → PiLp 2 (fun _ : Fin m ↦ ℝ)),
      (∀ k, 0 ≤ τ k) ∧ Summable (fun k ↦ (τ k) ^ p) ∧
      (∀ k, ‖xStar k‖ ≤ 1) ∧ (∀ k, ‖y k‖ ≤ 1) ∧
      (∀ x, HasSum (fun k ↦ (τ k * xStar k x) • y k) (toLinftyToL2CLM A x)) ∧
      (∑' k, (τ k) ^ p) =
        ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ p := by
  let uVec : Fin r → PiLp 2 (fun _ : Fin m ↦ ℝ) := fun q ↦ WithLp.toLp 2 (u q)
  let lam : Fin r → ℝ := fun q ↦ ‖uVec q‖ * vecL1Norm (v q)
  let τ : ℕ → ℝ := fun k ↦ if hk : k < r then lam ⟨k, hk⟩ else 0
  let y : ℕ → PiLp 2 (fun _ : Fin m ↦ ℝ) := fun k ↦
    if hk : k < r then
      if ‖uVec ⟨k, hk⟩‖ = 0 then 0 else (‖uVec ⟨k, hk⟩‖)⁻¹ • uVec ⟨k, hk⟩
    else 0
  let xStar : ℕ → StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) := fun k ↦
    if hk : k < r then
      if vecL1Norm (v ⟨k, hk⟩) = 0 then 0
      else (vecL1Norm (v ⟨k, hk⟩))⁻¹ • dualFromVec (v ⟨k, hk⟩)
    else 0
  have hτ_nonneg : ∀ k, 0 ≤ τ k := fun k ↦ by
    dsimp only [τ]; split_ifs; exacts [mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg _), le_rfl]
  have hzero : ∀ k ∉ Finset.range r, (τ k) ^ p = 0 := fun k hk ↦ by
    have hge : ¬ (k < r) := by simpa [Finset.mem_range] using hk
    simp [τ, hge, Real.zero_rpow hp.ne']
  have hy_norm : ∀ k, ‖y k‖ ≤ 1 := fun k ↦ by
    dsimp only [y]; split_ifs with hk hu
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hu]
    · simp
  have hx_norm : ∀ k, ‖xStar k‖ ≤ 1 := fun k ↦ by
    dsimp only [xStar]; split_ifs with hk hv
    · simp
    · have hv_pos : 0 < vecL1Norm (v ⟨k, hk⟩) :=
        lt_of_le_of_ne (vecL1Norm_nonneg _) (Ne.symm hv)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
      exact (mul_le_mul_of_nonneg_left (opNorm_dualFromVec_le _)
        (inv_pos.mpr hv_pos).le).trans_eq (inv_mul_cancel₀ hv)
    · simp
  have hhas : ∀ x, HasSum (fun k ↦ (τ k * xStar k x) • y k) (toLinftyToL2CLM A x) := by
    intro x
    have hterm : ∀ q : Fin r,
        (τ q.val * xStar q.val x) • y q.val = (∑ j : Fin n, v q j * x.ofLp j) • uVec q := by
      intro q; have hlt : q.val < r := q.isLt
      by_cases hu : ‖uVec q‖ = 0
      · simp [τ, lam, y, hlt, norm_eq_zero.mp hu]
      · by_cases hv : vecL1Norm (v q) = 0
        · have hv0 : ∀ j : Fin n, v q j = 0 := fun j ↦ abs_eq_zero.mp (le_antisymm
            ((Finset.single_le_sum (fun c _ ↦ abs_nonneg (v q c))
              (Finset.mem_univ j)).trans hv.le) (abs_nonneg _))
          simp [τ, lam, xStar, hlt, hv, hv0]
        · simp only [τ, lam, xStar, y, hlt, ↓reduceDIte, hu, ↓reduceIte, hv, smul_apply,
            smul_eq_mul]
          change ((‖uVec q‖ * vecL1Norm (v q)) *
            ((vecL1Norm (v q))⁻¹ * ∑ j : Fin n, v q j * x.ofLp j)) •
            ((‖uVec q‖)⁻¹ • uVec q) = _
          rw [smul_smul]; congr 1; field_simp [hu, hv]
    have hsum_eq : ∑ k ∈ Finset.range r, (τ k * xStar k x) • y k = toLinftyToL2CLM A x := by
      rw [← Fin.sum_univ_eq_sum_range]; simp_rw [hterm]; ext i
      simp only [toLinftyToL2CLM_apply, hA, Matrix.sum_apply, Matrix.vecMulVec_apply]
      rw [ofLp_sum_smul]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by dsimp [uVec]; ring
    rw [← hsum_eq]
    refine hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) fun k hk ↦ ?_
    have hge : ¬ (k < r) := by simpa [Finset.mem_range] using hk
    simp [τ, hge]
  refine ⟨τ, xStar, y, hτ_nonneg, summable_of_ne_finset_zero hzero, hx_norm, hy_norm, hhas, ?_⟩
  rw [tsum_eq_sum hzero, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [τ, lam, uVec, q.isLt]

private lemma vecL1Norm_eval_le_one {n : ℕ}
    (f : StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ))) (hf : ‖f‖ ≤ 1) :
    vecL1Norm (fun j ↦ f (PiLp.single ⊤ j (1 : ℝ))) ≤ 1 := by
  let signVec : Fin n → ℝ := fun j ↦ if 0 ≤ f (PiLp.single ⊤ j (1 : ℝ)) then 1 else -1
  let x₀ : PiLp ⊤ (fun _ : Fin n ↦ ℝ) := WithLp.toLp ⊤ signVec
  have hx₀_norm : ‖x₀‖ ≤ 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun j ↦ ?_) zero_le_one
    dsimp [x₀, signVec]; split_ifs <;> norm_num
  have hx₀_eq : x₀ = ∑ j : Fin n, signVec j • PiLp.single ⊤ j (1 : ℝ) := by
    ext j
    rw [ofLp_sum_smul (p := ⊤) signVec (fun q ↦ PiLp.single ⊤ q (1 : ℝ)) j,
      Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [x₀]
  have heval : f x₀ = vecL1Norm (fun j ↦ f (PiLp.single ⊤ j (1 : ℝ))) := by
    rw [hx₀_eq, map_sum]; simp only [map_smul, smul_eq_mul, vecL1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [signVec]; split_ifs with hj
    exacts [by rw [one_mul, abs_of_nonneg hj], by rw [neg_one_mul, abs_of_neg (lt_of_not_ge hj)]]
  calc vecL1Norm (fun j ↦ f (PiLp.single ⊤ j (1 : ℝ)))
      = ‖f x₀‖ := by rw [heval, Real.norm_eq_abs, abs_of_nonneg (vecL1Norm_nonneg _)]
    _ ≤ ‖f‖ * ‖x₀‖ := f.le_opNorm x₀
    _ ≤ 1 * 1 := mul_le_mul hf hx₀_norm (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma finiteNuclearPower_le_grothendieckNuclearPower {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) :
    finiteNuclearPower A p ≤ grothendieckNuclearPower A p := by
  rw [grothendieckNuclearPower_def]
  refine le_csInf ?_ ?_
  · obtain ⟨τ, xStar, y, hτ, hsum, hx, hy, hhas, _⟩ :=
      exists_grothendieck_of_finite A hp (eq_sum_vecMulVec_cols A)
    exact ⟨_, τ, xStar, y, hτ, hsum, hx, hy, hhas, rfl⟩
  · rintro s ⟨τ, xStar, y, hτ, hsum, hx, hy, hhas, rfl⟩
    let u : ℕ → Fin m → ℝ := fun k ↦ (y k).ofLp
    let v : ℕ → Fin n → ℝ := fun k j ↦ xStar k (PiLp.single ⊤ j (1 : ℝ))
    have hu_norm : ∀ k, ‖WithLp.toLp 2 (u k)‖ ≤ 1 := fun k ↦ by simpa [u] using hy k
    have hv_norm : ∀ k, vecL1Norm (v k) ≤ 1 := fun k ↦
      vecL1Norm_eval_le_one (xStar k) (hx k)
    let B : ℕ → Matrix (Fin m) (Fin n) ℝ := fun N ↦
      A - ∑ k ∈ Finset.range N, Matrix.vecMulVec (τ k • u k) (v k)
    have hbound : ∀ N : ℕ, finiteNuclearPower A p ≤
        (∑ k ∈ Finset.range N, (τ k) ^ p) +
          ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ B N i j)‖ ^ p := by
      intro N
      let u' : Fin (N + n) → Fin m → ℝ :=
        Fin.append (fun k : Fin N ↦ τ k.val • u k.val) (fun j : Fin n ↦ fun i : Fin m ↦ B N i j)
      let v' : Fin (N + n) → Fin n → ℝ :=
        Fin.append (fun k : Fin N ↦ v k.val) (fun j : Fin n ↦ Pi.single j (1 : ℝ))
      have hdecomp : A = ∑ q : Fin (N + n), Matrix.vecMulVec (u' q) (v' q) := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ k : Fin N, Matrix.vecMulVec (u' (Fin.castAdd n k)) (v' (Fin.castAdd n k)) =
            ∑ k ∈ Finset.range N, Matrix.vecMulVec (τ k • u k) (v k) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [u', v']
        have h2 : ∑ j : Fin n, Matrix.vecMulVec (u' (Fin.natAdd N j)) (v' (Fin.natAdd N j)) =
            B N := by simpa [u', v'] using (eq_sum_vecMulVec_cols (B N)).symm
        rw [h1, h2, add_sub_cancel]
      refine (finiteNuclearPower_le_of_eq A p hdecomp).trans ?_
      rw [Fin.sum_univ_add]
      refine add_le_add ?_ ?_
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hu_k : ‖WithLp.toLp 2 (u' (Fin.castAdd n k))‖ ≤ τ k.val := by
          have hsmul : WithLp.toLp 2 (τ k.val • u k.val) = τ k.val • WithLp.toLp 2 (u k.val) :=
            rfl
          simp only [u', Fin.append_left]
          rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hτ k.val)]
          exact mul_le_of_le_one_right (hτ k.val) (hu_norm k.val)
        exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg _))
          ((mul_le_mul hu_k (by simpa [v'] using hv_norm k.val)
            (vecL1Norm_nonneg _) (hτ k.val)).trans_eq (mul_one _)) hp.le
      · refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [u', v', Fin.append_right]; rw [vecL1Norm_single_one, mul_one]
    have htend_col : ∀ j : Fin n,
        Tendsto (fun N ↦ ‖WithLp.toLp 2 (fun i : Fin m ↦ B N i j)‖ ^ p) atTop (𝓝 0) := by
      intro j
      let e_j : PiLp ⊤ (fun _ : Fin n ↦ ℝ) := PiLp.single ⊤ j (1 : ℝ)
      have hcol : ∀ N, WithLp.toLp 2 (fun i : Fin m ↦ B N i j) =
          toLinftyToL2CLM A e_j - ∑ k ∈ Finset.range N, (τ k * xStar k e_j) • y k := by
        intro N; ext i
        have hsum_i : (∑ k ∈ Finset.range N, (τ k * xStar k e_j) • y k).ofLp i =
            ∑ k ∈ Finset.range N, (Matrix.vecMulVec (τ k • u k) (v k)) i j := by
          rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
            ofLp_sum_smul (fun k : Fin N ↦ τ k.val * xStar k.val e_j) (fun k : Fin N ↦ y k.val)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [u, v, e_j, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
          ring
        simp only [B, Matrix.sub_apply, Matrix.sum_apply]
        rw [PiLp.sub_apply, toLinftyToL2CLM_single, hsum_i]
      have hnorm_lim : Tendsto (fun N ↦ ‖WithLp.toLp 2 (fun i : Fin m ↦ B N i j)‖)
          atTop (𝓝 0) := by
        simp_rw [hcol, ← dist_eq_norm, dist_comm (toLinftyToL2CLM A e_j)]
        exact tendsto_iff_dist_tendsto_zero.mp (hhas e_j).tendsto_sum_nat
      simpa [Real.zero_rpow hp.ne'] using hnorm_lim.rpow tendsto_const_nhds (Or.inr hp)
    have htend_sum : Tendsto (fun N ↦ ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ B N i j)‖ ^ p)
        atTop (𝓝 0) := by
      suffices h : ∀ s : Finset (Fin n),
          Tendsto (fun N ↦ ∑ j ∈ s, ‖WithLp.toLp 2 (fun i : Fin m ↦ B N i j)‖ ^ p)
            atTop (𝓝 0) from h Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; simpa using (htend_col a).add ih
    have htend_rhs : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, (τ k) ^ p) +
        ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ B N i j)‖ ^ p)
        atTop (𝓝 ((∑' k, (τ k) ^ p) + 0)) :=
      Tendsto.add hsum.hasSum.tendsto_sum_nat htend_sum
    rw [add_zero] at htend_rhs
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs (Eventually.of_forall hbound)

/-- Equivalence of finite and countable Grothendieck $p$-nuclear powers for all `0 < p`:
$\nucpow_p(A) = \nu_p(A)^p$. -/
theorem finiteNuclearPower_eq_grothendieckNuclearPower_of_pos {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) :
    finiteNuclearPower A p = grothendieckNuclearPower A p := by
  refine le_antisymm (finiteNuclearPower_le_grothendieckNuclearPower A hp) ?_
  rw [le_finiteNuclearPower_iff]
  intro r u v hA
  obtain ⟨τ, xStar, y, hτ, hsum, hx, hy, hhas, htsum⟩ :=
    exists_grothendieck_of_finite A hp hA
  exact (grothendieckNuclearPower_le_of_hasSum A p τ xStar y hτ hsum hx hy hhas).trans_eq htsum

/-- **Finite and countable conventions agree**: for every finite real matrix $A$ and every
$0 < p < 1$, $\nucpow_p(A) = \nu_p(A)^p$. -/
theorem finiteNuclearPower_eq_grothendieckNuclearPower {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) :
    finiteNuclearPower A p = grothendieckNuclearPower A p :=
  finiteNuclearPower_eq_grothendieckNuclearPower_of_pos A hp0

end NuclearPower

/-! ### 5. Aggregate Column Widths and Nuclear Approximation Numbers -/

section AggregateColumnWidth

/-- Aggregate column width $D_k(A)$ of $A \in \mathbb{R}^{m \times n}$, defined as the infimum of
$\sum_{j=1}^n \mathrm{dist}(A e_j, E)_2$ over linear subspaces
$E \subseteq \mathbb{R}^m$ of dimension at most $k$. -/
def aggregateColumnWidth {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  sInf { d : ℝ | ∃ E : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
    Module.finrank ℝ E ≤ k ∧
      d = ∑ j : Fin n,
        Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _) }

/-- Definitional expansion of `aggregateColumnWidth`. -/
theorem aggregateColumnWidth_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    aggregateColumnWidth A k =
      sInf { d : ℝ | ∃ E : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
        Module.finrank ℝ E ≤ k ∧
          d = ∑ j : Fin n,
            Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _) } := rfl

/-- Nonnegativity of `aggregateColumnWidth`. -/
theorem aggregateColumnWidth_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    0 ≤ aggregateColumnWidth A k :=
  Real.sInf_nonneg fun _ ⟨_, _, hd⟩ ↦ hd ▸ Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg

/-- Any subspace $E \subseteq \mathbb{R}^m$ with $\dim E \le k$ bounds `aggregateColumnWidth A k`
above by $\sum_j \mathrm{dist}(A e_j, E)_2$. -/
theorem aggregateColumnWidth_le_of_subspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hE : Module.finrank ℝ E ≤ k) :
    aggregateColumnWidth A k ≤
      ∑ j : Fin n, Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _) :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg⟩
    ⟨E, hE, rfl⟩

/-- Lower-bound characterization of `aggregateColumnWidth`. -/
theorem le_aggregateColumnWidth_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (a : ℝ) :
    a ≤ aggregateColumnWidth A k ↔
      ∀ E : Submodule ℝ (EuclideanSpace ℝ (Fin m)), Module.finrank ℝ E ≤ k →
        a ≤ ∑ j : Fin n,
          Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _) := by
  refine ⟨fun h E hE ↦ h.trans (aggregateColumnWidth_le_of_subspace A E hE), fun h ↦ ?_⟩
  exact le_csInf ⟨_, ⊥, by simp, rfl⟩ fun _ ⟨E, hE, hd⟩ ↦ hd ▸ h E hE

/-- Monotonicity of `aggregateColumnWidth` in the rank bound `k`. -/
theorem aggregateColumnWidth_mono_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    aggregateColumnWidth A k₂ ≤ aggregateColumnWidth A k₁ := by
  rw [le_aggregateColumnWidth_iff]
  exact fun E hE ↦ aggregateColumnWidth_le_of_subspace A E (hE.trans hk)

/-- When `m ≤ k`, `aggregateColumnWidth A k` vanishes. -/
theorem aggregateColumnWidth_eq_zero_of_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : m ≤ k) : aggregateColumnWidth A k = 0 := by
  refine le_antisymm ?_ (aggregateColumnWidth_nonneg A k)
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) ≤ k := by
    simpa [finrank_top, finrank_euclideanSpace_fin] using hk
  simpa [Submodule.top_coe, Metric.infDist_zero_of_mem] using
    aggregateColumnWidth_le_of_subspace A (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) htop

/-- Nuclear $1$-norm $\nu_1(C)$ of $C \in \mathbb{R}^{m \times n}$ viewed as an operator
$\ell_\infty^n \to \ell_2^m$. -/
def nuclearOneNorm {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  grothendieckNuclearPower C 1

/-- Definitional expansion of `nuclearOneNorm`. -/
theorem nuclearOneNorm_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    nuclearOneNorm C = grothendieckNuclearPower C 1 := rfl

/-- Nonnegativity of `nuclearOneNorm`. -/
theorem nuclearOneNorm_nonneg {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ nuclearOneNorm C := grothendieckNuclearPower_nonneg C 1

/-- Agreement of `nuclearOneNorm C` with `finiteNuclearPower C 1`. -/
theorem nuclearOneNorm_eq_finiteNuclearPower_one {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    nuclearOneNorm C = finiteNuclearPower C 1 :=
  (finiteNuclearPower_eq_grothendieckNuclearPower_of_pos C zero_lt_one).symm

/-- **Column norm formula for $\nu_1$**: for every $C \in \mathbb{R}^{m \times n}$,
$\nu_1(C) = \sum_{j=1}^n \|C e_j\|_2$. -/
theorem nuclearOneNorm_eq_sum_col_norm {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    nuclearOneNorm C = ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ C i j)‖ := by
  rw [nuclearOneNorm_eq_finiteNuclearPower_one]
  refine le_antisymm ?_ ?_
  · have h := finiteNuclearPower_le_of_eq C 1 (eq_sum_vecMulVec_cols C)
    exact h.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [vecL1Norm_single_one, mul_one, Real.rpow_one])
  · rw [le_finiteNuclearPower_iff]
    intro r u v hC
    have hcol : ∀ j : Fin n,
        ‖WithLp.toLp 2 (fun i : Fin m ↦ C i j)‖ ≤
          ∑ q : Fin r, |v q j| * ‖WithLp.toLp 2 (u q)‖ := by
      intro j
      have hvec : WithLp.toLp 2 (fun i : Fin m ↦ C i j) =
          ∑ q : Fin r, v q j • WithLp.toLp 2 (u q) := by
        ext i; rw [ofLp_sum_smul (fun q ↦ v q j) (fun q ↦ WithLp.toLp 2 (u q)), hC]
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [hvec]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])
    calc ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ C i j)‖
        ≤ ∑ j : Fin n, ∑ q : Fin r, |v q j| * ‖WithLp.toLp 2 (u q)‖ :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = ∑ q : Fin r, ∑ j : Fin n, |v q j| * ‖WithLp.toLp 2 (u q)‖ := Finset.sum_comm
      _ = ∑ q : Fin r, (‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q)) ^ (1 : ℝ) :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [← Finset.sum_mul, vecL1Norm_def, Real.rpow_one, mul_comm]

/-- **Approximation-number identification of aggregate column widths**:
for every $A \in \mathbb{R}^{m \times n}$ and $k \in \mathbb{N}$,
$\inf_{\mathrm{rank}(B) \le k} \nu_1(A - B) = D_k(A)$. -/
theorem aggregateColumnWidth_eq_inf_nuclearOneNorm_sub {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    sInf { d : ℝ | ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.rank ≤ k ∧ d = nuclearOneNorm (A - B) } = aggregateColumnWidth A k := by
  let S : Set ℝ := { d : ℝ | ∃ B : Matrix (Fin m) (Fin n) ℝ,
    B.rank ≤ k ∧ d = nuclearOneNorm (A - B) }
  have hS_ne : S.Nonempty := ⟨_, 0, by simp, rfl⟩
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  refine le_antisymm ?_ ?_
  · rw [le_aggregateColumnWidth_iff]
    intro E hE
    let B : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ (E.starProjection (WithLp.toLp 2 (fun r ↦ A r j))).ofLp i
    have hB_rank : B.rank ≤ k := by
      have hrange : LinearMap.range B.mulVecLin ≤ Submodule.map e.toLinearMap E := by
        rintro y ⟨x, rfl⟩
        refine ⟨∑ j : Fin n, x j • E.starProjection (WithLp.toLp 2 (fun r ↦ A r j)),
          E.sum_mem fun j _ ↦ E.smul_mem _ (E.starProjection_apply_mem _), ?_⟩
        ext i
        change (∑ j : Fin n, x j •
          E.starProjection (WithLp.toLp 2 (fun r ↦ A r j))).ofLp i = B.mulVecLin x i
        rw [ofLp_sum_smul]; simp [B, Matrix.mulVec, dotProduct, mul_comm]
      calc B.rank
          = Module.finrank ℝ (LinearMap.range B.mulVecLin) := rfl
        _ ≤ Module.finrank ℝ (Submodule.map e.toLinearMap E) := Submodule.finrank_mono hrange
        _ = Module.finrank ℝ E := e.finrank_map_eq E
        _ ≤ k := hE
    have hdist : nuclearOneNorm (A - B) =
        ∑ j : Fin n, Metric.infDist (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) (E : Set _) := by
      rw [nuclearOneNorm_eq_sum_col_norm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : WithLp.toLp 2 (fun i : Fin m ↦ (A - B) i j) =
          WithLp.toLp 2 (fun i : Fin m ↦ A i j) -
            E.starProjection (WithLp.toLp 2 (fun i : Fin m ↦ A i j)) := by ext i; simp [B]
      rw [hcol, ← dist_eq_norm, E.dist_starProjection_eq_infDist]
    have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact nuclearOneNorm_nonneg _⟩
    have hB_mem : nuclearOneNorm (A - B) ∈ S := ⟨B, hB_rank, rfl⟩
    exact (csInf_le hS_bdd hB_mem).trans_eq hdist
  · refine le_csInf hS_ne ?_
    rintro _ ⟨B, hB, rfl⟩
    let E : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
      Submodule.map e.symm.toLinearMap (LinearMap.range B.mulVecLin)
    have hE_rank : Module.finrank ℝ E ≤ k := by rw [e.symm.finrank_map_eq]; exact hB
    have hcol_mem : ∀ j : Fin n, WithLp.toLp 2 (fun i : Fin m ↦ B i j) ∈ E := by
      intro j; rw [Submodule.mem_map]
      refine ⟨B.mulVecLin (Pi.single j (1 : ℝ)), ⟨Pi.single j (1 : ℝ), rfl⟩, ?_⟩
      ext i; simp [e, Matrix.mulVec_single]
    refine (aggregateColumnWidth_le_of_subspace A E hE_rank).trans ?_
    rw [nuclearOneNorm_eq_sum_col_norm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnorm : dist (WithLp.toLp 2 (fun i : Fin m ↦ A i j))
        (WithLp.toLp 2 (fun i : Fin m ↦ B i j)) =
        ‖WithLp.toLp 2 (fun i : Fin m ↦ (A - B) i j)‖ := by rw [dist_eq_norm]; congr 1
    exact (Metric.infDist_le_dist_of_mem (hcol_mem j)).trans_eq hnorm

end AggregateColumnWidth

/-! ### 6. Non-Vacuity Witnesses on $n = 2$ -/

section NonVacuityWitnesses

/-- The $2 \times 2$ prefix matrix $T_2$ is nonzero. -/
theorem prefixMatrix_two_ne_zero : prefixMatrix 2 ≠ 0 := prefixMatrix_ne_zero (by norm_num)

/-- The determinant of $T_2$ is $1$. -/
theorem det_prefixMatrix_two : (prefixMatrix 2).det = 1 := det_prefixMatrix 2

/-- The rank of $T_2$ is $2$. -/
theorem rank_prefixMatrix_two : (prefixMatrix 2).rank = 2 := rank_prefixMatrix 2

private lemma prefixMatrix_two_entries :
    prefixMatrix 2 0 0 = 1 ∧ prefixMatrix 2 0 1 = 0 ∧
      prefixMatrix 2 1 0 = 1 ∧ prefixMatrix 2 1 1 = 1 := by
  simp only [prefixMatrix_apply, Fin.le_def, Fin.val_zero, Fin.val_one]; norm_num

private lemma norm_col0_prefixMatrix_two :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 0)‖ = Real.sqrt 2 := by
  obtain ⟨h00, _, h10, _⟩ := prefixMatrix_two_entries
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_two, h00, h10]; norm_num

private lemma norm_col1_prefixMatrix_two :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 1)‖ = 1 := by
  obtain ⟨_, h01, _, h11⟩ := prefixMatrix_two_entries
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_two, h01, h11]; norm_num

/-- Exact Frobenius norm of $T_2$: $\|T_2\|_{\mathrm{F}} = \sqrt{3}$. -/
theorem frobeniusNorm_prefixMatrix_two : frobeniusNorm (prefixMatrix 2) = Real.sqrt 3 := by
  obtain ⟨h00, h01, h10, h11⟩ := prefixMatrix_two_entries
  rw [frobeniusNorm_eq_sqrt_sum_sq]; simp_rw [Fin.sum_univ_two]; rw [h00, h01, h10, h11]; norm_num

/-- Exact maximum Euclidean row norm of $T_2$: $\|T_2\|_{2 \to \infty} = \sqrt{2}$. -/
theorem normTwoToInfty_prefixMatrix_two : normTwoToInfty (prefixMatrix 2) = Real.sqrt 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := prefixMatrix_two_entries
  refine le_antisymm ?_ ?_
  · rw [normTwoToInfty_le_iff _ (Real.sqrt_nonneg 2), Fin.forall_fin_two]
    simp_rw [Fin.sum_univ_two]; rw [h00, h01, h10, h11]; norm_num
  · have h := sqrt_sum_sq_row_le_normTwoToInfty (prefixMatrix 2) 1
    rw [Fin.sum_univ_two, h10, h11] at h; norm_num at h; exact h

/-- Exact $\ell_1$ operator norm of the $2 \times 2$ identity matrix: $\|I_2\|_{1 \to 1} = 1$. -/
theorem normOneToOne_one_two : normOneToOne (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [normOneToOne_le_iff _ zero_le_one, Fin.forall_fin_two]
    simp only [Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, abs_one, abs_zero, add_zero, zero_add, le_refl, and_self]
  · simpa [Fin.sum_univ_two] using sum_abs_col_le_normOneToOne (1 : Matrix (Fin 2) (Fin 2) ℝ) 0

/-- Exact $\ell_1 \to \ell_2$ norm of the $2 \times 2$ identity matrix: $\|I_2\|_{1 \to 2} = 1$. -/
theorem normOneToTwo_one_two : normOneToTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [normOneToTwo_le_iff _ zero_le_one, Fin.forall_fin_two]
    simp only [Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_add, Real.sqrt_one, le_refl, and_self]
  · simpa [Fin.sum_univ_two] using sqrt_sum_sq_col_le_normOneToTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) 0

/-- Witness factorization $T_2 = T_2 I_2$ bounding $\cfrob(T_2) \le \sqrt{3 / 2}$. -/
theorem cfrob_prefixMatrix_two_le : cfrob (prefixMatrix 2) ≤ Real.sqrt (3 / 2) := by
  have h := cfrob_le_of_mul_eq (Matrix.mul_one (prefixMatrix 2))
  rw [frobeniusNorm_prefixMatrix_two, normOneToOne_one_two, mul_one,
    ← Real.sqrt_div (by norm_num)] at h; simpa using h

/-- Witness factorization $T_2 = T_2 I_2$ bounding $\ctwo(T_2) \le \sqrt{2}$. -/
theorem ctwo_prefixMatrix_two_le : ctwo (prefixMatrix 2) ≤ Real.sqrt 2 := by
  simpa [normTwoToInfty_prefixMatrix_two, normOneToOne_one_two] using
    ctwo_le_of_mul_eq (Matrix.mul_one (prefixMatrix 2))

/-- Witness factorization $T_2 = T_2 I_2$ bounding $\gfrob(T_2) \le \sqrt{3 / 2}$. -/
theorem gammaFrob_prefixMatrix_two_le : gammaFrob (prefixMatrix 2) ≤ Real.sqrt (3 / 2) :=
  (gammaFrob_le_cfrob (prefixMatrix 2)).trans cfrob_prefixMatrix_two_le

/-- Witness factorization $T_2 = T_2 I_2$ bounding $\gamma_2(T_2) \le \sqrt{2}$. -/
theorem gammaTwo_prefixMatrix_two_le : gammaTwo (prefixMatrix 2) ≤ Real.sqrt 2 :=
  (gammaTwo_le_ctwo (prefixMatrix 2)).trans ctwo_prefixMatrix_two_le

/-- Strict positivity of $\cfrob(T_2)$. -/
theorem cfrob_prefixMatrix_two_pos : 0 < cfrob (prefixMatrix 2) := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  refine hpos.trans_le ?_
  rw [le_cfrob_iff]
  intro r L R hLR
  have h1 : (1 : ℝ) ≤ frobeniusNorm L * normOneToOne R := by
    have h00 : |(prefixMatrix 2) 0 0| = 1 := by simp [prefixMatrix_apply]
    rw [← h00, ← hLR, Matrix.mul_apply]
    calc |∑ q : Fin r, L 0 q * R q 0|
        ≤ ∑ q : Fin r, |L 0 q * R q 0| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin r, |L 0 q| * |R q 0| := Finset.sum_congr rfl fun q _ ↦ abs_mul _ _
      _ ≤ ∑ q : Fin r, frobeniusNorm L * |R q 0| := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hsq : L 0 q ^ 2 ≤ frobeniusNorm L ^ 2 := by
            rw [frobeniusNorm_sq_eq_sum_sq]
            exact (Finset.single_le_sum (fun q' _ ↦ sq_nonneg (L 0 q'))
              (Finset.mem_univ q)).trans (Finset.single_le_sum
              (fun i _ ↦ Finset.sum_nonneg fun q' _ ↦ sq_nonneg (L i q'))
              (Finset.mem_univ (0 : Fin 2)))
          exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (frobeniusNorm_nonneg L))
      _ = frobeniusNorm L * ∑ q : Fin r, |R q 0| := (Finset.mul_sum _ _ _).symm
      _ ≤ frobeniusNorm L * normOneToOne R :=
          mul_le_mul_of_nonneg_left (sum_abs_col_le_normOneToOne R 0) (frobeniusNorm_nonneg L)
  rw [div_mul_eq_mul_div, one_div]
  exact (inv_eq_one_div (Real.sqrt 2)).symm ▸ div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg 2)

/-- Strict positivity of $\ctwo(T_2)$. -/
theorem ctwo_prefixMatrix_two_pos : 0 < ctwo (prefixMatrix 2) :=
  cfrob_prefixMatrix_two_pos.trans_le (cfrob_le_ctwo (prefixMatrix 2))

/-- Upper bound witness for aggregate column width: $D_1(T_2) \le 1$. -/
theorem aggregateColumnWidth_prefixMatrix_two_one_le :
    aggregateColumnWidth (prefixMatrix 2) 1 ≤ 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v}
  have hE : Module.finrank ℝ E ≤ 1 := (finrank_span_singleton (fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h; norm_num [v] at h1)).le
  refine (aggregateColumnWidth_le_of_subspace (prefixMatrix 2) E hE).trans ?_
  rw [Fin.sum_univ_two]
  have hv_mem : v ∈ E := Submodule.subset_span (Set.mem_singleton v)
  have hcol1 : WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 1) = v := by
    ext i; fin_cases i <;> simp [v, prefixMatrix_apply]
  have hd1 := Metric.infDist_zero_of_mem (hcol1 ▸ hv_mem)
  have hd0 :
      Metric.infDist (WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 0)) (E : Set _) ≤ 1 := by
    refine (Metric.infDist_le_dist_of_mem hv_mem).trans_eq ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v, prefixMatrix_apply]
  linarith

/-- Lower bound witness for aggregate column width: $1 / \sqrt{2} \le D_1(T_2)$. -/
theorem one_div_sqrt_two_le_aggregateColumnWidth_prefixMatrix_two_one :
    1 / Real.sqrt 2 ≤ aggregateColumnWidth (prefixMatrix 2) 1 := by
  rw [le_aggregateColumnWidth_iff]
  intro E hE
  let t₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 0)
  let t₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 1)
  rw [Fin.sum_univ_two]
  change 1 / Real.sqrt 2 ≤ Metric.infDist t₀ (E : Set _) + Metric.infDist t₁ (E : Set _)
  rw [← E.dist_starProjection_eq_infDist t₀, ← E.dist_starProjection_eq_infDist t₁,
    dist_eq_norm, dist_eq_norm]
  set x₀ := E.starProjection t₀; set x₁ := E.starProjection t₁
  have hx₀ : x₀ ∈ E := E.starProjection_apply_mem t₀
  have hx₁ : x₁ ∈ E := E.starProjection_apply_mem t₁
  by_cases hbot : E = ⊥
  · rw [show x₀ = 0 by simpa [hbot] using hx₀, show x₁ = 0 by simpa [hbot] using hx₁,
      sub_zero, sub_zero, norm_col0_prefixMatrix_two, norm_col1_prefixMatrix_two]
    have hsqrt : 1 / Real.sqrt 2 ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.one_le_sqrt.mpr (by norm_num))
    linarith [Real.sqrt_nonneg 2]
  · obtain ⟨w, hwE, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let v : EuclideanSpace ℝ (Fin 2) := (‖w‖)⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hspan_eq : Submodule.span ℝ {v} = E := by
      refine Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (E.smul_mem _ hwE))) ?_
      rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero))]
      exact hE
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ E.sub_mem hx₀ hx₁)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ hx₁)
    set v₀ := v.ofLp 0; set v₁ := v.ofLp 1
    have hv_sq : v₀ ^ 2 + v₁ ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [v₀, v₁, Real.norm_eq_abs, sq_abs] using hsq
    have htri : ‖(t₀ - t₁) - (x₀ - x₁)‖ ≤ ‖t₀ - x₀‖ + ‖t₁ - x₁‖ := by
      rw [show (t₀ - t₁) - (x₀ - x₁) = (t₀ - x₀) - (t₁ - x₁) by abel]
      exact norm_sub_le (t₀ - x₀) (t₁ - x₁)
    have hsq1 : v₁ ^ 2 ≤ (‖t₀ - x₀‖ + ‖t₁ - x₁‖) ^ 2 := by
      have h1 : v₁ ^ 2 ≤ ‖(t₀ - t₁) - (x₀ - x₁)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hc]
        have h0 : (t₀ - t₁).ofLp 0 = 1 := by simp [t₀, t₁, prefixMatrix_apply]
        have h1' : (t₀ - t₁).ofLp 1 = 0 := by simp [t₀, t₁, prefixMatrix_apply]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, h1', Real.norm_eq_abs,
          sq_abs]; nlinarith [sq_nonneg (v₀ - c)]
      exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) htri 2)
    have hsq2 : v₀ ^ 2 ≤ ‖t₁ - x₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hd]
      have h0 : t₁.ofLp 0 = 0 := by simp [t₁, prefixMatrix_apply]
      have h1' : t₁.ofLp 1 = 1 := by simp [t₁, prefixMatrix_apply]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, h1', Real.norm_eq_abs,
        sq_abs]; nlinarith [sq_nonneg (v₁ - d)]
    have hle2 : ‖t₁ - x₁‖ ^ 2 ≤ (‖t₀ - x₀‖ + ‖t₁ - x₁‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) 2
    calc 1 / Real.sqrt 2
        = Real.sqrt (1 / 2) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      _ ≤ Real.sqrt ((‖t₀ - x₀‖ + ‖t₁ - x₁‖) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ‖t₀ - x₀‖ + ‖t₁ - x₁‖ :=
          Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Strict positivity of $D_1(T_2)$. -/
theorem aggregateColumnWidth_prefixMatrix_two_one_pos :
    0 < aggregateColumnWidth (prefixMatrix 2) 1 :=
  (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).trans_le
    one_div_sqrt_two_le_aggregateColumnWidth_prefixMatrix_two_one

/-- Exact nuclear $1$-norm of $T_2$: $\nu_1(T_2) = \sqrt{2} + 1$. -/
theorem nuclearOneNorm_prefixMatrix_two :
    nuclearOneNorm (prefixMatrix 2) = Real.sqrt 2 + 1 := by
  rw [nuclearOneNorm_eq_sum_col_norm, Fin.sum_univ_two,
    norm_col0_prefixMatrix_two, norm_col1_prefixMatrix_two]

private lemma rpow_sum_le_sum_rpow_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hp0.le hp1).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (f a ^ p))

/-- Two-sided non-vacuity bounds on $\nucpow_p(T_2)$ for $0 < p \le 1$:
$\sqrt{2}^p \le \nucpow_p(T_2) \le \sqrt{2}^p + 1$. -/
theorem finiteNuclearPower_prefixMatrix_two_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Real.sqrt 2 ^ p ≤ finiteNuclearPower (prefixMatrix 2) p ∧
      finiteNuclearPower (prefixMatrix 2) p ≤ Real.sqrt 2 ^ p + 1 := by
  refine ⟨?_, ?_⟩
  · rw [le_finiteNuclearPower_iff]
    intro r u v hA
    have hcol0 : Real.sqrt 2 ≤ ∑ q : Fin r, ‖WithLp.toLp 2 (u q)‖ * vecL1Norm (v q) := by
      have hvec : WithLp.toLp 2 (fun i : Fin 2 ↦ prefixMatrix 2 i 0) =
          ∑ q : Fin r, v q 0 • WithLp.toLp 2 (u q) := by
        ext i
        rw [ofLp_sum_smul (fun q ↦ v q 0) (fun q ↦ WithLp.toLp 2 (u q)), hA]
        simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [← norm_col0_prefixMatrix_two, hvec]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v q j)) (Finset.mem_univ (0 : Fin 2)))
        (norm_nonneg _)
    exact (Real.rpow_le_rpow (Real.sqrt_nonneg 2) hcol0 hp0.le).trans
      (rpow_sum_le_sum_rpow_of_pos Finset.univ
        (fun q _ ↦ mul_nonneg (norm_nonneg _) (vecL1Norm_nonneg (v q))) hp0 hp1)
  · have h := finiteNuclearPower_le_of_eq (prefixMatrix 2) p
      (eq_sum_vecMulVec_cols (prefixMatrix 2))
    rw [Fin.sum_univ_two, norm_col0_prefixMatrix_two, norm_col1_prefixMatrix_two,
      vecL1Norm_single_one, vecL1Norm_single_one, mul_one, mul_one, Real.one_rpow] at h
    exact h

/-- Strict positivity of $\nucpow_p(T_2)$ for $0 < p \le 1$. -/
theorem finiteNuclearPower_prefixMatrix_two_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < finiteNuclearPower (prefixMatrix 2) p :=
  (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) p).trans_le
    (finiteNuclearPower_prefixMatrix_two_bounds hp0 hp1).1

end NonVacuityWitnesses

end

end Papers.arxiv_2607_28703

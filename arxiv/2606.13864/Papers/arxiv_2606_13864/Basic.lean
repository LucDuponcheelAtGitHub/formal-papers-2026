module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "The
   Generalized Fisher Transformation: Finite-Sample Properties and Inference", arXiv:2606.13864
   (v1), https://arxiv.org/abs/2606.13864. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.QuotientAffineDistance
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.LinearAlgebra.Matrix.KacMurdockSzego
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.PartialCorrelation.Basic

/-!
# The Generalized Fisher Transformation: Carriers, Elimination Operators, and Special Structures

This module formalizes the foundational carriers, vectorization and half-vectorization operators,
the de-duplication identity (Lemma A.1), correlation parameterizations ($\varrho$, $\phi$,
$\gamma$), sample covariance and correlation invariance, the exact $2 \times 2$ Fisher
specialization, the $n \times n$ equicorrelation GFT formula, and positive definiteness of
Toeplitz correlation matrices from `arXiv:2606.13864v1` (*The Generalized Fisher Transformation:
Finite-Sample Properties and Inference* by Ilya Archakov and Peter Reinhard Hansen).

## Main declarations

* `Papers.«arxiv-2606.13864».StrictLowerTri`, `Papers.«arxiv-2606.13864».card_strictLowerTri`,
  `Papers.«arxiv-2606.13864».nonempty_strictLowerTri_iff`: strictly lower-triangular index type of
  cardinality $d = n(n - 1) / 2$.
* `Papers.«arxiv-2606.13864».vecl`, `Papers.«arxiv-2606.13864».elimMatrix`,
  `Papers.«arxiv-2606.13864».commMatrix`, `Papers.«arxiv-2606.13864».symmMatrix`,
  `Papers.«arxiv-2606.13864».diagSelectMatrix`, `Papers.«arxiv-2606.13864».dedupIsometry`:
  strictly lower-triangular half-vectorization $\mathrm{vecl}$, elimination matrix $E_l$,
  commutation matrix $K_n$, symmetrizer $N_n = \tfrac{1}{2}(I_{n^2} + K_n)$, diagonal-selection
  matrix $M_d$, and de-duplication isometry $J = \sqrt{2}\,N_n E_l'$.
* `Papers.«arxiv-2606.13864».elimMatrix_mul_symmMatrix_mul_transpose`,
  `Papers.«arxiv-2606.13864».dedupIsometry_transpose_mul_self`,
  `Papers.«arxiv-2606.13864».l2_opNorm_dedupIsometry`,
  `Papers.«arxiv-2606.13864».l2_opNorm_dedupIsometry_transpose`: Lemma A.1 (`lem:dedup`),
  $E_l N_n E_l' = \tfrac{1}{2} I_d$, $J' J = I_d$, and $\|J\|_2 = \|J'\|_2 = 1$ for $n \ge 2$.
* `Papers.«arxiv-2606.13864».IsCorrelationMatrix`, `Papers.«arxiv-2606.13864».matrixLog`,
  `Papers.«arxiv-2606.13864».matrixExp`, `Papers.«arxiv-2606.13864».rhoVec`,
  `Papers.«arxiv-2606.13864».fisherScalar`, `Papers.«arxiv-2606.13864».phiVec`,
  `Papers.«arxiv-2606.13864».gftVec`: positive-definite correlation matrices and the three
  coordinate mappings $\varrho(C) = \mathrm{vecl}(C)$, $\phi(C)$, and
  $\gamma(C) = \mathrm{vecl}(\log C)$.
* `Papers.«arxiv-2606.13864».bivariateCorr`, `Papers.«arxiv-2606.13864».matrixLog_bivariateCorr`,
  `Papers.«arxiv-2606.13864».gftVec_bivariateCorr_eq_phiVec`: exact $2 \times 2$ matrix logarithm
  formula and coincidence of $\gamma(C)$ with Fisher's $z$-transformation for $n = 2$.
* `Papers.«arxiv-2606.13864».equicorrMatrix`,
  `Papers.«arxiv-2606.13864».isCorrelationMatrix_equicorrMatrix`,
  `Papers.«arxiv-2606.13864».gftVec_equicorrMatrix_apply`: Footnote 2 equicorrelation GFT formula
  $\gamma_a(C_{\mathrm{eq}}(\rho)) = \tfrac{1}{n}\log(1 + n\tfrac{\rho}{1 - \rho})$.
* `Papers.«arxiv-2606.13864».toeplitzCorrMatrix`,
  `Papers.«arxiv-2606.13864».isCorrelationMatrix_toeplitzCorrMatrix`: positive definiteness and
  correlation structure of the Toeplitz matrix $C_{ij} = \rho^{|i - j|}$ for $|\rho| < 1$.
* `Papers.«arxiv-2606.13864».sampleMean`, `Papers.«arxiv-2606.13864».sampleCov`,
  `Papers.«arxiv-2606.13864».sampleCorr`, `Papers.«arxiv-2606.13864».sampleCorr_affine_diag`:
  sample mean, sample covariance, sample correlation, and positive diagonal scale-location
  invariance.

## Source correspondence

* `GFTfinitesample.tex` (`arXiv:2606.13864v1`):
  * Section 1 (lines 78–96): GFT definition $\gamma(C) = \mathrm{vecl}(\log C)$ and $2 \times 2$
    Fisher transformation specialization.
  * Section 2 (lines 127–171): sample covariance $\hat{\Sigma}$, sample
    correlation $\hat{C}$, scale-location invariance $Y = D X + b$, and coordinate vectors
    $\varrho$, $\phi$, $\gamma$.
  * Section 3.1 (Eq. (2), lines 223–231): Toeplitz correlation
    matrix $C_{ij} = \rho^{|i - j|}$.
  * Section 3.2 (Footnote 2, lines 269–271): equicorrelation GFT coordinate identity
    $\gamma_a = \tfrac{1}{n}\log(1 + n\tfrac{\rho}{1 - \rho})$.
  * Section 4.1 & Appendix A (Lemma A.1, lines 621–628, 779–789): operators $E_l$,
    $K_n$, $N_n$, $M_d$ and the de-duplication identity $E_l N_n E_l' = \tfrac{1}{2} I_d$.

## Formalization notes

* `GFTfinitesample.tex:132` (`arXiv:2606.13864v1`) states that $Y = D X + b$ preserves $C$ and
  $\hat{C}$ for any nonsingular diagonal matrix $D$. `sampleCorr_affine_diag` and
  `covToCorr_conj_diagonal_of_pos` formalize positive-diagonal invariance ($d_i > 0$),
  `covToCorr_conj_diagonal_of_mul_pos` and `sampleCorr_affine_diag_of_mul_pos` extend this to all
  same-sign nonzero diagonal scalings ($d_i d_j > 0$), and `InferenceLimits.lean` commits the
  positive-definite counterexamples `sampleCorr_affine_diag_counterexample` and
  `popCorr_affine_diag_counterexample` for $D = \mathrm{diag}(-1, 1)$.
* `GFTfinitesample.tex:782` (`lem:dedup`, `arXiv:2606.13864v1`) states $\|J\|_2 = 1$, tacitly
  assuming $n \ge 2$ so that $d = n(n - 1)/2 \ge 1$. For $n < 2$, `StrictLowerTri n` is empty
  ($d = 0$) and $\|J\|_2 = 0 \ne 1$ (`l2_opNorm_dedupIsometry_of_lt_two`), so
  `l2_opNorm_dedupIsometry` and `l2_opNorm_dedupIsometry_transpose` carry `2 ≤ n`.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Kronecker MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2606_13864

/-! ### 1. Strictly lower-triangular index carrier `StrictLowerTri` -/

/-- The index type of strictly lower-triangular positions `(i, j)` with `j < i` in an `n × n`
matrix. Its cardinality is $d = n(n - 1) / 2$. -/
abbrev StrictLowerTri (n : ℕ) : Type :=
  TauCeti.strictLowerTriangle n

/-- Row index $i$ of a strictly lower-triangular pair $p = (i, j)$ ($j < i$). -/
@[expose]
def StrictLowerTri.row {n : ℕ} (p : StrictLowerTri n) : Fin n :=
  p.1.1

/-- Column index $j$ of a strictly lower-triangular pair $p = (i, j)$ ($j < i$). -/
@[expose]
def StrictLowerTri.col {n : ℕ} (p : StrictLowerTri n) : Fin n :=
  p.1.2

/-- For every $p \in \mathrm{StrictLowerTri}(n)$, the column index is strictly less than the row
index ($j < i$). -/
theorem StrictLowerTri.col_lt_row {n : ℕ} (p : StrictLowerTri n) : p.col < p.row :=
  p.2

/-- For every $p \in \mathrm{StrictLowerTri}(n)$, the row and column indices are distinct. -/
theorem StrictLowerTri.row_ne_col {n : ℕ} (p : StrictLowerTri n) : p.row ≠ p.col :=
  ne_of_gt p.2

/-- For every $p \in \mathrm{StrictLowerTri}(n)$, the column and row indices are distinct. -/
theorem StrictLowerTri.col_ne_row {n : ℕ} (p : StrictLowerTri n) : p.col ≠ p.row :=
  ne_of_lt p.2

/-- The number of strictly lower-triangular entries in an $n \times n$ matrix is
$d = n(n - 1) / 2$. -/
theorem card_strictLowerTri (n : ℕ) :
    Fintype.card (StrictLowerTri n) = n * (n - 1) / 2 := by
  have hswap : Fintype.card (StrictLowerTri n) =
      Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} :=
    Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1.swap, p.2⟩
        invFun := fun p ↦ ⟨p.1.swap, p.2⟩
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
  have hdiag : Fintype.card {ij : Fin n × Fin n // ij.1 = ij.2} = n := by
    calc Fintype.card {ij : Fin n × Fin n // ij.1 = ij.2}
      _ = Fintype.card (Fin n) :=
        Fintype.card_congr
          { toFun := fun p ↦ p.1.1
            invFun := fun i ↦ ⟨(i, i), rfl⟩
            left_inv := fun ⟨⟨i, j⟩, (h : i = j)⟩ ↦ by subst h; rfl
            right_inv := fun _ ↦ rfl }
      _ = n := Fintype.card_fin n
  have hne : Fintype.card {ij : Fin n × Fin n // ij.1 ≠ ij.2} =
      Fintype.card (StrictLowerTri n) + Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun p ↦
          if h : p.1.2 < p.1.1 then Sum.inl ⟨p.1, h⟩
          else Sum.inr ⟨p.1, lt_of_le_of_ne (not_lt.mp h) p.2⟩
        invFun := Sum.elim (fun p ↦ ⟨p.1, ne_of_gt p.2⟩) (fun p ↦ ⟨p.1, ne_of_lt p.2⟩)
        left_inv := fun p ↦ by
          dsimp
          split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨p, hp⟩ | ⟨p, hp⟩
          · dsimp
            split_ifs
            rfl
          · dsimp
            split_ifs with h
            · exact False.elim (not_lt_of_gt hp h)
            · rfl }
  have htot : Fintype.card {ij : Fin n × Fin n // ij.1 = ij.2} +
      Fintype.card {ij : Fin n × Fin n // ij.1 ≠ ij.2} = n * n := by
    change Fintype.card {x : Fin n × Fin n // x.1 = x.2} +
      Fintype.card {x : Fin n × Fin n // ¬x.1 = x.2} = n * n
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _),
      Fintype.card_prod, Fintype.card_fin]
  have h2 : 2 * Fintype.card (StrictLowerTri n) + n = n * n := by
    omega
  have hmul : 2 * Fintype.card (StrictLowerTri n) = n * (n - 1) := by
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      nlinarith
  omega

/-- `StrictLowerTri n` is nonempty if and only if $2 \le n$. -/
theorem nonempty_strictLowerTri_iff {n : ℕ} :
    Nonempty (StrictLowerTri n) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨⟨⟨i, j⟩, hji⟩⟩
    omega
  · intro hn
    exact ⟨⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp⟩⟩

/-- Scoped `Nonempty` instance for `StrictLowerTri n` when `[Fact (2 ≤ n)]`. -/
scoped instance instNonemptyStrictLowerTriOfGeTwo (n : ℕ) [Fact (2 ≤ n)] :
    Nonempty (StrictLowerTri n) :=
  nonempty_strictLowerTri_iff.mpr Fact.out

/-- The unique strictly lower-triangular index `(1, 0)` when $n = 2$. -/
@[expose]
def strictLowerTriTwo : StrictLowerTri 2 :=
  ⟨(1, 0), by decide⟩

/-- For $n = 2$, every element of `StrictLowerTri 2` equals `strictLowerTriTwo`. -/
theorem strictLowerTri_two_eq (p : StrictLowerTri 2) : p = strictLowerTriTwo := by
  rcases p with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hlt⟩
  have hlt' : j < i := hlt
  have hi1 : i = 1 := by omega
  have hj0 : j = 0 := by omega
  subst hi1 hj0
  rfl

/-- Scoped `Unique` instance for `StrictLowerTri 2`, identifying it with `(1, 0)`. -/
scoped instance instUniqueStrictLowerTriTwo : Unique (StrictLowerTri 2) where
  default := strictLowerTriTwo
  uniq := strictLowerTri_two_eq

/-! ### 2. Half-vectorization `vecl`, elimination $E_l$, commutation $K_n$, symmetrizer $N_n$,
diagonal selection $M_d$, and Lemma A.1 (`lem:dedup`) -/

/-- Strictly lower-triangular half-vectorization $\mathrm{vecl}(M) \in \mathbb{R}^d$, extracting
the below-diagonal entries $M_{ij}$ ($i > j$) of an $n \times n$ matrix $M$. -/
@[expose]
def vecl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : StrictLowerTri n → ℝ :=
  fun p ↦ M p.1.1 p.1.2

theorem vecl_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    vecl M = fun p ↦ M p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem vecl_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : StrictLowerTri n) :
    vecl M p = M p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem vecl_zero {n : ℕ} : vecl (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  rfl

@[simp, grind =]
theorem vecl_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    vecl (A + B) = vecl A + vecl B :=
  rfl

@[simp, grind =]
theorem vecl_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    vecl (A - B) = vecl A - vecl B :=
  rfl

@[simp, grind =]
theorem vecl_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    vecl (c • A) = c • vecl A :=
  rfl

@[simp, grind =]
theorem vecl_diagonal {n : ℕ} (d : Fin n → ℝ) :
    vecl (Matrix.diagonal d) = 0 := by
  ext p
  exact Matrix.diagonal_apply_ne d p.row_ne_col

@[simp, grind =]
theorem vecl_one {n : ℕ} :
    vecl (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [← Matrix.diagonal_one, vecl_diagonal]

/-- The $d \times n^2$ elimination matrix $E_l$ satisfying $E_l\,\mathrm{vec}(M) = \mathrm{vecl}(M)$
for every $n \times n$ matrix $M$. In Mathlib's column-major `Matrix.vec` indexing where
`M.vec (j, i) = M i j`, row $p = (i, j)$ ($j < i$) selects column `(j, i)`. -/
@[expose]
def elimMatrix (n : ℕ) : Matrix (StrictLowerTri n) (Fin n × Fin n) ℝ :=
  Matrix.of fun p q ↦ if (p.1.2, p.1.1) = q then 1 else 0

theorem elimMatrix_def (n : ℕ) :
    elimMatrix n = Matrix.of fun p q ↦ if (p.1.2, p.1.1) = q then 1 else 0 :=
  rfl

@[simp, grind =]
theorem elimMatrix_apply {n : ℕ} (p : StrictLowerTri n) (q : Fin n × Fin n) :
    elimMatrix n p q = if (p.1.2, p.1.1) = q then 1 else 0 :=
  rfl

/-- Defining property $E_l\,\mathrm{vec}(M) = \mathrm{vecl}(M)$ of the elimination matrix $E_l$. -/
@[simp, grind =]
theorem elimMatrix_mulVec_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    elimMatrix n *ᵥ M.vec = vecl M := by
  ext p
  simp [elimMatrix, Matrix.mulVec, dotProduct, Matrix.vec, vecl]

/-- The rows of the elimination matrix $E_l$ are orthonormal: $E_l E_l' = I_d$. -/
@[simp, grind =]
theorem elimMatrix_mul_transpose (n : ℕ) :
    elimMatrix n * (elimMatrix n)ᵀ = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (p₁.1.2, p₁.1.1)]
  · simp only [elimMatrix_apply, ↓reduceIte, transpose_apply, one_mul, Matrix.one_apply]
    by_cases h : p₁ = p₂
    · subst h; simp
    · have hne : (p₂.1.2, p₂.1.1) ≠ (p₁.1.2, p₁.1.1) := by
        intro heq
        apply h
        exact Subtype.ext (Prod.ext (Prod.mk.inj heq).2.symm (Prod.mk.inj heq).1.symm)
      simp [h, hne]
  · intro q _ hq
    simp [elimMatrix_apply, Ne.symm hq]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- The $n^2 \times n^2$ commutation matrix $K_n$ satisfying
$K_n\,\mathrm{vec}(M) = \mathrm{vec}(M')$ for every $n \times n$ matrix $M$. -/
@[expose]
def commMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.kroneckerComm ℝ (Fin n) (Fin n)

theorem commMatrix_def (n : ℕ) :
    commMatrix n = Matrix.kroneckerComm ℝ (Fin n) (Fin n) :=
  rfl

@[simp, grind =]
theorem commMatrix_apply {n : ℕ} (p q : Fin n × Fin n) :
    commMatrix n p q = if p.swap = q then 1 else 0 := by
  simp [commMatrix]

/-- $K_n\,\mathrm{vec}(M) = \mathrm{vec}(M')$ for every $n \times n$ matrix $M$. -/
@[simp, grind =]
theorem commMatrix_mulVec_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n *ᵥ M.vec = Mᵀ.vec :=
  Matrix.kroneckerComm_mulVec_vec M

/-- The commutation matrix $K_n$ is symmetric: $K_n' = K_n$. -/
@[simp, grind =]
theorem commMatrix_transpose (n : ℕ) :
    (commMatrix n)ᵀ = commMatrix n := by
  simp [commMatrix]

/-- The commutation matrix $K_n$ is an involution: $K_n^2 = I_{n^2}$. -/
@[simp, grind =]
theorem commMatrix_mul_self (n : ℕ) :
    commMatrix n * commMatrix n = 1 := by
  simp [commMatrix]

/-- For any matrices $A, B \in \mathbb{R}^{n \times n}$,
$K_n (A \otimes B) = (B \otimes A) K_n$. -/
theorem commMatrix_mul_kronecker {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n * (A ⊗ₖ B) = (B ⊗ₖ A) * commMatrix n := by
  have h := Matrix.kroneckerComm_mul_kronecker_mul (R := ℝ) A B
  have hmul := congrArg (· * commMatrix n) h
  simpa [commMatrix, Matrix.mul_assoc] using hmul

/-- For any matrix $B \in \mathbb{R}^{n \times n}$, $K_n$ commutes with $B \otimes B$:
$K_n (B \otimes B) = (B \otimes B) K_n$. -/
theorem commMatrix_mul_kronecker_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    commMatrix n * (B ⊗ₖ B) = (B ⊗ₖ B) * commMatrix n :=
  commMatrix_mul_kronecker B B

/-- The $n^2 \times n^2$ symmetrizer matrix $N_n = \tfrac{1}{2}(I_{n^2} + K_n)$
(Appendix A, line 779). -/
@[expose]
def symmMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 / 2 : ℝ) • (1 + commMatrix n)

theorem symmMatrix_def (n : ℕ) :
    symmMatrix n = (1 / 2 : ℝ) • (1 + commMatrix n) :=
  rfl

/-- $2 N_n = I_{n^2} + K_n$. -/
theorem two_smul_symmMatrix (n : ℕ) :
    (2 : ℝ) • symmMatrix n = 1 + commMatrix n := by
  rw [symmMatrix, smul_smul]
  norm_num

/-- Action of the symmetrizer $N_n$ on $\mathrm{vec}(M)$:
$N_n\,\mathrm{vec}(M) = \mathrm{vec}(\tfrac{1}{2}(M + M'))$. -/
@[simp, grind =]
theorem symmMatrix_mulVec_vec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n *ᵥ M.vec = ((1 / 2 : ℝ) • (M + Mᵀ)).vec := by
  simp [symmMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- For a symmetric matrix $M$, $N_n\,\mathrm{vec}(M) = \mathrm{vec}(M)$. -/
theorem symmMatrix_mulVec_vec_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    symmMatrix n *ᵥ M.vec = M.vec := by
  rw [symmMatrix_mulVec_vec, hM.eq, ← two_smul ℝ M, smul_smul]
  norm_num

/-- The symmetrizer $N_n$ is symmetric: $N_n' = N_n$. -/
@[simp, grind =]
theorem symmMatrix_transpose (n : ℕ) :
    (symmMatrix n)ᵀ = symmMatrix n := by
  simp [symmMatrix, Matrix.transpose_add]

/-- The symmetrizer $N_n$ is Hermitian. -/
theorem isHermitian_symmMatrix (n : ℕ) :
    (symmMatrix n).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]

/-- The symmetrizer $N_n$ is idempotent: $N_n^2 = N_n$. -/
@[simp, grind =]
theorem symmMatrix_mul_self (n : ℕ) :
    symmMatrix n * symmMatrix n = symmMatrix n := by
  simp only [symmMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, commMatrix_mul_self]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  linarith

/-- The symmetrizer $N_n$ is positive semidefinite. -/
theorem posSemidef_symmMatrix (n : ℕ) :
    (symmMatrix n).PosSemidef := by
  rw [← symmMatrix_mul_self n]
  nth_rw 1 [← symmMatrix_transpose n]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (symmMatrix n)

/-- $N_n K_n = N_n$. -/
@[simp, grind =]
theorem symmMatrix_mul_commMatrix (n : ℕ) :
    symmMatrix n * commMatrix n = symmMatrix n := by
  rw [symmMatrix, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, commMatrix_mul_self,
    add_comm]

/-- $K_n N_n = N_n$. -/
@[simp, grind =]
theorem commMatrix_mul_symmMatrix (n : ℕ) :
    commMatrix n * symmMatrix n = symmMatrix n := by
  rw [symmMatrix, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, commMatrix_mul_self,
    add_comm]

/-- For any matrix $B \in \mathbb{R}^{n \times n}$, $N_n (B \otimes B) = (B \otimes B) N_n$
(Appendix A, line 779). -/
theorem symmMatrix_mul_kronecker_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    symmMatrix n * (B ⊗ₖ B) = (B ⊗ₖ B) * symmMatrix n := by
  rw [symmMatrix, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, commMatrix_mul_kronecker_self]

/-- **Lemma A.1 (`lem:dedup`, helper)**: $E_l K_n E_l' = 0$, because $K_n$ maps strictly
lower-triangular positions to strictly upper-triangular positions while $E_l$ selects only strictly
lower-triangular positions. -/
@[simp, grind =]
theorem elimMatrix_mul_commMatrix_mul_transpose (n : ℕ) :
    elimMatrix n * commMatrix n * (elimMatrix n)ᵀ = 0 := by
  ext p₁ p₂
  simp only [Matrix.mul_apply, elimMatrix_apply, commMatrix_apply, transpose_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [Finset.sum_eq_single (p₁.1.2, p₁.1.1)]
  · simp only [↓reduceIte, one_mul, Prod.swap_prod_mk]
    split_ifs with h1 h2
    · subst h1
      have hlt1 := p₁.2
      have hlt2 := p₂.2
      have he1 : p₂.1.2 = p₁.1.1 := (Prod.mk.inj h2).1
      have he2 : p₂.1.1 = p₁.1.2 := (Prod.mk.inj h2).2
      omega
    · ring
    · ring
    · ring
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- **Lemma A.1 (`lem:dedup`, De-duplication identity)**:
$E_l N_n E_l' = \tfrac{1}{2} I_d$. -/
@[simp, grind =]
theorem elimMatrix_mul_symmMatrix_mul_transpose (n : ℕ) :
    elimMatrix n * symmMatrix n * (elimMatrix n)ᵀ = (1 / 2 : ℝ) • 1 := by
  rw [symmMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, elimMatrix_mul_transpose, elimMatrix_mul_commMatrix_mul_transpose, add_zero]

/-- The $n^2 \times d$ de-duplication isometry matrix $J = \sqrt{2}\,N_n E_l'$ from Lemma A.1
(`lem:dedup`, line 782). -/
@[expose]
def dedupIsometry (n : ℕ) : Matrix (Fin n × Fin n) (StrictLowerTri n) ℝ :=
  Real.sqrt 2 • (symmMatrix n * (elimMatrix n)ᵀ)

theorem dedupIsometry_def (n : ℕ) :
    dedupIsometry n = Real.sqrt 2 • (symmMatrix n * (elimMatrix n)ᵀ) :=
  rfl

/-- Transpose of the de-duplication isometry: $J' = \sqrt{2}\,E_l N_n$. -/
theorem dedupIsometry_transpose (n : ℕ) :
    (dedupIsometry n)ᵀ = Real.sqrt 2 • (elimMatrix n * symmMatrix n) := by
  rw [dedupIsometry, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    symmMatrix_transpose]

/-- Identity $E_l N_n = \tfrac{1}{\sqrt{2}} J'$ used in the proof of Theorem 1 (line 848). -/
theorem elimMatrix_mul_symmMatrix_eq (n : ℕ) :
    elimMatrix n * symmMatrix n = (Real.sqrt 2)⁻¹ • (dedupIsometry n)ᵀ := by
  rw [dedupIsometry_transpose, smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos),
    one_smul]

/-- **Lemma A.1 (`lem:dedup`, Isometry identity)**: $J' J = I_d$. -/
@[simp, grind =]
theorem dedupIsometry_transpose_mul_self (n : ℕ) :
    (dedupIsometry n)ᵀ * dedupIsometry n = 1 := by
  rw [dedupIsometry_transpose, dedupIsometry, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt zero_le_two]
  have hmul :
      elimMatrix n * symmMatrix n * (symmMatrix n * (elimMatrix n)ᵀ) =
        elimMatrix n * symmMatrix n * (elimMatrix n)ᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (elimMatrix n), symmMatrix_mul_self]
  rw [hmul, elimMatrix_mul_symmMatrix_mul_transpose, smul_smul]
  norm_num

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- The Euclidean spectral norm of $N_n$ is at most $1$: $\|N_n\|_2 \le 1$. -/
theorem l2_opNorm_symmMatrix_le_one (n : ℕ) :
    ‖symmMatrix n‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin n × Fin n) with hE | hNE
  · have h0 : symmMatrix n = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact zero_le_one
  · have hsq : ‖symmMatrix n‖ ^ 2 = ‖symmMatrix n‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        conjTranspose_eq_transpose_of_trivial, symmMatrix_transpose, symmMatrix_mul_self]
    nlinarith [norm_nonneg (symmMatrix n)]

/-- For $n \ge 1$, the Euclidean spectral norm of $N_n$ equals $1$: $\|N_n\|_2 = 1$. -/
theorem l2_opNorm_symmMatrix {n : ℕ} (hn : 1 ≤ n) :
    ‖symmMatrix n‖ = 1 := by
  refine le_antisymm (l2_opNorm_symmMatrix_le_one n) ?_
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 : (symmMatrix n (i₀, i₀) (i₀, i₀) : ℝ) = 1 := by
    simp [symmMatrix, commMatrix]
    norm_num
  have hle := Matrix.norm_apply_le_l2_opNorm (symmMatrix n) (i₀, i₀) (i₀, i₀)
  simpa [h1] using hle

/-- The Euclidean spectral norm of $J$ is at most $1$: $\|J\|_2 \le 1$. -/
theorem l2_opNorm_dedupIsometry_le_one (n : ℕ) :
    ‖dedupIsometry n‖ ≤ 1 := by
  have hsq : ‖dedupIsometry n‖ ^ 2 ≤ 1 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      conjTranspose_eq_transpose_of_trivial, dedupIsometry_transpose_mul_self]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (dedupIsometry n)]

/-- The Euclidean spectral norm of $J'$ is at most $1$: $\|J'\|_2 \le 1$. -/
theorem l2_opNorm_dedupIsometry_transpose_le_one (n : ℕ) :
    ‖(dedupIsometry n)ᵀ‖ ≤ 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_dedupIsometry_le_one n

/-- **Lemma A.1 (`lem:dedup`, Spectral norm of $J$)**: for $n \ge 2$, $\|J\|_2 = 1$. -/
theorem l2_opNorm_dedupIsometry {n : ℕ} (hn : 2 ≤ n) :
    ‖dedupIsometry n‖ = 1 := by
  have hne : Nonempty (StrictLowerTri n) := nonempty_strictLowerTri_iff.mpr hn
  obtain ⟨p₀⟩ := hne
  have hsq : ‖dedupIsometry n‖ ^ 2 = 1 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      conjTranspose_eq_transpose_of_trivial, dedupIsometry_transpose_mul_self]
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    simpa using Matrix.norm_apply_le_l2_opNorm (1 : Matrix (StrictLowerTri n) (StrictLowerTri n) ℝ)
      p₀ p₀
  nlinarith [norm_nonneg (dedupIsometry n)]

/-- **Lemma A.1 (`lem:dedup`, Spectral norm of $J'$)**: for $n \ge 2$, $\|J'\|_2 = 1$. -/
theorem l2_opNorm_dedupIsometry_transpose {n : ℕ} (hn : 2 ≤ n) :
    ‖(dedupIsometry n)ᵀ‖ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_dedupIsometry hn

/-- For $n < 2$, `StrictLowerTri n` is empty ($d = 0$), so $\|J\|_2 = 0 \ne 1$. -/
theorem l2_opNorm_dedupIsometry_of_lt_two {n : ℕ} (hn : n < 2) :
    ‖dedupIsometry n‖ = 0 := by
  have hempty : IsEmpty (StrictLowerTri n) := by
    rw [← not_nonempty_iff, nonempty_strictLowerTri_iff]
    omega
  have hzero : dedupIsometry n = 0 := Subsingleton.elim _ _
  rw [hzero, norm_zero]

end L2OpNorm

/-- The $n^2 \times n^2$ diagonal-selection matrix $M_d$ satisfying
$M_d\,\mathrm{vec}(X) = \mathrm{vec}(\mathrm{diag}(X))$ for every $n \times n$ matrix $X$
(Theorem 1, lines 626–627). -/
@[expose]
def diagSelectMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.diagonal fun pq ↦ if pq.1 = pq.2 then 1 else 0

theorem diagSelectMatrix_def (n : ℕ) :
    diagSelectMatrix n = Matrix.diagonal fun pq ↦ if pq.1 = pq.2 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem diagSelectMatrix_apply {n : ℕ} (p q : Fin n × Fin n) :
    diagSelectMatrix n p q = if p = q ∧ p.1 = p.2 then 1 else 0 := by
  rw [diagSelectMatrix_def, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

/-- Defining property $M_d\,\mathrm{vec}(X) = \mathrm{vec}(\mathrm{diag}(X))$ of $M_d$. -/
@[simp, grind =]
theorem diagSelectMatrix_mulVec_vec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    diagSelectMatrix n *ᵥ X.vec = (Matrix.diagonal X.diag).vec := by
  ext ⟨j, i⟩
  simp only [diagSelectMatrix, Matrix.mulVec_diagonal, Matrix.vec, Matrix.diag_apply,
    Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

/-- For any standardized matrix $C$ ($C_{ii} = 1$), $M_d\,\mathrm{vec}(C) = \mathrm{vec}(I_n)$
(Proof of Theorem 1, line 830). -/
theorem diagSelectMatrix_mulVec_vec_of_isStandardized {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsStandardized) :
    diagSelectMatrix n *ᵥ C.vec = (1 : Matrix (Fin n) (Fin n) ℝ).vec := by
  rw [diagSelectMatrix_mulVec_vec]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hC i]
  · simp [hij]

/-- $M_d$ is symmetric: $M_d' = M_d$. -/
@[simp, grind =]
theorem diagSelectMatrix_transpose (n : ℕ) :
    (diagSelectMatrix n)ᵀ = diagSelectMatrix n :=
  Matrix.diagonal_transpose _

/-- $M_d$ is idempotent: $M_d^2 = M_d$. -/
@[simp, grind =]
theorem diagSelectMatrix_mul_self (n : ℕ) :
    diagSelectMatrix n * diagSelectMatrix n = diagSelectMatrix n := by
  rw [diagSelectMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext pq
  split_ifs <;> ring

/-- $K_n M_d = M_d$. -/
@[simp, grind =]
theorem commMatrix_mul_diagSelectMatrix (n : ℕ) :
    commMatrix n * diagSelectMatrix n = diagSelectMatrix n := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [commMatrix, Matrix.kroneckerComm_mul, submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id_eq, diagSelectMatrix, Matrix.diagonal_apply]
  by_cases h1 : (j, i) = (k, l)
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    by_cases h2 : j = i
    · subst h2; simp
    · have h2' : i ≠ j := Ne.symm h2
      simp [h2, h2']
  · simp only [h1, ↓reduceIte]
    by_cases h3 : (i, j) = (k, l)
    · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun h ↦ h1 (by subst h; rfl)
      simp [hij]
    · simp [h3]

/-- $M_d K_n = M_d$. -/
@[simp, grind =]
theorem diagSelectMatrix_mul_commMatrix (n : ℕ) :
    diagSelectMatrix n * commMatrix n = diagSelectMatrix n := by
  rw [← diagSelectMatrix_transpose, ← commMatrix_transpose, ← Matrix.transpose_mul,
    commMatrix_mul_diagSelectMatrix, diagSelectMatrix_transpose]

/-- $N_n M_d = M_d$. -/
@[simp, grind =]
theorem symmMatrix_mul_diagSelectMatrix (n : ℕ) :
    symmMatrix n * diagSelectMatrix n = diagSelectMatrix n := by
  rw [symmMatrix, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    commMatrix_mul_diagSelectMatrix, ← two_smul ℝ (diagSelectMatrix n), smul_smul]
  norm_num

/-- $M_d N_n = M_d$. -/
@[simp, grind =]
theorem diagSelectMatrix_mul_symmMatrix (n : ℕ) :
    diagSelectMatrix n * symmMatrix n = diagSelectMatrix n := by
  rw [← diagSelectMatrix_transpose, ← symmMatrix_transpose, ← Matrix.transpose_mul,
    symmMatrix_mul_diagSelectMatrix, diagSelectMatrix_transpose]

/-- $E_l M_d = 0$, since $E_l$ selects strictly off-diagonal entries and $M_d$ selects diagonal
entries. -/
@[simp, grind =]
theorem elimMatrix_mul_diagSelectMatrix (n : ℕ) :
    elimMatrix n * diagSelectMatrix n = 0 := by
  ext p q
  rw [diagSelectMatrix, Matrix.mul_diagonal]
  simp only [elimMatrix_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · subst h1
    exact False.elim (p.col_ne_row h2)
  · ring
  · ring
  · ring

/-- $M_d E_l' = 0$. -/
@[simp, grind =]
theorem diagSelectMatrix_mul_elimMatrix_transpose (n : ℕ) :
    diagSelectMatrix n * (elimMatrix n)ᵀ = 0 := by
  rw [← diagSelectMatrix_transpose, ← Matrix.transpose_mul, elimMatrix_mul_diagSelectMatrix,
    Matrix.transpose_zero]

/-! ### 3. Correlation matrices and coordinate transformations ($\varrho$, $\phi$, $\gamma$) -/

/-- A square real matrix $C$ is a non-singular (positive-definite) correlation matrix
($C \in \mathcal{C}_n$) if it is symmetric positive definite and has unit diagonal
(`C.PosDef ∧ C.IsStandardized`). -/
@[expose]
def IsCorrelationMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.PosDef ∧ C.IsStandardized

theorem isCorrelationMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsCorrelationMatrix C ↔ C.PosDef ∧ C.IsStandardized :=
  Iff.rfl

@[simp, grind =]
theorem isCorrelationMatrix_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsCorrelationMatrix C ↔ C.PosDef ∧ C.IsStandardized :=
  Iff.rfl

theorem IsCorrelationMatrix.posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) : C.PosDef :=
  hC.1

theorem IsCorrelationMatrix.posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) : C.PosSemidef :=
  hC.1.posSemidef

theorem IsCorrelationMatrix.isHermitian {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) : C.IsHermitian :=
  hC.1.isHermitian

theorem IsCorrelationMatrix.isSymm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) : C.IsSymm :=
  hC.1.isHermitian

theorem IsCorrelationMatrix.isStandardized {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) : C.IsStandardized :=
  hC.2

theorem IsCorrelationMatrix.mem_elliptope {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) : C ∈ Matrix.elliptope n :=
  ⟨hC.posSemidef, hC.isStandardized⟩

/-- The identity matrix $I_n$ is a positive-definite correlation matrix. -/
theorem isCorrelationMatrix_one (n : ℕ) :
    IsCorrelationMatrix (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.PosDef.one, Matrix.isStandardized_one⟩

/-- For any positive-definite correlation matrix $C$, every off-diagonal entry $C_{ij}$ ($i \ne j$)
satisfies $|C_{ij}| < 1$. -/
theorem IsCorrelationMatrix.abs_apply_lt_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) {i j : Fin n} (hij : i ≠ j) :
    |C i j| < 1 := by
  have h1 : 0 < (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
      (C *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) := by
    refine hC.posDef.dotProduct_mulVec_pos ?_
    intro h0
    have hi := congrFun h0 i
    simp [hij] at hi
  have h2 : 0 < (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
      (C *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) := by
    refine hC.posDef.dotProduct_mulVec_pos ?_
    intro h0
    have hi := congrFun h0 i
    simp [hij] at hi
  have hsym : C j i = C i j := by simpa using congrFun (congrFun hC.isSymm i) j
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_single_one, sub_dotProduct,
    add_dotProduct, dotProduct_sub, dotProduct_add, single_dotProduct, one_mul,
    Matrix.col_apply, hC.isStandardized i, hC.isStandardized j, hsym] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

/-- For any positive-definite correlation matrix $C$ and $p \in \mathrm{StrictLowerTri}(n)$,
$1 - (\mathrm{vecl}(C)_p)^2 > 0$. -/
theorem IsCorrelationMatrix.one_sub_sq_vecl_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCorrelationMatrix C) (p : StrictLowerTri n) :
    0 < 1 - (vecl C p) ^ 2 := by
  have hlt : |vecl C p| < 1 := hC.abs_apply_lt_one p.row_ne_col
  have hsq : (vecl C p) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (vecl C p)]
  linarith

/-- The matrix logarithm $\log C = Q(\log \Lambda_C)Q'$ of a symmetric matrix $C$, defined via the
Hermitian continuous functional calculus `cfc Real.log C`. -/
@[expose]
def matrixLog {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cfc Real.log C

theorem matrixLog_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    matrixLog C = cfc Real.log C :=
  rfl

/-- The matrix exponential $\exp L = Q(\exp \Lambda_L)Q'$ of a symmetric matrix $L$, defined via
the Hermitian continuous functional calculus `cfc Real.exp L`. -/
@[expose]
def matrixExp {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cfc Real.exp L

theorem matrixExp_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    matrixExp L = cfc Real.exp L :=
  rfl

/-- The matrix logarithm of a symmetric matrix is symmetric. -/
theorem isHermitian_matrixLog {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (matrixLog C).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log C)

/-- For a positive-definite symmetric matrix $C$, $\exp(\log C) = C$. -/
@[simp, grind =]
theorem matrixExp_matrixLog {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    matrixExp (matrixLog C) = C := by
  have hcont_exp : ContinuousOn Real.exp (Real.log '' spectrum ℝ C) :=
    Real.continuous_exp.continuousOn
  have hcont_log : ContinuousOn Real.log (spectrum ℝ C) :=
    C.finite_real_spectrum.continuousOn _
  have hcomp_eq :
      cfc Real.exp (cfc Real.log C) = cfc (Real.exp ∘ Real.log) C :=
    (cfc_comp Real.exp Real.log C hC.isHermitian.isSelfAdjoint hcont_exp hcont_log).symm
  rw [matrixExp, matrixLog, hcomp_eq]
  have hcomp : ∀ x ∈ spectrum ℝ C, (Real.exp ∘ Real.log) x = id x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hC.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    exact Real.exp_log (hC.eigenvalues_pos i)
  rw [cfc_congr hcomp, cfc_id ℝ C hC.isHermitian.isSelfAdjoint]

/-- For a symmetric matrix $L$, $\log(\exp L) = L$. -/
@[simp, grind =]
theorem matrixLog_matrixExp {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsSymm) :
    matrixLog (matrixExp L) = L := by
  have hLh : L.IsHermitian := hL
  have hcont_log : ContinuousOn Real.log (Real.exp '' spectrum ℝ L) :=
    (L.finite_real_spectrum.image Real.exp).continuousOn _
  have hcont_exp : ContinuousOn Real.exp (spectrum ℝ L) :=
    L.finite_real_spectrum.continuousOn _
  have hcomp_eq :
      cfc Real.log (cfc Real.exp L) = cfc (Real.log ∘ Real.exp) L :=
    (cfc_comp Real.log Real.exp L hLh.isSelfAdjoint hcont_log hcont_exp).symm
  rw [matrixLog, matrixExp, hcomp_eq]
  have hcomp : ∀ x ∈ spectrum ℝ L, (Real.log ∘ Real.exp) x = id x := fun x _ ↦ Real.log_exp x
  rw [cfc_congr hcomp, cfc_id ℝ L hLh.isSelfAdjoint]

/-! ### 4. Projector functional calculus, $n \times n$ equicorrelation GFT formula (Footnote 2),
and $2 \times 2$ exact Fisher specialization (Section 1, lines 83–95) -/

/-- For any symmetric orthogonal projection matrix $P$ ($P' = P$, $P^2 = P$), any scalars
$\lambda_1, \lambda_2 \in \mathbb{R}$, and any function $f : \mathbb{R} \to \mathbb{R}$,
$\mathrm{cfc}\,f\,(\lambda_1 P + \lambda_2 (I_n - P)) = f(\lambda_1) P + f(\lambda_2)(I_n - P)$. -/
theorem cfc_proj_linear_comb {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsym : P.IsHermitian) (hPidem : P * P = P) (a b : ℝ) (f : ℝ → ℝ) :
    cfc f (a • P + b • (1 - P)) = f a • P + f b • (1 - P) := by
  set A : Matrix (Fin n) (Fin n) ℝ := a • P + b • (1 - P)
  have hA : A.IsHermitian := by
    dsimp [A]
    exact (hPsym.smul (IsSelfAdjoint.all a)).add
      ((Matrix.isHermitian_one.sub hPsym).smul (IsSelfAdjoint.all b))
  have hAP : A * P = a • P := by
    dsimp [A]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      hPidem, sub_self, smul_zero, add_zero]
  have hA1P : A * (1 - P) = b • (1 - P) := by
    dsimp [A]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPidem, sub_self, smul_zero, zero_add, sub_zero]
  apply Matrix.toEuclideanLin.injective
  ext x
  have hx1 : A.toEuclideanLin (P.toEuclideanLin x) = a • P.toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ (P *ᵥ x.ofLp) = a • (P *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, hAP, Matrix.smul_mulVec]
  have hx2 : A.toEuclideanLin ((1 - P).toEuclideanLin x) = b • (1 - P).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ ((1 - P) *ᵥ x.ofLp) = b • ((1 - P) *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec, hA1P, Matrix.smul_mulVec]
  have hcfc1 := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f hx1
  have hcfc2 := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f hx2
  have hsplit : P.toEuclideanLin x + (1 - P).toEuclideanLin x = x := by
    apply WithLp.ofLp_injective 2
    change P *ᵥ x.ofLp + (1 - P) *ᵥ x.ofLp = x.ofLp
    rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  have hsum := congrArg (cfc f A).toEuclideanLin hsplit.symm
  rw [map_add, hcfc1, hcfc2] at hsum
  have hrhs :
      (f a • P + f b • (1 - P)).toEuclideanLin x =
        f a • P.toEuclideanLin x + f b • (1 - P).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change (f a • P + f b • (1 - P)) *ᵥ x.ofLp = f a • (P *ᵥ x.ofLp) + f b • ((1 - P) *ᵥ x.ofLp)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp _) (hsum.trans hrhs.symm)

/-- The matrix logarithm of the identity matrix is $0$: $\log I_n = 0$. -/
@[simp, grind =]
theorem matrixLog_one (n : ℕ) :
    matrixLog (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 : ℝ) • (0 : Matrix (Fin n) (Fin n) ℝ) +
        (1 : ℝ) • (1 - (0 : Matrix (Fin n) (Fin n) ℝ)) := by
    simp
  rw [matrixLog, h1, cfc_proj_linear_comb Matrix.isHermitian_zero (mul_zero 0) 1 1 Real.log,
    Real.log_one]
  simp

/-- The raw correlation coordinate vector $\varrho(C) = \mathrm{vecl}(C)$ (Section 2, line 141). -/
@[expose]
def rhoVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : StrictLowerTri n → ℝ :=
  vecl C

theorem rhoVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    rhoVec C = vecl C :=
  rfl

@[simp, grind =]
theorem rhoVec_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : StrictLowerTri n) :
    rhoVec C p = C p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem rhoVec_one (n : ℕ) :
    rhoVec (1 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  vecl_one

/-- Fisher's scalar $z$-transformation $\phi(\rho) = \tfrac{1}{2}\log\tfrac{1 + \rho}{1 - \rho}$
(Section 1, line 84), reusing canonical `Real.fisherZ`. -/
abbrev fisherScalar : ℝ → ℝ :=
  Real.fisherZ

theorem fisherScalar_def (r : ℝ) :
    fisherScalar r = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) :=
  Real.fisherZ_def r

@[grind =]
theorem fisherScalar_zero : fisherScalar 0 = 0 :=
  Real.fisherZ_zero

@[simp, grind =]
theorem fisherScalar_neg (r : ℝ) : fisherScalar (-r) = -fisherScalar r :=
  Real.fisherZ_neg r

/-- The element-wise Fisher transformed correlation coordinate vector $\phi(C)$
(Section 1, line 117 and Section 2, line 141). -/
@[expose]
def phiVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : StrictLowerTri n → ℝ :=
  fun p ↦ fisherScalar (rhoVec C p)

theorem phiVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    phiVec C = fun p ↦ fisherScalar (rhoVec C p) :=
  rfl

@[simp, grind =]
theorem phiVec_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : StrictLowerTri n) :
    phiVec C p = fisherScalar (C p.1.1 p.1.2) :=
  rfl

@[simp, grind =]
theorem phiVec_one (n : ℕ) :
    phiVec (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext p
  have hp : p.1.1 ≠ p.1.2 := p.row_ne_col
  simp [phiVec, hp]

/-- **The Generalized Fisher Transformation (GFT)** $\gamma(C) = \mathrm{vecl}(\log C)$
(Abstract, line 64 and Section 1, line 78). -/
@[expose]
def gftVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : StrictLowerTri n → ℝ :=
  vecl (matrixLog C)

theorem gftVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    gftVec C = vecl (matrixLog C) :=
  rfl

@[simp, grind =]
theorem gftVec_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (p : StrictLowerTri n) :
    gftVec C p = matrixLog C p.1.1 p.1.2 :=
  rfl

theorem gftVec_eq_elimMatrix_mulVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    elimMatrix n *ᵥ (matrixLog C).vec = gftVec C :=
  elimMatrix_mulVec_vec (matrixLog C)

@[simp, grind =]
theorem gftVec_one (n : ℕ) :
    gftVec (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [gftVec]

/-- The $n \times n$ all-ones projection matrix $P_n = \tfrac{1}{n}\iota\iota'$. -/
@[expose]
def allOnesProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ (n : ℝ)⁻¹

theorem isHermitian_allOnesProj (n : ℕ) :
    (allOnesProj n).IsHermitian := by
  ext i j
  simp [allOnesProj]

theorem allOnesProj_mul_self {n : ℕ} (hn : 1 ≤ n) :
    allOnesProj n * allOnesProj n = allOnesProj n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  simp only [allOnesProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- The $n \times n$ equicorrelation matrix $C_{\mathrm{eq}}(\rho)$ with unit diagonal and
off-diagonal entries equal to $\rho$ (Section 1, line 106; Section 3.2 Footnote 2, line 269;
Section 5.4, line 711), reusing canonical `Matrix.equicorr`. -/
abbrev equicorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.equicorr (Fin n) ρ

theorem equicorrMatrix_def (n : ℕ) (ρ : ℝ) :
    equicorrMatrix n ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by
  ext i j
  exact Matrix.equicorr_apply ρ i j

@[grind =]
theorem equicorrMatrix_apply_same {n : ℕ} (ρ : ℝ) (i : Fin n) :
    equicorrMatrix n ρ i i = 1 :=
  (Matrix.equicorr_apply ρ i i).trans (ite_eq_left rfl)

@[grind =]
theorem equicorrMatrix_apply_of_ne {n : ℕ} (ρ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    equicorrMatrix n ρ i j = ρ :=
  (Matrix.equicorr_apply ρ i j).trans (ite_eq_right hij)

/-- Decomposition of the equicorrelation matrix into the orthogonal projections $P_n$ and
$I_n - P_n$:
$C_{\mathrm{eq}}(\rho) = (1 + (n - 1)\rho) P_n + (1 - \rho)(I_n - P_n)$. -/
theorem equicorrMatrix_eq_proj_comb {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) :
    equicorrMatrix n ρ =
      (1 + ((n : ℝ) - 1) * ρ) • allOnesProj n + (1 - ρ) • (1 - allOnesProj n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [equicorrMatrix_apply_same, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, allOnesProj, of_apply, smul_eq_mul]
    field_simp [hn0]
    ring
  · simp only [equicorrMatrix_apply_of_ne ρ hij, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_ne hij, allOnesProj, of_apply, smul_eq_mul]
    field_simp [hn0]
    ring

/-- The equicorrelation matrix $C_{\mathrm{eq}}(\rho)$ is a positive-definite correlation matrix
whenever $1 - \rho > 0$ and $1 + (n - 1)\rho > 0$. -/
theorem isCorrelationMatrix_equicorrMatrix {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ1 : ρ < 1) (hρ2 : 0 < 1 + ((n : ℝ) - 1) * ρ) :
    IsCorrelationMatrix (equicorrMatrix n ρ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨(Matrix.posDef_equicorr_iff (ι := Fin n) ρ).mpr (Or.inr ⟨hρ1, ?_⟩),
    fun i ↦ equicorrMatrix_apply_same ρ i⟩
  rwa [Fintype.card_fin]

/-- Exact formula for the matrix logarithm of the $n \times n$ equicorrelation matrix:
$\log C_{\mathrm{eq}}(\rho) = \log(1 + (n - 1)\rho)\,P_n + \log(1 - \rho)\,(I_n - P_n)$. -/
theorem matrixLog_equicorrMatrix {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) :
    matrixLog (equicorrMatrix n ρ) =
      Real.log (1 + ((n : ℝ) - 1) * ρ) • allOnesProj n +
        Real.log (1 - ρ) • (1 - allOnesProj n) := by
  rw [matrixLog, equicorrMatrix_eq_proj_comb hn ρ]
  exact cfc_proj_linear_comb (isHermitian_allOnesProj n) (allOnesProj_mul_self hn)
    (1 + ((n : ℝ) - 1) * ρ) (1 - ρ) Real.log

/-- **Equicorrelation GFT coordinate formula (Section 3.2, Footnote 2, lines 269–271)**:
for an $n \times n$ equicorrelation matrix $C_{\mathrm{eq}}(\rho)$ with $1 - \rho > 0$ and
$1 + (n - 1)\rho > 0$, every GFT coordinate equals
$\tfrac{1}{n}\log\bigl(1 + n\tfrac{\rho}{1 - \rho}\bigr)$. -/
theorem gftVec_equicorrMatrix_apply {n : ℕ} {ρ : ℝ}
    (hρ1 : ρ < 1) (hρ2 : 0 < 1 + ((n : ℝ) - 1) * ρ) (p : StrictLowerTri n) :
    gftVec (equicorrMatrix n ρ) p =
      (n : ℝ)⁻¹ * Real.log (1 + (n : ℝ) * (ρ / (1 - ρ))) := by
  have hn2 : 2 ≤ n := nonempty_strictLowerTri_iff.mp ⟨p⟩
  have hn1 : 1 ≤ n := by omega
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hp : p.1.1 ≠ p.1.2 := p.row_ne_col
  rw [gftVec_apply, matrixLog_equicorrMatrix hn1 ρ]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hp,
    allOnesProj, of_apply, smul_eq_mul]
  have hquot : 1 + (n : ℝ) * (ρ / (1 - ρ)) = (1 + ((n : ℝ) - 1) * ρ) / (1 - ρ) := by
    field_simp [h1.ne']
    ring
  rw [hquot, Real.log_div hρ2.ne' h1.ne']
  ring

/-- The $2 \times 2$ correlation matrix $C(\rho)$ with unit diagonal and off-diagonal entry $\rho$
(Section 1, lines 88–90). -/
@[expose]
def bivariateCorr (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  equicorrMatrix 2 ρ

theorem bivariateCorr_def (ρ : ℝ) :
    bivariateCorr ρ = equicorrMatrix 2 ρ :=
  rfl

@[simp, grind =]
theorem bivariateCorr_apply_zero_zero (ρ : ℝ) : bivariateCorr ρ 0 0 = 1 :=
  equicorrMatrix_apply_same ρ 0

@[simp, grind =]
theorem bivariateCorr_apply_one_one (ρ : ℝ) : bivariateCorr ρ 1 1 = 1 :=
  equicorrMatrix_apply_same ρ 1

@[simp, grind =]
theorem bivariateCorr_apply_zero_one (ρ : ℝ) : bivariateCorr ρ 0 1 = ρ :=
  equicorrMatrix_apply_of_ne ρ (by decide)

@[simp, grind =]
theorem bivariateCorr_apply_one_zero (ρ : ℝ) : bivariateCorr ρ 1 0 = ρ :=
  equicorrMatrix_apply_of_ne ρ (by decide)

/-- For $|\rho| < 1$, `bivariateCorr ρ` is a positive-definite correlation matrix. -/
theorem isCorrelationMatrix_bivariateCorr {ρ : ℝ} (hρ : |ρ| < 1) :
    IsCorrelationMatrix (bivariateCorr ρ) := by
  rw [abs_lt] at hρ
  rw [bivariateCorr_def]
  refine ⟨Matrix.posDef_equicorr_of_mem_Ioo (ι := Fin 2) (by decide) ?_,
    fun i ↦ equicorrMatrix_apply_same ρ i⟩
  rw [Fintype.card_fin]
  exact ⟨by norm_num; linarith, hρ.2⟩

/-- **Exact $2 \times 2$ matrix logarithm formula (Section 1, lines 88–95)**:
for $|\rho| < 1$,
$$\log\begin{bmatrix} 1 & \rho \\ \rho & 1 \end{bmatrix} =
\begin{bmatrix} \tfrac{1}{2}\log(1 - \rho^2) & \tfrac{1}{2}\log\tfrac{1 + \rho}{1 - \rho} \\
\tfrac{1}{2}\log\tfrac{1 + \rho}{1 - \rho} & \tfrac{1}{2}\log(1 - \rho^2) \end{bmatrix}.$$ -/
theorem matrixLog_bivariateCorr {ρ : ℝ} (hρ : |ρ| < 1) :
    matrixLog (bivariateCorr ρ) =
      Matrix.of fun i j ↦
        if i = j then (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) else fisherScalar ρ := by
  rw [abs_lt] at hρ
  have h1 : 0 < 1 + ρ := by linarith
  have h2 : 0 < 1 - ρ := by linarith
  have hsum : 1 + ((2 : ℝ) - 1) * ρ = 1 + ρ := by ring
  rw [bivariateCorr, matrixLog_equicorrMatrix (by decide) ρ]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      allOnesProj, of_apply, Nat.cast_ofNat, smul_eq_mul, ↓reduceIte, hsum]
    have hprod : 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) := by ring
    rw [hprod, Real.log_mul h1.ne' h2.ne']
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
      allOnesProj, of_apply, Nat.cast_ofNat, smul_eq_mul, hij, ↓reduceIte, fisherScalar_def, hsum,
      Real.log_div h1.ne' h2.ne']
    ring

/-- **Bivariate GFT--Fisher identity (Section 1, lines 83–95)**:
for any $2 \times 2$ correlation matrix $C(\rho)$ with $|\rho| < 1$, the Generalized Fisher
Transformation $\gamma(C(\rho))$ is identical to the classical Fisher transformation
$\phi(C(\rho))$. -/
theorem gftVec_bivariateCorr_eq_phiVec {ρ : ℝ} (hρ : |ρ| < 1) :
    gftVec (bivariateCorr ρ) = phiVec (bivariateCorr ρ) := by
  ext p
  have hp : p.1.1 ≠ p.1.2 := p.row_ne_col
  rw [gftVec_apply, matrixLog_bivariateCorr hρ, of_apply, phiVec_apply,
    bivariateCorr, equicorrMatrix_apply_of_ne ρ hp]
  exact ite_eq_right hp

/-! ### 5. Toeplitz correlation matrix (`eq:CorrelationMatrixToeplitz`, lines 223–231) -/

/-- The $n \times n$ Toeplitz correlation matrix $C_{ij} = \rho^{|i - j|}$
(`eq:CorrelationMatrixToeplitz`, lines 223–231), reusing canonical `Matrix.kacMurdockSzego`. -/
abbrev toeplitzCorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.kacMurdockSzego n ρ

theorem toeplitzCorrMatrix_def (n : ℕ) (ρ : ℝ) :
    toeplitzCorrMatrix n ρ =
      Matrix.of fun (i j : Fin n) ↦ ρ ^ (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) :=
  Matrix.kacMurdockSzego_def n ρ

@[simp, grind =]
theorem toeplitzCorrMatrix_apply {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    toeplitzCorrMatrix n ρ i j = ρ ^ (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) :=
  rfl

theorem toeplitzCorrMatrix_apply_same {n : ℕ} (ρ : ℝ) (i : Fin n) :
    toeplitzCorrMatrix n ρ i i = 1 :=
  Matrix.kacMurdockSzego_diag n ρ i

/-- **Positive definiteness of the Toeplitz correlation matrix (`eq:CorrelationMatrixToeplitz`,
lines 223–231)**: for every $n \in \mathbb{N}$ and $|\rho| < 1$, the Toeplitz matrix
$C_{ij} = \rho^{|i - j|}$ is a positive-definite correlation matrix. -/
theorem isCorrelationMatrix_toeplitzCorrMatrix (n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    IsCorrelationMatrix (toeplitzCorrMatrix n ρ) :=
  ⟨Matrix.posDef_kacMurdockSzego n hρ, fun i ↦ Matrix.kacMurdockSzego_diag n ρ i⟩

/-! ### 6. Sample mean, sample covariance, sample correlation, and scale-location invariance -/

/-- Sample mean $\bar{X} = \tfrac{1}{T}\sum_{t=1}^T X_t$ of a finite sample
$X : \iota \to \mathrm{Fin}\,n \to \mathbb{R}$ (Section 2, line 130). -/
@[expose]
def sampleMean {ι : Type*} [Fintype ι] {n : ℕ} (X : ι → Fin n → ℝ) : Fin n → ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ t : ι, X t

theorem sampleMean_def {ι : Type*} [Fintype ι] {n : ℕ} (X : ι → Fin n → ℝ) :
    sampleMean X = (Fintype.card ι : ℝ)⁻¹ • ∑ t : ι, X t :=
  rfl

/-- Sample covariance matrix
$\hat{\Sigma} = \tfrac{1}{T}\sum_{t=1}^T (X_t - \bar{X})(X_t - \bar{X})'$ (Section 2, line 129). -/
@[expose]
def sampleCov {ι : Type*} [Fintype ι] {n : ℕ} (X : ι → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ t : ι, Matrix.vecMulVec (X t - sampleMean X) (X t - sampleMean X)

theorem sampleCov_def {ι : Type*} [Fintype ι] {n : ℕ} (X : ι → Fin n → ℝ) :
    sampleCov X =
      (Fintype.card ι : ℝ)⁻¹ •
        ∑ t : ι, Matrix.vecMulVec (X t - sampleMean X) (X t - sampleMean X) :=
  rfl

/-- Sample correlation matrix $\hat{C} = \mathrm{diag}(\hat{\Sigma})^{-1/2}\hat{\Sigma}\,
\mathrm{diag}(\hat{\Sigma})^{-1/2}$ associated with $\hat{\Sigma}$ (Section 2, line 127). -/
@[expose]
def sampleCorr {ι : Type*} [Fintype ι] {n : ℕ} (X : ι → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.covToCorr (sampleCov X)

theorem sampleCorr_def {ι : Type*} [Fintype ι] {n : ℕ} (X : ι → Fin n → ℝ) :
    sampleCorr X = Matrix.covToCorr (sampleCov X) :=
  rfl

/-- Under an affine transformation $Y_t = A X_t + b$, the sample mean transforms as
$\bar{Y} = A \bar{X} + b$ whenever the sample index type $\iota$ is nonempty. -/
theorem sampleMean_affine {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (X : ι → Fin n → ℝ) :
    sampleMean (fun t ↦ A *ᵥ X t + b) = A *ᵥ sampleMean X + b := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sampleMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Matrix.mulVec_smul, ← Matrix.mulVec_sum, smul_add]
  congr 1
  ext i
  simp [hT]

/-- Under an affine transformation $Y_t = A X_t + b$, the sample covariance matrix transforms by
congruence: $\hat{\Sigma}_Y = A \hat{\Sigma}_X A'$. -/
theorem sampleCov_affine {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (X : ι → Fin n → ℝ) :
    sampleCov (fun t ↦ A *ᵥ X t + b) = A * sampleCov X * Aᵀ := by
  simp only [sampleCov, sampleMean_affine, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-- Positive diagonal congruence invariance of the covariance-to-correlation transformation
$\Sigma \mapsto \mathrm{diag}(\Sigma)^{-1/2} \Sigma\,\mathrm{diag}(\Sigma)^{-1/2}$. -/
theorem covToCorr_conj_diagonal_of_pos {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.covToCorr (Matrix.diagonal d * S * Matrix.diagonal d) = Matrix.covToCorr S := by
  ext i j
  simp only [Matrix.covToCorr_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hdi : Real.sqrt (d i * S i i * d i) = d i * Real.sqrt (S i i) := by
    rw [show d i * S i i * d i = d i ^ 2 * S i i by ring,
      Real.sqrt_mul (sq_nonneg (d i)), Real.sqrt_sq (hd i).le]
  have hdj : Real.sqrt (d j * S j j * d j) = d j * Real.sqrt (S j j) := by
    rw [show d j * S j j * d j = d j ^ 2 * S j j by ring,
      Real.sqrt_mul (sq_nonneg (d j)), Real.sqrt_sq (hd j).le]
  rw [hdi, hdj]
  have hdi0 : d i ≠ 0 := (hd i).ne'
  have hdj0 : d j ≠ 0 := (hd j).ne'
  field_simp [hdi0, hdj0]

/-- **Scale-location invariance of the sample correlation matrix**:
for any positive diagonal matrix $D = \mathrm{diag}(d_1, \dots, d_n)$ ($d_i > 0$) and any
location vector $b \in \mathbb{R}^n$, the transformed sample $Y_t = D X_t + b$ has the same
sample correlation matrix as $X_t$. -/
theorem sampleCorr_affine_diag {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (b : Fin n → ℝ) (X : ι → Fin n → ℝ) :
    sampleCorr (fun t ↦ Matrix.diagonal d *ᵥ X t + b) = sampleCorr X := by
  rw [sampleCorr, sampleCov_affine, Matrix.diagonal_transpose,
    covToCorr_conj_diagonal_of_pos (sampleCov X) hd, ← sampleCorr]

/-- Same-sign diagonal congruence invariance of `Matrix.covToCorr`:
for any diagonal matrix $D = \mathrm{diag}(d_1, \dots, d_n)$ whose entries share a nonzero sign
($d_i d_j > 0$ for all $i, j$, covering both $d_i > 0$ and $d_i < 0$),
$\mathrm{covToCorr}(D S D) = \mathrm{covToCorr}(S)$. -/
theorem covToCorr_conj_diagonal_of_mul_pos {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ i j, 0 < d i * d j) :
    Matrix.covToCorr (Matrix.diagonal d * S * Matrix.diagonal d) = Matrix.covToCorr S := by
  ext i j
  simp only [Matrix.covToCorr_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hdi : Real.sqrt (d i * S i i * d i) = |d i| * Real.sqrt (S i i) := by
    rw [show d i * S i i * d i = d i ^ 2 * S i i by ring,
      Real.sqrt_mul (sq_nonneg (d i)), Real.sqrt_sq_eq_abs]
  have hdj : Real.sqrt (d j * S j j * d j) = |d j| * Real.sqrt (S j j) := by
    rw [show d j * S j j * d j = d j ^ 2 * S j j by ring,
      Real.sqrt_mul (sq_nonneg (d j)), Real.sqrt_sq_eq_abs]
  have hmul_pos : 0 < d i * d j := hd i j
  have hinv : |d i|⁻¹ * |d j|⁻¹ * (d i * d j) = 1 := by
    rw [← mul_inv, ← abs_mul, abs_of_pos hmul_pos, inv_mul_cancel₀ hmul_pos.ne']
  rw [hdi, hdj, mul_inv, mul_inv]
  calc
    (|d i|⁻¹ * (Real.sqrt (S i i))⁻¹) * (d i * S i j * d j) *
        (|d j|⁻¹ * (Real.sqrt (S j j))⁻¹) =
        (|d i|⁻¹ * |d j|⁻¹ * (d i * d j)) *
          ((Real.sqrt (S i i))⁻¹ * S i j * (Real.sqrt (S j j))⁻¹) := by ring
    _ = (Real.sqrt (S i i))⁻¹ * S i j * (Real.sqrt (S j j))⁻¹ := by rw [hinv, one_mul]

/-- Same-sign diagonal scale-location invariance of the sample correlation matrix:
when all diagonal entries share a nonzero sign ($d_i d_j > 0$ for all $i, j$, covering both
$d_i > 0$ and $d_i < 0$), $Y_t = D X_t + b$ has the same sample correlation matrix as $X_t$. -/
theorem sampleCorr_affine_diag_of_mul_pos {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {d : Fin n → ℝ} (hd : ∀ i j, 0 < d i * d j) (b : Fin n → ℝ) (X : ι → Fin n → ℝ) :
    sampleCorr (fun t ↦ Matrix.diagonal d *ᵥ X t + b) = sampleCorr X := by
  rw [sampleCorr, sampleCov_affine, Matrix.diagonal_transpose,
    covToCorr_conj_diagonal_of_mul_pos (sampleCov X) hd, ← sampleCorr]

/-- The $n^2 \times n^2$ Jacobian matrix
$P_C = I_{n^2} - \tfrac{1}{2}(I_{n^2} + K_n)(I_n \otimes C)M_d$ of the covariance-to-correlation
mapping $\Sigma \mapsto \mathrm{diag}(\Sigma)^{-1/2}\Sigma\,\mathrm{diag}(\Sigma)^{-1/2}$ evaluated
at $\Sigma = C$. -/
@[expose]
def corrJacobian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  1 - (1 / 2 : ℝ) •
    ((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n)

theorem corrJacobian_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    corrJacobian C =
      1 - (1 / 2 : ℝ) •
        ((1 + commMatrix n) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ C) * diagSelectMatrix n) :=
  rfl

/-- The $n^2 \times n^2$ asymptotic covariance matrix
$V_C = (1 + \kappa) P_C (C \otimes C)(I_{n^2} + K_n) P_C'$ of $\sqrt{T}\,\mathrm{vec}(\hat{C} - C)$
under iid elliptical sampling $E(0, \Sigma, \kappa)$. -/
@[expose]
def asymptoticCovCorr {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 + κ) • (corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ)

theorem asymptoticCovCorr_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) :
    asymptoticCovCorr C κ =
      (1 + κ) • (corrJacobian C * (C ⊗ₖ C) * (1 + commMatrix n) * (corrJacobian C)ᵀ) :=
  rfl

end Papers.arxiv_2606_13864

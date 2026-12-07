module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Chen, Paata Ivanisvili, Jose Madrid,
   Haozhu Wang, "Carbery's inequality in the Schatten--von Neumann classes", arXiv:2606.04116v1,
   https://arxiv.org/abs/2606.04116v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Carbery Almost-Orthogonality, Block Gram Operators, and the Positive Hilbert--Schmidt Case

Foundational definitions, matrix norm comparisons, finite Hilbert-sum block operator identities,
and the positive $p = 2$ estimate for Carbery's sharpened triangle inequality in the Schatten--von
Neumann classes $S_p(\mathcal{H})$ ($p \ge 2$).

## Main declarations

- **Schatten half-exponent product and Carbery almost-orthogonality**:
  `Papers.«arxiv-2606.04116».compSchattenHalf`,
  `Papers.«arxiv-2606.04116».norm_compSchattenHalf_eq_toReal_gauge`,
  `Papers.«arxiv-2606.04116».norm_compSchattenHalf_le`,
  `Papers.«arxiv-2606.04116».IsCarberyOrthogonal`,
  `Papers.«arxiv-2606.04116».IsCarberyOrthogonalOpNorm`.
- **Powered coefficient matrix, conjugate exponents, and Schur comparison chain**:
  `Papers.«arxiv-2606.04116».alphaPowMatrix`,
  `Papers.«arxiv-2606.04116».one_lt_conjExponent_of_two_le`,
  `Papers.«arxiv-2606.04116».one_le_conjExponent_of_two_le`,
  `Papers.«arxiv-2606.04116».conjExponent_le_two_of_two_le`,
  `Papers.«arxiv-2606.04116».conjExponent_two`,
  `Papers.«arxiv-2606.04116».l2_opNorm_alphaPowMatrix_le_sqrt_l1_linf`,
  `Papers.«arxiv-2606.04116».sqrt_l1_linf_alphaPowMatrix_eq_maxColL1Norm`,
  `Papers.«arxiv-2606.04116».maxColL1Norm_alphaPowMatrix_le_maxColL1Norm`,
  `Papers.«arxiv-2606.04116».l2_opNorm_alphaPowMatrix_le_maxColL1Norm`,
  `Papers.«arxiv-2606.04116».sum_mul_le_l2_opNorm_mul_sum_sq`.
- **Block Hilbert-sum operators and spectral/Hilbert--Schmidt identities**:
  `Papers.«arxiv-2606.04116».piLpSingleL`,
  `Papers.«arxiv-2606.04116».norm_piLpSingleL_le`,
  `Papers.«arxiv-2606.04116».blockLift`,
  `Papers.«arxiv-2606.04116».eq_sum_blockLift_piLpEntry`,
  `Papers.«arxiv-2606.04116».gauge_schatten_two_sq_piLp`,
  `Papers.«arxiv-2606.04116».mem_schatten_two_piLp_iff`,
  `Papers.«arxiv-2606.04116».toReal_gauge_schatten_two_sq_piLp`,
  `Papers.«arxiv-2606.04116».opNorm_piLp_le_of_piLpEntry_le`,
  `Papers.«arxiv-2606.04116».cfc_sqrt_isPositive`,
  `Papers.«arxiv-2606.04116».adjoint_cfc_sqrt`,
  `Papers.«arxiv-2606.04116».cfc_sqrt_comp_self_of_isPositive`,
  `Papers.«arxiv-2606.04116».blockRowOp`,
  `Papers.«arxiv-2606.04116».blockGramOp`,
  `Papers.«arxiv-2606.04116».piLpEntry_blockGramOp`,
  `Papers.«arxiv-2606.04116».blockRowOp_comp_adjoint`,
  `Papers.«arxiv-2606.04116».gauge_schatten_blockGramOp_eq`,
  `Papers.«arxiv-2606.04116».opNorm_blockGramOp_eq`.
- **Positive Hilbert--Schmidt case ($p = 2$)**:
  `Papers.«arxiv-2606.04116».mem_schatten_four_cfc_sqrt_of_isPositive`,
  `Papers.«arxiv-2606.04116».mem_schatten_two_cfc_sqrt_comp`,
  `Papers.«arxiv-2606.04116».hilbertSchmidt_cfc_sqrt_comp_sq_le_traceClass`,
  `Papers.«arxiv-2606.04116».carbery_schatten_two_of_isPositive`,
  `Papers.«arxiv-2606.04116».carbery_schatten_two_of_isPositive_sqrt`.

## Source correspondence

- `SchatennG.tex`, Section 1:
  almost-orthogonality condition `\eqref{carbp}` (`IsCarberyOrthogonal`), Remark 1.2 Schur norm
  comparison chain (`l2_opNorm_alphaPowMatrix_le_sqrt_l1_linf` through
  `l2_opNorm_alphaPowMatrix_le_maxColL1Norm`), and Remark 1.4 operator-norm condition
  (`IsCarberyOrthogonalOpNorm`).
- `SchatennG.tex`, Section 2 (`\label{compli}`), lines 167--187
  and Section 2.4.2 (`\label{Grok11}`), lines 537--542: block row operator $R$ (`blockRowOp`),
  Gram block operator $X = R^* R$ (`blockGramOp`), block formula $X_{ij} = T_i^{1/2} T_j^{1/2}$
  (`piLpEntry_blockGramOp`), $R R^* = \sum_j T_j$ (`blockRowOp_comp_adjoint`), and Schatten /
  operator-norm identities (`gauge_schatten_blockGramOp_eq`, `opNorm_blockGramOp_eq`).
- `SchatennG.tex`, Subsection 2.1, lines 188--212:
  positive Hilbert--Schmidt trace estimate $\|T_i^{1/2} T_j^{1/2}\|_{S_2}^2 \le \|T_i T_j\|_{S_1}$
  (`hilbertSchmidt_cfc_sqrt_comp_sq_le_traceClass`) and positive $p = 2$ Carbery inequality
  (`carbery_schatten_two_of_isPositive`).
-/

public section
noncomputable section

namespace Papers.arxiv_2606_04116

open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace ComplexOrder Matrix

/-! ### Section 1: Schatten Half-Exponent Product and Carbery Almost-Orthogonality -/

section CarberyDefs

private lemma inv_half_eq_add {p : ℝ} (hp : 2 ≤ p) : 1 / (p / 2) = 1 / p + 1 / p := by
  have hp0 : p ≠ 0 := by linarith
  field_simp [hp0]
  ring

/-- Composition `(A, B) ↦ A ∘L B` landing in `S_{p/2}(H)` for `A, B ∈ S_p(H)` with `2 ≤ p`, via
the noncommutative Schatten--Hölder inequality. -/
def compSchattenHalf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {p : ℝ} (hp : 2 ≤ p) (A B : TauCeti.SchattenEnd ℂ H p (by linarith)) :
    TauCeti.SchattenEnd ℂ H (p / 2) (by linarith) :=
  ⟨A.toContinuousLinearMap ∘L B.toContinuousLinearMap,
    TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
      (by linarith) (by linarith) (by linarith) (inv_half_eq_add hp)
      A.mem_finiteSubmodule B.mem_finiteSubmodule⟩

@[simp, grind =]
theorem toContinuousLinearMap_compSchattenHalf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    (A B : TauCeti.SchattenEnd ℂ H p (by linarith)) :
    (compSchattenHalf hp A B).toContinuousLinearMap =
      A.toContinuousLinearMap ∘L B.toContinuousLinearMap := by
  rfl

/-- The `S_{p/2}` carrier norm of `compSchattenHalf hp A B` equals the real value of the Schatten
`(p / 2)`-gauge of `A ∘L B`. -/
theorem norm_compSchattenHalf_eq_toReal_gauge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p)
    (A B : TauCeti.SchattenEnd ℂ H p (by linarith)) :
    ‖compSchattenHalf hp A B‖ =
      ((TauCeti.OperatorIdealFamily.schatten ℂ (p / 2) (by linarith)).gauge
        (A.toContinuousLinearMap ∘L B.toContinuousLinearMap)).toReal := by
  rw [TauCeti.SchattenSpace.norm_def, toContinuousLinearMap_compSchattenHalf]

/-- Schatten--Hölder submultiplicativity `‖A B‖_{S_{p/2}} ≤ ‖A‖_{S_p} ‖B‖_{S_p}` for `2 ≤ p`. -/
theorem norm_compSchattenHalf_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p) (A B : TauCeti.SchattenEnd ℂ H p (by linarith)) :
    ‖compSchattenHalf hp A B‖ ≤ ‖A‖ * ‖B‖ :=
  TauCeti.OperatorIdealFamily.norm_schatten_carrier_comp_le
    (by linarith) (by linarith) (by linarith) (inv_half_eq_add hp) A B

/-- Carbery's almost-orthogonality condition in `S_p(H)` (`2 ≤ p`): `α` is a symmetric matrix with
entries in `[0, 1]` such that both `‖T_i T_j*‖_{S_{p/2}}` and `‖T_i* T_j‖_{S_{p/2}}` are bounded
by `α_{ij}^2 ‖T_i‖_{S_p} ‖T_j‖_{S_p}`. -/
def IsCarberyOrthogonal {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (α : Matrix ι ι ℝ) : Prop :=
  α.IsSymm ∧ (∀ i j, α i j ∈ Set.Icc 0 1) ∧
    (∀ i j, ‖compSchattenHalf hp (T i) (T j).adjoint‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) ∧
    (∀ i j, ‖compSchattenHalf hp (T i).adjoint (T j)‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖)

/-- Definitional unfolding of `IsCarberyOrthogonal`. -/
theorem isCarberyOrthogonal_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (α : Matrix ι ι ℝ) :
    IsCarberyOrthogonal hp T α =
      (α.IsSymm ∧ (∀ i j, α i j ∈ Set.Icc 0 1) ∧
        (∀ i j, ‖compSchattenHalf hp (T i) (T j).adjoint‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) ∧
        (∀ i j, ‖compSchattenHalf hp (T i).adjoint (T j)‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖)) := by
  rfl

@[simp, grind =]
theorem isCarberyOrthogonal_iff {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {p : ℝ} (hp : 2 ≤ p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (α : Matrix ι ι ℝ) :
    IsCarberyOrthogonal hp T α ↔
      α.IsSymm ∧ (∀ i j, α i j ∈ Set.Icc 0 1) ∧
        (∀ i j, ‖compSchattenHalf hp (T i) (T j).adjoint‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) ∧
        (∀ i j, ‖compSchattenHalf hp (T i).adjoint (T j)‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) := by
  rfl

namespace IsCarberyOrthogonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {p : ℝ} {hp : 2 ≤ p} {T : ι → TauCeti.SchattenEnd ℂ H p (by linarith)} {α : Matrix ι ι ℝ}

/-- Symmetry of the coefficient matrix from `IsCarberyOrthogonal`. -/
theorem isSymm (h : IsCarberyOrthogonal hp T α) : α.IsSymm := h.1

/-- Membership `α i j ∈ [0, 1]` from `IsCarberyOrthogonal`. -/
theorem mem_Icc (h : IsCarberyOrthogonal hp T α) (i j : ι) : α i j ∈ Set.Icc 0 1 := h.2.1 i j

/-- Nonnegativity `0 ≤ α i j` from `IsCarberyOrthogonal`. -/
theorem nonneg (h : IsCarberyOrthogonal hp T α) (i j : ι) : 0 ≤ α i j := (h.mem_Icc i j).1

/-- Upper bound `α i j ≤ 1` from `IsCarberyOrthogonal`. -/
theorem le_one (h : IsCarberyOrthogonal hp T α) (i j : ι) : α i j ≤ 1 := (h.mem_Icc i j).2

/-- Row almost-orthogonality estimate `‖T_i T_j*‖_{S_{p/2}} ≤ α_{ij}^2 ‖T_i‖_{S_p} ‖T_j‖_{S_p}`. -/
theorem norm_comp_adjoint_le (h : IsCarberyOrthogonal hp T α) (i j : ι) :
    ‖compSchattenHalf hp (T i) (T j).adjoint‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖ :=
  h.2.2.1 i j

/-- Column almost-orthogonality estimate
`‖T_i* T_j‖_{S_{p/2}} ≤ α_{ij}^2 ‖T_i‖_{S_p} ‖T_j‖_{S_p}`. -/
theorem norm_adjoint_comp_le (h : IsCarberyOrthogonal hp T α) (i j : ι) :
    ‖compSchattenHalf hp (T i).adjoint (T j)‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖ :=
  h.2.2.2 i j

/-- Pullback of `IsCarberyOrthogonal` along an index map `f : κ → ι` via principal submatrix
reindexing `α.submatrix f f`. -/
theorem submatrix {κ : Type*} (h : IsCarberyOrthogonal hp T α) (f : κ → ι) :
    IsCarberyOrthogonal hp (T ∘ f) (α.submatrix f f) :=
  ⟨h.isSymm.submatrix f, fun i j ↦ h.mem_Icc (f i) (f j),
    fun i j ↦ h.norm_comp_adjoint_le (f i) (f j),
    fun i j ↦ h.norm_adjoint_comp_le (f i) (f j)⟩

/-- Pullback of `IsCarberyOrthogonal` along an index embedding `f : κ ↪ ι`. -/
theorem comp_embedding {κ : Type*} (h : IsCarberyOrthogonal hp T α) (f : κ ↪ ι) :
    IsCarberyOrthogonal hp (T ∘ f) (α.submatrix f f) :=
  h.submatrix f

end IsCarberyOrthogonal

/-- Endpoint `p = ∞` Carbery almost-orthogonality condition in operator norm on `H →L[ℂ] H`:
`α` is symmetric with entries in `[0, 1]` and bounds `‖T_i T_j*‖` and `‖T_i* T_j‖` by
`α_{ij}^2 ‖T_i‖ ‖T_j‖`. -/
def IsCarberyOrthogonalOpNorm {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) (α : Matrix ι ι ℝ) : Prop :=
  α.IsSymm ∧ (∀ i j, α i j ∈ Set.Icc 0 1) ∧
    (∀ i j, ‖T i ∘L (T j)†‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) ∧
    (∀ i j, ‖(T i)† ∘L T j‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖)

/-- Definitional unfolding of `IsCarberyOrthogonalOpNorm`. -/
theorem isCarberyOrthogonalOpNorm_def {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) (α : Matrix ι ι ℝ) :
    IsCarberyOrthogonalOpNorm T α =
      (α.IsSymm ∧ (∀ i j, α i j ∈ Set.Icc 0 1) ∧
        (∀ i j, ‖T i ∘L (T j)†‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) ∧
        (∀ i j, ‖(T i)† ∘L T j‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖)) := by
  rfl

@[simp, grind =]
theorem isCarberyOrthogonalOpNorm_iff {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) (α : Matrix ι ι ℝ) :
    IsCarberyOrthogonalOpNorm T α ↔
      α.IsSymm ∧ (∀ i j, α i j ∈ Set.Icc 0 1) ∧
        (∀ i j, ‖T i ∘L (T j)†‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) ∧
        (∀ i j, ‖(T i)† ∘L T j‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖) := by
  rfl

namespace IsCarberyOrthogonalOpNorm

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : ι → H →L[ℂ] H} {α : Matrix ι ι ℝ}

/-- Symmetry of the coefficient matrix from `IsCarberyOrthogonalOpNorm`. -/
theorem isSymm (h : IsCarberyOrthogonalOpNorm T α) : α.IsSymm := h.1

/-- Membership `α i j ∈ [0, 1]` from `IsCarberyOrthogonalOpNorm`. -/
theorem mem_Icc (h : IsCarberyOrthogonalOpNorm T α) (i j : ι) : α i j ∈ Set.Icc 0 1 := h.2.1 i j

/-- Nonnegativity `0 ≤ α i j` from `IsCarberyOrthogonalOpNorm`. -/
theorem nonneg (h : IsCarberyOrthogonalOpNorm T α) (i j : ι) : 0 ≤ α i j := (h.mem_Icc i j).1

/-- Upper bound `α i j ≤ 1` from `IsCarberyOrthogonalOpNorm`. -/
theorem le_one (h : IsCarberyOrthogonalOpNorm T α) (i j : ι) : α i j ≤ 1 := (h.mem_Icc i j).2

/-- Row almost-orthogonality estimate `‖T_i T_j*‖ ≤ α_{ij}^2 ‖T_i‖ ‖T_j‖` in operator norm. -/
theorem norm_comp_adjoint_le (h : IsCarberyOrthogonalOpNorm T α) (i j : ι) :
    ‖T i ∘L (T j)†‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖ :=
  h.2.2.1 i j

/-- Column almost-orthogonality estimate `‖T_i* T_j‖ ≤ α_{ij}^2 ‖T_i‖ ‖T_j‖` in operator norm. -/
theorem norm_adjoint_comp_le (h : IsCarberyOrthogonalOpNorm T α) (i j : ι) :
    ‖(T i)† ∘L T j‖ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖ :=
  h.2.2.2 i j

/-- Pullback of `IsCarberyOrthogonalOpNorm` along `f : κ → ι` via `α.submatrix f f`. -/
theorem submatrix {κ : Type*} (h : IsCarberyOrthogonalOpNorm T α) (f : κ → ι) :
    IsCarberyOrthogonalOpNorm (T ∘ f) (α.submatrix f f) :=
  ⟨h.isSymm.submatrix f, fun i j ↦ h.mem_Icc (f i) (f j),
    fun i j ↦ h.norm_comp_adjoint_le (f i) (f j),
    fun i j ↦ h.norm_adjoint_comp_le (f i) (f j)⟩

/-- Pullback of `IsCarberyOrthogonalOpNorm` along an index embedding `f : κ ↪ ι`. -/
theorem comp_embedding {κ : Type*} (h : IsCarberyOrthogonalOpNorm T α) (f : κ ↪ ι) :
    IsCarberyOrthogonalOpNorm (T ∘ f) (α.submatrix f f) :=
  h.submatrix f

end IsCarberyOrthogonalOpNorm

end CarberyDefs

/-! ### Section 2: Powered Coefficient Matrix, Schur Comparison Chain, and Quadratic Bounds -/

section AlphaPowMatrix

/-- Entrywise `r`-th power `(α_{ij}^r)` of a real coefficient matrix `α`. -/
def alphaPowMatrix {ι : Type*} (α : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ α i j ^ r

/-- Definitional expansion of `alphaPowMatrix`. -/
theorem alphaPowMatrix_def {ι : Type*} (α : Matrix ι ι ℝ) (r : ℝ) :
    alphaPowMatrix α r = Matrix.of fun i j ↦ α i j ^ r := by
  rfl

@[simp, grind =]
theorem alphaPowMatrix_apply {ι : Type*} (α : Matrix ι ι ℝ) (r : ℝ) (i j : ι) :
    alphaPowMatrix α r i j = α i j ^ r := by
  rfl

/-- Entrywise powers preserve matrix symmetry. -/
theorem alphaPowMatrix_isSymm {ι : Type*} {α : Matrix ι ι ℝ} (hα : α.IsSymm) (r : ℝ) :
    (alphaPowMatrix α r).IsSymm := by
  ext i j
  simp [hα.apply i j]

/-- Entrywise powers of a nonnegative matrix are nonnegative. -/
theorem alphaPowMatrix_nonneg {ι : Type*} {α : Matrix ι ι ℝ} (hα : ∀ i j, 0 ≤ α i j) (r : ℝ)
    (i j : ι) : 0 ≤ alphaPowMatrix α r i j :=
  Real.rpow_nonneg (hα i j) r

@[simp, grind =]
theorem alphaPowMatrix_submatrix {ι κ : Type*} (α : Matrix ι ι ℝ) (r : ℝ) (f g : κ → ι) :
    (alphaPowMatrix α r).submatrix f g = alphaPowMatrix (α.submatrix f g) r := by
  rfl

@[simp]
theorem alphaPowMatrix_one {ι : Type*} (α : Matrix ι ι ℝ) : alphaPowMatrix α 1 = α := by
  ext i j
  simp

/-- For `2 ≤ p`, the Hölder conjugate exponent `p' = p / (p - 1)` satisfies `1 < p'`. -/
theorem one_lt_conjExponent_of_two_le {p : ℝ} (hp : 2 ≤ p) : 1 < p.conjExponent :=
  (Real.HolderConjugate.conjExponent (by linarith : 1 < p)).symm.lt

/-- For `2 ≤ p`, the Hölder conjugate exponent `p' = p / (p - 1)` satisfies `1 ≤ p'`. -/
theorem one_le_conjExponent_of_two_le {p : ℝ} (hp : 2 ≤ p) : 1 ≤ p.conjExponent :=
  (one_lt_conjExponent_of_two_le hp).le

/-- For `2 ≤ p`, the Hölder conjugate exponent `p' = p / (p - 1)` satisfies `p' ≤ 2`. -/
theorem conjExponent_le_two_of_two_le {p : ℝ} (hp : 2 ≤ p) : p.conjExponent ≤ 2 := by
  rw [(Real.HolderConjugate.conjExponent (by linarith : 1 < p)).conjugate_eq,
    div_le_iff₀ (by linarith)]
  linarith

/-- The Hölder conjugate exponent of `2` is `2`. -/
@[simp]
theorem conjExponent_two : Real.conjExponent 2 = 2 :=
  Real.HolderConjugate.two_two.conjExponent_eq

open scoped Matrix.Norms.L2Operator

/-- Schur's test upper bound `‖(α_{ij}^r)‖_2 ≤ √(‖(α_{ij}^r)‖_1 ‖(α_{ij}^r)‖_∞)` for the Euclidean
operator norm of `alphaPowMatrix α r`. -/
theorem l2_opNorm_alphaPowMatrix_le_sqrt_l1_linf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Matrix ι ι ℝ) (r : ℝ) :
    ‖alphaPowMatrix α r‖ ≤
      Real.sqrt (Matrix.maxColL1Norm (alphaPowMatrix α r) *
        Matrix.maxRowL1Norm (alphaPowMatrix α r)) := by
  rw [mul_comm]
  exact Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 (alphaPowMatrix α r)

/-- For symmetric `α`, the induced `ℓ¹ → ℓ¹` and `ℓ∞ → ℓ∞` norms of `alphaPowMatrix α r`
coincide. -/
theorem maxColL1Norm_alphaPowMatrix_eq_maxRowL1Norm {ι : Type*} [Fintype ι] {α : Matrix ι ι ℝ}
    (hα_symm : α.IsSymm) (r : ℝ) :
    Matrix.maxColL1Norm (alphaPowMatrix α r) = Matrix.maxRowL1Norm (alphaPowMatrix α r) :=
  Matrix.maxColL1Norm_eq_maxRowL1Norm_of_isSymm (alphaPowMatrix_isSymm hα_symm r)

/-- For symmetric `α`, the geometric mean of the column and row `ℓ¹` norms of `alphaPowMatrix α r`
equals `Matrix.maxColL1Norm (alphaPowMatrix α r)`. -/
theorem sqrt_l1_linf_alphaPowMatrix_eq_maxColL1Norm {ι : Type*} [Fintype ι] {α : Matrix ι ι ℝ}
    (hα_symm : α.IsSymm) (r : ℝ) :
    Real.sqrt (Matrix.maxColL1Norm (alphaPowMatrix α r) *
      Matrix.maxRowL1Norm (alphaPowMatrix α r)) = Matrix.maxColL1Norm (alphaPowMatrix α r) := by
  rw [← maxColL1Norm_alphaPowMatrix_eq_maxRowL1Norm hα_symm r,
    Real.sqrt_mul_self (Matrix.maxColL1Norm_nonneg _)]

/-- When `α` has entries in `[0, 1]` and `1 ≤ r`, raising entries to the `r`-th power does not
increase the maximum row `ℓ¹` norm. -/
theorem maxRowL1Norm_alphaPowMatrix_le_maxRowL1Norm {ι : Type*} [Fintype ι] {α : Matrix ι ι ℝ}
    (hα : ∀ i j, α i j ∈ Set.Icc 0 1) {r : ℝ} (hr : 1 ≤ r) :
    Matrix.maxRowL1Norm (alphaPowMatrix α r) ≤ Matrix.maxRowL1Norm α := by
  refine (Matrix.maxRowL1Norm_le_iff _).mpr ⟨Matrix.maxRowL1Norm_nonneg α, fun i ↦ ?_⟩
  refine (?_ : Matrix.rowL1Norm (alphaPowMatrix α r) i ≤ Matrix.rowL1Norm α i).trans
    (Matrix.rowL1Norm_le_maxRowL1Norm α i)
  rw [Matrix.rowL1Norm_def, Matrix.rowL1Norm_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h0 : 0 ≤ α i j := (hα i j).1
  have h1 : α i j ≤ 1 := (hα i j).2
  rw [alphaPowMatrix_apply, Real.norm_of_nonneg (Real.rpow_nonneg h0 r), Real.norm_of_nonneg h0]
  exact Real.rpow_le_self_of_le_one h0 h1 hr

/-- When `α` has entries in `[0, 1]` and `1 ≤ r`, raising entries to the `r`-th power does not
increase the maximum column `ℓ¹` norm. -/
theorem maxColL1Norm_alphaPowMatrix_le_maxColL1Norm {ι : Type*} [Fintype ι] {α : Matrix ι ι ℝ}
    (hα : ∀ i j, α i j ∈ Set.Icc 0 1) {r : ℝ} (hr : 1 ≤ r) :
    Matrix.maxColL1Norm (alphaPowMatrix α r) ≤ Matrix.maxColL1Norm α := by
  rw [Matrix.maxColL1Norm_eq_maxRowL1Norm_transpose, Matrix.maxColL1Norm_eq_maxRowL1Norm_transpose]
  have htr : (alphaPowMatrix α r)ᵀ = alphaPowMatrix αᵀ r := by
    ext i j
    simp
  rw [htr]
  exact maxRowL1Norm_alphaPowMatrix_le_maxRowL1Norm (fun i j ↦ hα j i) hr

/-- Full Schur comparison estimate `‖(α_{ij}^r)‖_2 ≤ ‖(α_{ij})‖_1` for symmetric `α` with entries
in `[0, 1]` and `1 ≤ r`. -/
theorem l2_opNorm_alphaPowMatrix_le_maxColL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Matrix ι ι ℝ} (hα_symm : α.IsSymm) (hα : ∀ i j, α i j ∈ Set.Icc 0 1) {r : ℝ}
    (hr : 1 ≤ r) : ‖alphaPowMatrix α r‖ ≤ Matrix.maxColL1Norm α :=
  (l2_opNorm_alphaPowMatrix_le_sqrt_l1_linf α r).trans <|
    (sqrt_l1_linf_alphaPowMatrix_eq_maxColL1Norm hα_symm r).le.trans <|
      maxColL1Norm_alphaPowMatrix_le_maxColL1Norm hα hr

/-- Row-norm formulation `‖(α_{ij}^r)‖_2 ≤ sup_i ∑_j |α_{ij}|` for symmetric `α` with entries in
`[0, 1]` and `1 ≤ r`. -/
theorem l2_opNorm_alphaPowMatrix_le_maxRowL1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Matrix ι ι ℝ} (hα_symm : α.IsSymm) (hα : ∀ i j, α i j ∈ Set.Icc 0 1) {r : ℝ}
    (hr : 1 ≤ r) : ‖alphaPowMatrix α r‖ ≤ Matrix.maxRowL1Norm α := by
  rw [← Matrix.maxColL1Norm_eq_maxRowL1Norm_of_isSymm hα_symm]
  exact l2_opNorm_alphaPowMatrix_le_maxColL1Norm hα_symm hα hr

/-- Specialization of the Schur comparison bound `‖(α_{ij}^{p'})‖_2 ≤ ‖(α_{ij})‖_1` to the Hölder
conjugate exponent `p' = p.conjExponent` for `2 ≤ p`. -/
theorem l2_opNorm_alphaPowMatrix_conjExponent_le_maxColL1Norm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α : Matrix ι ι ℝ} (hα_symm : α.IsSymm) (hα : ∀ i j, α i j ∈ Set.Icc 0 1)
    {p : ℝ} (hp : 2 ≤ p) : ‖alphaPowMatrix α p.conjExponent‖ ≤ Matrix.maxColL1Norm α :=
  l2_opNorm_alphaPowMatrix_le_maxColL1Norm hα_symm hα (one_le_conjExponent_of_two_le hp)

/-- Real Euclidean quadratic-form inequality `∑_i ∑_j M_{ij} x_i x_j ≤ ‖M‖_2 ∑_j x_j^2` for any
real square matrix `M` and vector `x : ι → ℝ`. -/
theorem sum_mul_le_l2_opNorm_mul_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (x : ι → ℝ) : ∑ i, ∑ j, M i j * x i * x j ≤ ‖M‖ * ∑ j, x j ^ 2 := by
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := M.toEuclideanLin.toContinuousLinearMap
  have hquad : ∑ i, ∑ j, M i j * x i * x j = ⟪v, L v⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ j, M i j * x i * x j = ⟪x i, (M *ᵥ x) i⟫_ℝ
    simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ i, ∑ j, M i j * x i * x j
      = ⟪v, L v⟫_ℝ := hquad
    _ ≤ ‖v‖ * ‖L v‖ := real_inner_le_norm v (L v)
    _ ≤ ‖v‖ * (‖L‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg v)
    _ = ‖M‖ * ‖v‖ ^ 2 := by rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]; ring
    _ = ‖M‖ * ∑ j, x j ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]

end AlphaPowMatrix

/-! ### Section 3: Finite Hilbert Sum `PiLp 2 (fun _ : ι ↦ H)` and Block Gram Operators -/

section BlockHilbertSpace

/-- Coordinate isometric inclusion `h ↦ PiLp.single 2 j h` of `H` into the `j`-th summand of the
finite Hilbert direct sum `PiLp 2 (fun _ : ι ↦ H)`. -/
def piLpSingleL (ι : Type*) [DecidableEq ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (j : ι) : H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) j

/-- Definitional expansion of `piLpSingleL`. -/
theorem piLpSingleL_def (ι : Type*) [DecidableEq ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (j : ι) :
    piLpSingleL ι H j =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) j := by
  rfl

@[simp, grind =]
theorem piLpSingleL_apply {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (j : ι) (h : H) :
    piLpSingleL ι H j h = PiLp.single 2 j h := by
  rfl

/-- Contractive norm bound `‖piLpSingleL ι H j‖ ≤ 1` (with equality when `H` is nontrivial). -/
theorem norm_piLpSingleL_le {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (j : ι) : ‖piLpSingleL ι H j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by simp [PiLp.norm_single]

@[simp]
theorem adjoint_piLpSingleL {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (j : ι) :
    (piLpSingleL ι H j)† = PiLp.proj 2 (fun _ : ι ↦ H) j := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro w h
  rw [PiLp.inner_apply, piLpSingleL_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

@[simp]
theorem adjoint_piLpProj {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (j : ι) :
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) j)† = piLpSingleL ι H j := by
  rw [← adjoint_piLpSingleL, ContinuousLinearMap.adjoint_adjoint]

/-- The `(i, j)`-block of an operator `Y` on `PiLp 2 (fun _ : ι ↦ H)` equals
`PiLp.proj 2 _ i ∘L Y ∘L piLpSingleL ι H j`. -/
theorem piLpEntry_eq_proj_comp_single {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Y : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) (i j : ι) :
    Y.piLpEntry i j = PiLp.proj 2 (fun _ : ι ↦ H) i ∘L Y ∘L piLpSingleL ι H j := by
  ext h
  simp

/-- Matrix-unit block lift placing `A : H →L[ℂ] H` in the `(i, j)` block of
`PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)` and `0` elsewhere. -/
def blockLift {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i j : ι) (A : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  piLpSingleL ι H i ∘L A ∘L PiLp.proj 2 (fun _ : ι ↦ H) j

/-- Definitional expansion of `blockLift`. -/
theorem blockLift_def {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i j : ι) (A : H →L[ℂ] H) :
    blockLift i j A = piLpSingleL ι H i ∘L A ∘L PiLp.proj 2 (fun _ : ι ↦ H) j := by
  rfl

@[simp, grind =]
theorem blockLift_apply {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i j : ι) (A : H →L[ℂ] H) (w : PiLp 2 (fun _ : ι ↦ H)) :
    blockLift i j A w = PiLp.single 2 i (A (w j)) := by
  rfl

@[simp, grind =]
theorem piLpEntry_blockLift {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i j i' j' : ι) (A : H →L[ℂ] H) :
    (blockLift i j A).piLpEntry i' j' = if i' = i ∧ j' = j then A else 0 := by
  ext h
  simp only [ContinuousLinearMap.piLpEntry_apply, blockLift_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · simp [hi]

@[simp]
theorem adjoint_blockLift {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (i j : ι) (A : H →L[ℂ] H) :
    (blockLift i j A)† = blockLift j i (A†) := by
  rw [blockLift_def, blockLift_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_piLpSingleL, adjoint_piLpProj,
    ContinuousLinearMap.comp_assoc]

/-- Decomposition of any bounded operator on `PiLp 2 (fun _ : ι ↦ H)` into the finite sum of its
matrix-unit block lifts. -/
theorem eq_sum_blockLift_piLpEntry {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Y : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :
    Y = ∑ i, ∑ j, blockLift i j (Y.piLpEntry i j) := by
  ext w k
  rw [Y.apply_eq_sum_piLpEntry w k]
  symm
  simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, blockLift_apply]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · intro i _ hik
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hik.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma orthonormal_piLpSingle_hilbertBasis {ι κ H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis κ ℂ H) :
    Orthonormal ℂ (fun p : ι × κ ↦ PiLp.single 2 (β := fun _ : ι ↦ H) p.1 (b p.2)) :=
  ⟨fun ⟨j, k⟩ ↦ by rw [PiLp.norm_single, b.orthonormal.1 k],
    fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne ↦ by
      dsimp only
      rw [PiLp.inner_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (Prod.mk j₁) h)
        rw [Finset.sum_eq_single j₁]
        · simp [b.orthonormal.2 hk]
        · intro i _ hij
          simp [hij]
        · intro h; exact (h (Finset.mem_univ j₁)).elim
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i = j₁
        · subst hi; simp [hj]
        · simp [hi]⟩

/-- Product Hilbert basis on `PiLp 2 (fun _ : ι ↦ H)` built from a Hilbert basis on `H`. -/
private def piLpHilbertBasis {ι κ H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis κ ℂ H) :
    HilbertBasis (ι × κ) ℂ (PiLp 2 (fun _ : ι ↦ H)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_piLpSingle_hilbertBasis b) (by
    rw [Submodule.eq_bot_iff]
    intro w hw
    ext j
    change w j = 0
    refine b.repr.injective ?_
    rw [map_zero]
    ext k
    rw [lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply]
    have hmem : PiLp.single 2 (β := fun _ : ι ↦ H) j (b k) ∈
        Submodule.span ℂ (Set.range fun p : ι × κ ↦ PiLp.single 2 p.1 (b p.2)) :=
      Submodule.subset_span ⟨(j, k), rfl⟩
    have horth := Submodule.inner_right_of_mem_orthogonal hmem hw
    rw [PiLp.inner_apply, Finset.sum_eq_single j] at horth
    · simpa using horth
    · intro i _ hij
      simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim)

@[simp]
private lemma piLpHilbertBasis_apply {ι κ H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis κ ℂ H)
    (p : ι × κ) : piLpHilbertBasis b p = PiLp.single 2 p.1 (b p.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_piLpSingle_hilbertBasis b) _) p

private lemma rpow_one_half_sq_ennreal (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma enorm_sq_piLp {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (z : PiLp 2 (fun _ : ι ↦ H)) :
    ‖z‖ₑ ^ 2 = ∑ i : ι, ‖z i‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z), PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Exact block Hilbert--Schmidt energy identity in `ℝ≥0∞`:
`‖Y‖_{S_2(H^ι)}^2 = ∑_i ∑_j ‖Y_{ij}‖_{S_2(H)}^2`. -/
theorem gauge_schatten_two_sq_piLp {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Y : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :
    (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge Y ^ 2 =
      ∑ i : ι, ∑ j : ι,
        (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (Y.piLpEntry i j) ^ 2 := by
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ H
  let B := piLpHilbertBasis (ι := ι) b
  simp_rw [TauCeti.OperatorIdealFamily.schatten_two,
    TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt Y B,
    fun i j ↦ TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt (Y.piLpEntry i j) b,
    rpow_one_half_sq_ennreal]
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, _root_.tsum_prod', tsum_fintype]
  have hrow : ∀ j : ι, (∑' k : κ, ‖Y (B (j, k))‖ₑ ^ 2) =
      ∑ i : ι, (Y.piLpEntry i j).hilbertSchmidtEnergy b := fun j ↦ by
    dsimp only [B]
    simp_rw [piLpHilbertBasis_apply, enorm_sq_piLp, ← ContinuousLinearMap.piLpEntry_apply]
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact Finset.sum_congr rfl fun i _ ↦ (ContinuousLinearMap.hilbertSchmidtEnergy_def _ _).symm
  simp_rw [hrow]
  exact Finset.sum_comm

/-- Blockwise characterization of Hilbert--Schmidt membership on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem mem_schatten_two_piLp_iff {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Y : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :
    TauCeti.IsSchatten 2 one_le_two Y ↔
      ∀ i j, TauCeti.IsSchatten 2 one_le_two (Y.piLpEntry i j) := by
  simp only [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply, lt_top_iff_ne_top]
  have hpow : ∀ x : ℝ≥0∞, x ≠ ∞ ↔ x ^ 2 ≠ ∞ := fun x ↦ by simp [ENNReal.pow_eq_top_iff]
  rw [hpow, gauge_schatten_two_sq_piLp]
  simp [ENNReal.sum_eq_top, ENNReal.pow_eq_top_iff]

/-- Real-valued block Hilbert--Schmidt squared-norm identity on `PiLp 2 (fun _ : ι ↦ H)` when
all blocks belong to `S_2(H)`. -/
theorem toReal_gauge_schatten_two_sq_piLp {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Y : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)}
    (hY : ∀ i j, TauCeti.IsSchatten 2 one_le_two (Y.piLpEntry i j)) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge Y).toReal ^ 2 =
      ∑ i : ι, ∑ j : ι,
        ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
          (Y.piLpEntry i j)).toReal ^ 2 := by
  have hfin : ∀ i j, (TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
      (Y.piLpEntry i j) < ∞ := fun i j ↦ by
    simpa only [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply] using hY i j
  rw [← ENNReal.toReal_pow, gauge_schatten_two_sq_piLp, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_pow _ 2
    · intro j _
      exact ENNReal.pow_ne_top (hfin i j).ne
  · intro i _
    rw [ne_eq, ENNReal.sum_eq_top]
    rintro ⟨j, _, hj_top⟩
    exact ENNReal.pow_ne_top (hfin i j).ne hj_top

open scoped Matrix.Norms.L2Operator in
/-- Block operator-norm majorization: if `‖Y_{ij}‖ ≤ C_{ij}` entrywise for a real matrix
`C : Matrix ι ι ℝ`, then `‖Y‖ ≤ ‖C‖_2`. -/
theorem opNorm_piLp_le_of_piLpEntry_le {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Y : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) (C : Matrix ι ι ℝ)
    (hY : ∀ i j, ‖Y.piLpEntry i j‖ ≤ C i j) :
    ‖Y‖ ≤ ‖C‖ := by
  refine Y.opNorm_le_bound (norm_nonneg C) fun h ↦ ?_
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ ‖h j‖)
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := C.toEuclideanLin.toContinuousLinearMap
  have hv_norm : ‖v‖ = ‖h‖ := by
    refine le_antisymm ?_ ?_ <;>
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ i : ι, ‖Y h i‖ ≤ (L v) i := fun i ↦ by
    rw [Y.apply_eq_sum_piLpEntry h i]
    calc ‖∑ j, Y.piLpEntry i j (h j)‖
        ≤ ∑ j, ‖Y.piLpEntry i j (h j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖Y.piLpEntry i j‖ * ‖h j‖ :=
          Finset.sum_le_sum fun j _ ↦ (Y.piLpEntry i j).le_opNorm (h j)
      _ ≤ ∑ j, C i j * ‖h j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hY i j) (norm_nonneg _)
      _ = (L v) i := rfl
  have hsq : ‖Y h‖ ^ 2 ≤ ‖L v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  have hnorm_le : ‖Y h‖ ≤ ‖L v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc ‖Y h‖ ≤ ‖L v‖ := hnorm_le
    _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    _ = ‖C‖ * ‖h‖ := by rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, hv_norm]

/-- Block row operator `R(h) = ∑_j (T_j)^{1/2} h_j` from `PiLp 2 (fun _ : ι ↦ H)` to `H`. -/
def blockRowOp {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] H :=
  ∑ j, CFC.sqrt (T j) ∘L PiLp.proj 2 (fun _ : ι ↦ H) j

/-- Definitional expansion of `blockRowOp`. -/
theorem blockRowOp_def {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) :
    blockRowOp T = ∑ j, CFC.sqrt (T j) ∘L PiLp.proj 2 (fun _ : ι ↦ H) j := by
  rfl

@[simp]
theorem blockRowOp_apply {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) (h : PiLp 2 (fun _ : ι ↦ H)) :
    blockRowOp T h = ∑ j, CFC.sqrt (T j) (h j) := by
  simp [blockRowOp_def]

/-- Gram block operator `X = R† ∘L R` on `PiLp 2 (fun _ : ι ↦ H)`. -/
def blockGramOp {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (blockRowOp T)† ∘L blockRowOp T

/-- Definitional expansion of `blockGramOp`. -/
theorem blockGramOp_def {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → H →L[ℂ] H) :
    blockGramOp T = (blockRowOp T)† ∘L blockRowOp T := by
  rfl

/-- Positivity of `CFC.sqrt A` as a Hilbert-space operator. -/
theorem cfc_sqrt_isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : (CFC.sqrt A).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)

/-- Self-adjointness `(CFC.sqrt A)† = CFC.sqrt A` of the continuous functional calculus square
root. -/
@[simp]
theorem adjoint_cfc_sqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : (CFC.sqrt A)† = CFC.sqrt A :=
  (cfc_sqrt_isPositive A).isSelfAdjoint.adjoint_eq

/-- For a positive operator `A : H →L[ℂ] H`, `CFC.sqrt A ∘L CFC.sqrt A = A`. -/
theorem cfc_sqrt_comp_self_of_isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsPositive) :
    CFC.sqrt A ∘L CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A (ContinuousLinearMap.nonneg_iff_isPositive.mpr hA)

@[simp]
theorem adjoint_blockRowOp_apply {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : ι → H →L[ℂ] H) (x : H) (j : ι) :
    ((blockRowOp T)†) x j = CFC.sqrt (T j) x := by
  have heq : ((blockRowOp T)†) x = WithLp.toLp 2 (fun k ↦ CFC.sqrt (T k) x) := by
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, blockRowOp_apply, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_cfc_sqrt]
  exact congrArg (fun z : PiLp 2 (fun _ : ι ↦ H) ↦ z j) heq

/-- The `(i, j)`-block of `blockGramOp T` is `(T_i)^{1/2} ∘L (T_j)^{1/2}`. -/
@[simp]
theorem piLpEntry_blockGramOp {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : ι → H →L[ℂ] H) (i j : ι) :
    (blockGramOp T).piLpEntry i j = CFC.sqrt (T i) ∘L CFC.sqrt (T j) := by
  ext h
  simp only [ContinuousLinearMap.piLpEntry_apply, blockGramOp_def, ContinuousLinearMap.comp_apply,
    adjoint_blockRowOp_apply, blockRowOp_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- For a family of positive operators `T_j`, `R ∘L R† = ∑_j T_j`. -/
theorem blockRowOp_comp_adjoint {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : ι → H →L[ℂ] H}
    (hpos : ∀ j, (T j).IsPositive) :
    blockRowOp T ∘L (blockRowOp T)† = ∑ j, T j := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, blockRowOp_apply, adjoint_blockRowOp_apply,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (CFC.sqrt (T j) ∘L CFC.sqrt (T j)) x = T j x
  rw [cfc_sqrt_comp_self_of_isPositive (hpos j)]

/-- For any `1 ≤ q` and positive family `T_j`, the Schatten `q`-gauge of the Gram block operator
`blockGramOp T` on `H^ι` equals the Schatten `q`-gauge of `∑_j T_j` on `H`. -/
theorem gauge_schatten_blockGramOp_eq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : ι → H →L[ℂ] H}
    (hpos : ∀ j, (T j).IsPositive) {q : ℝ} (hq : 1 ≤ q) :
    (TauCeti.OperatorIdealFamily.schatten ℂ q hq).gauge (blockGramOp T) =
      (TauCeti.OperatorIdealFamily.schatten ℂ q hq).gauge (∑ j, T j) := by
  rw [blockGramOp_def, TauCeti.gauge_schatten_adjoint_comp_self q hq (blockRowOp T),
    ← TauCeti.gauge_schatten_adjoint (2 * q) (by linarith) (blockRowOp T),
    ← TauCeti.gauge_schatten_adjoint_comp_self q hq ((blockRowOp T)†),
    ContinuousLinearMap.adjoint_adjoint, blockRowOp_comp_adjoint hpos]

/-- Real-valued Schatten `q`-norm equality between `blockGramOp T` and `∑_j T_j` for positive
operators `T_j`. -/
theorem toReal_gauge_schatten_blockGramOp_eq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : ι → H →L[ℂ] H}
    (hpos : ∀ j, (T j).IsPositive) {q : ℝ} (hq : 1 ≤ q) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ q hq).gauge (blockGramOp T)).toReal =
      ((TauCeti.OperatorIdealFamily.schatten ℂ q hq).gauge (∑ j, T j)).toReal :=
  congrArg ENNReal.toReal (gauge_schatten_blockGramOp_eq hpos hq)

/-- Operator-norm equality `‖blockGramOp T‖ = ‖∑_j T_j‖` for positive operators `T_j`. -/
theorem opNorm_blockGramOp_eq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : ι → H →L[ℂ] H}
    (hpos : ∀ j, (T j).IsPositive) :
    ‖blockGramOp T‖ = ‖∑ j, T j‖ := by
  calc ‖blockGramOp T‖
      = ‖(blockRowOp T)† ∘L blockRowOp T‖ := rfl
    _ = ‖blockRowOp T‖ * ‖blockRowOp T‖ := ContinuousLinearMap.norm_adjoint_comp_self _
    _ = ‖(blockRowOp T)†‖ * ‖(blockRowOp T)†‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖((blockRowOp T)†)† ∘L (blockRowOp T)†‖ :=
        (ContinuousLinearMap.norm_adjoint_comp_self _).symm
    _ = ‖blockRowOp T ∘L (blockRowOp T)†‖ := by rw [ContinuousLinearMap.adjoint_adjoint]
    _ = ‖∑ j, T j‖ := by rw [blockRowOp_comp_adjoint hpos]

end BlockHilbertSpace

/-! ### Section 4: Positive Hilbert--Schmidt Case (`p = 2`) -/

section PositiveHilbertSchmidt

/-- If `A` is positive and belongs to `S_2(H)`, then `CFC.sqrt A` belongs to `S_4(H)`. -/
theorem mem_schatten_four_cfc_sqrt_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA_pos : A.IsPositive)
    (hA : TauCeti.IsSchatten 2 one_le_two A) :
    TauCeti.IsSchatten 4 (by norm_num) (CFC.sqrt A) := by
  rw [TauCeti.mem_schatten_four_iff_adjoint_comp_self_hs, adjoint_cfc_sqrt,
    cfc_sqrt_comp_self_of_isPositive hA_pos]
  exact (TauCeti.mem_schatten_two_iff_isHilbertSchmidt A).mp hA

/-- If `A, B` are positive operators in `S_2(H)`, then `CFC.sqrt A ∘L CFC.sqrt B` belongs to
`S_2(H)`. -/
theorem mem_schatten_two_cfc_sqrt_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hA_pos : A.IsPositive) (hB_pos : B.IsPositive)
    (hA : TauCeti.IsSchatten 2 one_le_two A) (hB : TauCeti.IsSchatten 2 one_le_two B) :
    TauCeti.IsSchatten 2 one_le_two (CFC.sqrt A ∘L CFC.sqrt B) := by
  rw [TauCeti.mem_schatten_two_iff_isHilbertSchmidt, ← adjoint_cfc_sqrt B]
  exact TauCeti.comp_adjoint_isHilbertSchmidt_of_mem_schatten_four
    (mem_schatten_four_cfc_sqrt_of_isPositive hA_pos hA)
    (mem_schatten_four_cfc_sqrt_of_isPositive hB_pos hB)

/-- For positive Hilbert--Schmidt operators `A, B ∈ S_2(H)`,
`‖A^{1/2} B^{1/2}‖_{S_2}^2 = tr(A B) ≤ ‖A B‖_{S_1}`. -/
theorem hilbertSchmidt_cfc_sqrt_comp_sq_le_traceClass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H} (hA_pos : A.IsPositive)
    (hB_pos : B.IsPositive) (hA : TauCeti.IsSchatten 2 one_le_two A)
    (hB : TauCeti.IsSchatten 2 one_le_two B) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
      (CFC.sqrt A ∘L CFC.sqrt B)).toReal ^ 2 ≤
      ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (A ∘L B)).toReal := by
  have hA4 := mem_schatten_four_cfc_sqrt_of_isPositive hA_pos hA
  have hB4 := mem_schatten_four_cfc_sqrt_of_isPositive hB_pos hB
  have hAB1 : TauCeti.IsSchatten 1 le_rfl (A ∘L B) :=
    TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
      one_le_two one_le_two le_rfl (by norm_num) hA hB
  have hhs : ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
      (CFC.sqrt A ∘L CFC.sqrt B)).toReal =
      (CFC.sqrt A ∘L (CFC.sqrt B)†).hilbertSchmidtNorm := by
    rw [adjoint_cfc_sqrt]
    exact (congrArg (fun Φ : TauCeti.OperatorIdealFamily ℂ ↦
      (Φ.gauge (CFC.sqrt A ∘L CFC.sqrt B)).toReal)
      (TauCeti.OperatorIdealFamily.schatten_two (𝕜 := ℂ))).trans
      (TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt _)
  calc ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (CFC.sqrt A ∘L CFC.sqrt B)).toReal ^ 2
      = (CFC.sqrt A ∘L (CFC.sqrt B)†).hilbertSchmidtNorm ^ 2 := by rw [hhs]
    _ = RCLike.re (((((CFC.sqrt A)† ∘L CFC.sqrt A) ∘L
          ((CFC.sqrt B)† ∘L CFC.sqrt B))).operatorTrace) :=
        TauCeti.hilbertSchmidtNorm_comp_adjoint_sq_eq_re_operatorTrace hA4 hB4
    _ = RCLike.re ((A ∘L B).operatorTrace) := by
        rw [adjoint_cfc_sqrt, adjoint_cfc_sqrt,
          cfc_sqrt_comp_self_of_isPositive hA_pos, cfc_sqrt_comp_self_of_isPositive hB_pos]
    _ ≤ ‖(A ∘L B).operatorTrace‖ := RCLike.re_le_norm _
    _ = ‖((ContinuousLinearMap.id ℂ H)† ∘L (A ∘L B)).operatorTrace‖ := by
        rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
    _ ≤ ‖ContinuousLinearMap.id ℂ H‖ *
          ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (A ∘L B)).toReal :=
        TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul (ContinuousLinearMap.id ℂ H) hAB1
    _ ≤ 1 * ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (A ∘L B)).toReal :=
        mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le ENNReal.toReal_nonneg
    _ = ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (A ∘L B)).toReal := one_mul _

open scoped Matrix.Norms.L2Operator

/-- Positive `p = 2` Carbery inequality in square-root form: for finite positive families in
`S_2(H)` satisfying `IsCarberyOrthogonal`,
`‖∑_j T_j‖_{S_2} ≤ √‖(α_{ij}^2)‖_2 * √(∑_j ‖T_j‖_{S_2}^2)`. -/
theorem carbery_schatten_two_of_isPositive_sqrt {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ι → TauCeti.SchattenEnd ℂ H 2 one_le_two)
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal le_rfl T α) :
    ‖∑ j, T j‖ ≤ Real.sqrt ‖alphaPowMatrix α 2‖ * Real.sqrt (∑ j, ‖T j‖ ^ 2) := by
  set T₀ : ι → H →L[ℂ] H := fun j ↦ (T j).toContinuousLinearMap
  have hsum_clm : (∑ j, T j).toContinuousLinearMap = ∑ j, T₀ j := by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _) T Finset.univ
  have hnorm_eq : ‖∑ j, T j‖ =
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge (blockGramOp T₀)).toReal := by
    rw [TauCeti.SchattenSpace.norm_def, hsum_clm,
      ← toReal_gauge_schatten_blockGramOp_eq hpos one_le_two]
  have hmem_entry : ∀ i j, TauCeti.IsSchatten 2 one_le_two ((blockGramOp T₀).piLpEntry i j) := by
    intro i j
    rw [piLpEntry_blockGramOp]
    exact mem_schatten_two_cfc_sqrt_comp (hpos i) (hpos j)
      (T i).mem_finiteSubmodule (T j).mem_finiteSubmodule
  have hentry_le : ∀ i j,
      ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        ((blockGramOp T₀).piLpEntry i j)).toReal ^ 2 ≤
        alphaPowMatrix α 2 i j * ‖T i‖ * ‖T j‖ := by
    intro i j
    rw [piLpEntry_blockGramOp]
    have htr := hilbertSchmidt_cfc_sqrt_comp_sq_le_traceClass (hpos i) (hpos j)
      (T i).mem_finiteSubmodule (T j).mem_finiteSubmodule
    have hadj_j : (T j).adjoint.toContinuousLinearMap = T₀ j := by
      rw [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
      exact (hpos j).isSelfAdjoint.adjoint_eq
    have hgauge_eq : ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
        (T₀ i ∘L T₀ j)).toReal = ‖compSchattenHalf (le_rfl : (2 : ℝ) ≤ 2) (T i) (T j).adjoint‖ := by
      rw [norm_compSchattenHalf_eq_toReal_gauge, hadj_j,
        TauCeti.OperatorIdealFamily.gauge_schatten, TauCeti.OperatorIdealFamily.gauge_schatten,
        show (2 : ℝ) / 2 = 1 by norm_num]
    calc ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
          (CFC.sqrt (T₀ i) ∘L CFC.sqrt (T₀ j))).toReal ^ 2
        ≤ ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (T₀ i ∘L T₀ j)).toReal := htr
      _ = ‖compSchattenHalf (le_rfl : (2 : ℝ) ≤ 2) (T i) (T j).adjoint‖ := hgauge_eq
      _ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖ := hα.norm_comp_adjoint_le i j
      _ = alphaPowMatrix α 2 i j * ‖T i‖ * ‖T j‖ := by rw [alphaPowMatrix_apply, Real.rpow_two]
  have hsq : ‖∑ j, T j‖ ^ 2 ≤ ‖alphaPowMatrix α 2‖ * ∑ j, ‖T j‖ ^ 2 := by
    rw [hnorm_eq, toReal_gauge_schatten_two_sq_piLp hmem_entry]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_le i j).trans
      (sum_mul_le_l2_opNorm_mul_sum_sq (alphaPowMatrix α 2) (fun j ↦ ‖T j‖))
  calc ‖∑ j, T j‖
      = Real.sqrt (‖∑ j, T j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖alphaPowMatrix α 2‖ * ∑ j, ‖T j‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ‖alphaPowMatrix α 2‖ * Real.sqrt (∑ j, ‖T j‖ ^ 2) :=
        Real.sqrt_mul (norm_nonneg _) _

/-- Positive `p = 2` Carbery inequality in general conjugate-exponent form:
`‖∑_j T_j‖_{S_2} ≤ ‖(α_{ij}^{p'})‖_2^{1/p'} * (∑_j ‖T_j‖_{S_2}^2)^{1/2}` for `p = 2`. -/
theorem carbery_schatten_two_of_isPositive {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ι → TauCeti.SchattenEnd ℂ H 2 one_le_two)
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal le_rfl T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α (Real.conjExponent 2)‖ ^ (1 / Real.conjExponent 2) *
      (∑ j, ‖T j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [conjExponent_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact carbery_schatten_two_of_isPositive_sqrt T hpos hα

end PositiveHilbertSchmidt

end Papers.arxiv_2606_04116

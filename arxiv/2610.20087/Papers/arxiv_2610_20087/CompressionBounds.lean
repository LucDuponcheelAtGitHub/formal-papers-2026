module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou, "Binary Cyclic Gradient Coding: Exact
Recovery and Robustness to Compression", arXiv:2610.20087 (v2),
https://arxiv.org/abs/2610.20087v2. Original paper copyright (c) 2026 Hassan Ou-azzou, Imad
Kissami, and El Houcine Bergou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2610_20087.BCGCEncoding

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Compatibility of Binary Gradient Coding with Gradient Compression

Formalization of Section 4 (`\label{Sec_Compression}`, `\label{eq:coded}` through Corollary 4.8
`\label{cor:topk}`) of Ou-azzou, Kissami, and Bergou (`arXiv:2610.20087v2`, `main.tex`).

## Main declarations (in `Papers.arxiv_2610_20087`)

- Coded update: `codedCompressedGrad`,
  `codedCompressedGrad_of_linearMap`.
- Error bounds: `compressionError`, `lInfNormVec`,
  `l1NormVec`, `maxNormOn`, `codedCompressedGrad_sub_fullGrad`,
  `norm_codedCompressedGrad_sub_fullGrad_le_min`,
  `norm_codedCompressedGrad_indicatorVec_sub_fullGrad_le`.
- Coarse partition: `coarseChunk`, `chunkWeight`, `coarseWeight`,
  `coarseWeight_chunkWeight`, `isFinsetPartition_coarseChunk`,
  `codedCompressedGrad_indicatorVec_eq_sum_coarseChunk`, `partialGrad_coarseChunk_hasFDerivAt`,
  `hasFDerivAt_additiveLoss_coarseChunk`, `eq_encodedGrad_of_hasFDerivAt_additiveLoss`.
- Convergence: `fineHeterogeneity`, `coarseHeterogeneity`,
  `sum_norm_encodedGrad_sq_div_coarseWeight`, `loss_gdStep_codedCompressedGrad_le`,
  `avg_norm_fullGrad_sq_le_coarseHeterogeneity`, `coarseHeterogeneity_le_fineHeterogeneity`,
  `avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound`, `avg_norm_fullGrad_sq_le_of_empiricalLoss`,
  `avg_norm_fullGrad_sq_le_of_additiveLoss`.
- Cor 4.8 & witness: `isDetContractiveCompressor_topKApply`,
  `avg_norm_fullGrad_sq_le_bcgc`, `avg_norm_fullGrad_sq_le_frc`, `avg_norm_fullGrad_sq_le_frcPerm`,
  `avg_norm_fullGrad_sq_le_topKApply_bcgc`, `avg_norm_fullGrad_sq_le_topKApply_frc`,
  `exists_bcgc_heterogeneous_topK_witness`. Errata: None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2610_20087

/-! ### Coded Compressed Update and Remark 4.1 -/

section CodedCompressedUpdate

variable {E : Type*}

/-- Coded compressed gradient update
$\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) = \sum_{i \in I} a_i
\mathcal{C}(\widehat{\mathbf{g}}_i)$. -/
def codedCompressedGrad [AddCommMonoid E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (I : Finset (Fin n)) (a : Fin n → ℝ) : E :=
  ∑ i ∈ I, a i • C (encodedGrad B g i)

theorem codedCompressedGrad_def [AddCommMonoid E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (I : Finset (Fin n)) (a : Fin n → ℝ) :
    codedCompressedGrad C B g I a = ∑ i ∈ I, a i • C (encodedGrad B g i) := by rfl

/-- When $\mathrm{supp}(\mathbf{a}) \subseteq I$, `codedCompressedGrad` sums over `suppVec a`. -/
theorem codedCompressedGrad_eq_sum_suppVec [AddCommMonoid E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) {I : Finset (Fin n)} {a : Fin n → ℝ}
    (ha : suppVec a ⊆ I) :
    codedCompressedGrad C B g I a = ∑ i ∈ suppVec a, a i • C (encodedGrad B g i) := by
  rw [codedCompressedGrad_def]; refine (Finset.sum_subset ha fun i _ hi ↦ ?_).symm
  rw [notMem_suppVec_iff] at hi; simp [hi]

/-- For $\mathcal{C} = \mathrm{id}$, `codedCompressedGrad` coincides with `decodedGrad`. -/
@[simp, grind =]
theorem codedCompressedGrad_id [AddCommMonoid E] [Module ℝ E] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (I : Finset (Fin n)) (a : Fin n → ℝ) :
    codedCompressedGrad id B g I a = decodedGrad B g I a := by
  rw [codedCompressedGrad_def, decodedGrad_def]; rfl

/-- Remark 4.1: Linear compressors commute with gradient decoding. -/
theorem codedCompressedGrad_of_linearMap [AddCommMonoid E] [Module ℝ E] {n k : ℕ}
    (C : E →ₗ[ℝ] E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)}
    {a : Fin n → ℝ} (ha : IsDecodingVector B I a) :
    codedCompressedGrad C B g I a = C (fullGrad g) := by
  rw [codedCompressedGrad_def]
  have h1 : (∑ i ∈ I, a i • C (encodedGrad B g i)) = ∑ i ∈ I, C (a i • encodedGrad B g i) :=
    Finset.sum_congr rfl fun i _ ↦ (C.map_smul (a i) (encodedGrad B g i)).symm
  rw [h1, ← map_sum, ← decodedGrad_def, decodedGrad_eq_fullGrad g ha]

end CodedCompressedUpdate

/-! ### Proposition 4.2 and Corollary 4.3 -/

section CompressionErrorBounds

variable {E : Type*}

/-- Per-worker compression error
$\boldsymbol{\varepsilon}_i = \mathcal{C}(\widehat{\mathbf{g}}_i) - \widehat{\mathbf{g}}_i$. -/
def compressionError [AddCommGroup E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (i : Fin n) : E :=
  C (encodedGrad B g i) - encodedGrad B g i

theorem compressionError_def [AddCommGroup E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (i : Fin n) :
    compressionError C B g i = C (encodedGrad B g i) - encodedGrad B g i := by rfl

@[simp, grind =]
theorem encodedGrad_add_compressionError [AddCommGroup E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (i : Fin n) :
    encodedGrad B g i + compressionError C B g i = C (encodedGrad B g i) := by
  rw [compressionError_def]; exact add_sub_cancel _ _

private lemma fold_max_zero_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    0 ≤ S.fold max 0 f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma le_fold_max_zero {ι : Type*} {S : Finset ι} {f : ι → ℝ} {i : ι} (hi : i ∈ S) :
    f i ≤ S.fold max 0 f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hi
  | @insert x s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

private lemma fold_max_zero_le {ι : Type*} {S : Finset ι} {f : ι → ℝ} {M : ℝ} (h0 : 0 ≤ M)
    (h : ∀ i ∈ S, f i ≤ M) : S.fold max 0 f ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | @insert x s _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (h x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The $\ell_\infty$ norm $\|\mathbf{a}\|_\infty = \max_{i \in [n]} |a_i|$ of
$\mathbf{a} \in \mathbb{R}^n$. -/
def lInfNormVec {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max 0 (fun i ↦ |a i|)

theorem lInfNormVec_def {n : ℕ} (a : Fin n → ℝ) :
    lInfNormVec a = (Finset.univ : Finset (Fin n)).fold max 0 (fun i ↦ |a i|) := by rfl

theorem lInfNormVec_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ lInfNormVec a := fold_max_zero_nonneg _ _

theorem abs_le_lInfNormVec {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : |a i| ≤ lInfNormVec a :=
  le_fold_max_zero (f := fun j ↦ |a j|) (Finset.mem_univ i)

theorem lInfNormVec_le {n : ℕ} {a : Fin n → ℝ} {M : ℝ} (h0 : 0 ≤ M)
    (h : ∀ i : Fin n, |a i| ≤ M) : lInfNormVec a ≤ M := fold_max_zero_le h0 fun i _ ↦ h i

/-- The $\ell_1$ norm $\|\mathbf{a}\|_1 = \sum_{i \in \mathrm{supp}(\mathbf{a})} |a_i|$ of
$\mathbf{a} \in \mathbb{R}^n$. -/
noncomputable def l1NormVec {n : ℕ} (a : Fin n → ℝ) : ℝ := ∑ i ∈ suppVec a, |a i|

theorem l1NormVec_def {n : ℕ} (a : Fin n → ℝ) : l1NormVec a = ∑ i ∈ suppVec a, |a i| := by rfl

theorem l1NormVec_eq_sum_univ {n : ℕ} (a : Fin n → ℝ) : l1NormVec a = ∑ i : Fin n, |a i| := by
  rw [l1NormVec_def]; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [notMem_suppVec_iff] at hi; simp [hi]

theorem l1NormVec_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ l1NormVec a :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Maximum norm $\max_{i \in S} \|v_i\|$ of $v : [n] \to E$ over $S \subseteq [n]$. -/
def maxNormOn [SeminormedAddCommGroup E] {n : ℕ} (S : Finset (Fin n)) (v : Fin n → E) : ℝ :=
  S.fold max 0 (fun i ↦ ‖v i‖)

theorem maxNormOn_def [SeminormedAddCommGroup E] {n : ℕ} (S : Finset (Fin n)) (v : Fin n → E) :
    maxNormOn S v = S.fold max 0 (fun i ↦ ‖v i‖) := by rfl

theorem maxNormOn_nonneg [SeminormedAddCommGroup E] {n : ℕ} (S : Finset (Fin n)) (v : Fin n → E) :
    0 ≤ maxNormOn S v := fold_max_zero_nonneg _ _

theorem norm_le_maxNormOn [SeminormedAddCommGroup E] {n : ℕ} {S : Finset (Fin n)} (v : Fin n → E)
    {i : Fin n} (hi : i ∈ S) : ‖v i‖ ≤ maxNormOn S v :=
  le_fold_max_zero (f := fun j ↦ ‖v j‖) hi

/-- Proposition 4.2 (`\label{prop:diff}`, exact error decomposition):
$\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g} =
\sum_{i \in I} a_i \boldsymbol{\varepsilon}_i$. -/
theorem codedCompressedGrad_sub_fullGrad [AddCommGroup E] [Module ℝ E] {n k : ℕ} (C : E → E)
    {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)} {a : Fin n → ℝ}
    (ha : IsDecodingVector B I a) :
    codedCompressedGrad C B g I a - fullGrad g = ∑ i ∈ I, a i • compressionError C B g i := by
  rw [← decodedGrad_eq_fullGrad g ha, codedCompressedGrad_def, decodedGrad_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [compressionError_def, smul_sub]

/-- Proposition 4.2 (`\label{prop:diff}`, support error decomposition):
$\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g} =
\sum_{i \in \mathrm{supp}(\mathbf{a})} a_i \boldsymbol{\varepsilon}_i$. -/
theorem codedCompressedGrad_sub_fullGrad_eq_sum_suppVec [AddCommGroup E] [Module ℝ E] {n k : ℕ}
    (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)} {a : Fin n → ℝ}
    (ha : IsDecodingVector B I a) :
    codedCompressedGrad C B g I a - fullGrad g =
      ∑ i ∈ suppVec a, a i • compressionError C B g i := by
  rw [codedCompressedGrad_sub_fullGrad C g ha]
  refine (Finset.sum_subset ha.suppVec_subset fun i _ hi ↦ ?_).symm
  rw [notMem_suppVec_iff] at hi; simp [hi]

/-- Triangle-inequality bound from Proposition 4.2. -/
theorem norm_codedCompressedGrad_sub_fullGrad_le_sum [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)}
    {a : Fin n → ℝ} (ha : IsDecodingVector B I a) :
    ‖codedCompressedGrad C B g I a - fullGrad g‖ ≤
      ∑ i ∈ suppVec a, |a i| * ‖compressionError C B g i‖ := by
  rw [codedCompressedGrad_sub_fullGrad_eq_sum_suppVec C g ha]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- Proposition 4.2 (`\label{prop:diff}`, $\ell_\infty$ bound):
$\|\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g}\| \le
\|\mathbf{a}\|_\infty \sum_{i \in \mathrm{supp}(\mathbf{a})} \|\boldsymbol{\varepsilon}_i\|$. -/
theorem norm_codedCompressedGrad_sub_fullGrad_le_lInf [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)}
    {a : Fin n → ℝ} (ha : IsDecodingVector B I a) :
    ‖codedCompressedGrad C B g I a - fullGrad g‖ ≤
      lInfNormVec a * ∑ i ∈ suppVec a, ‖compressionError C B g i‖ := by
  refine (norm_codedCompressedGrad_sub_fullGrad_le_sum C g ha).trans ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (abs_le_lInfNormVec a i)
    (norm_nonneg _)

/-- Proposition 4.2 (`\label{prop:diff}`, $\ell_1$ bound):
$\|\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g}\| \le
\|\mathbf{a}\|_1 \max_{i \in \mathrm{supp}(\mathbf{a})} \|\boldsymbol{\varepsilon}_i\|$. -/
theorem norm_codedCompressedGrad_sub_fullGrad_le_l1 [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)}
    {a : Fin n → ℝ} (ha : IsDecodingVector B I a) :
    ‖codedCompressedGrad C B g I a - fullGrad g‖ ≤
      l1NormVec a * maxNormOn (suppVec a) (compressionError C B g) := by
  refine (norm_codedCompressedGrad_sub_fullGrad_le_sum C g ha).trans ?_
  rw [l1NormVec_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (norm_le_maxNormOn _ hi) (abs_nonneg _)

/-- Proposition 4.2: Combined $\ell_\infty$/$\ell_1$ upper bound on
$\|\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g}\|$. -/
theorem norm_codedCompressedGrad_sub_fullGrad_le_min [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {I : Finset (Fin n)}
    {a : Fin n → ℝ} (ha : IsDecodingVector B I a) :
    ‖codedCompressedGrad C B g I a - fullGrad g‖ ≤
      min (lInfNormVec a * ∑ i ∈ suppVec a, ‖compressionError C B g i‖)
        (l1NormVec a * maxNormOn (suppVec a) (compressionError C B g)) :=
  le_min (norm_codedCompressedGrad_sub_fullGrad_le_lInf C g ha)
    (norm_codedCompressedGrad_sub_fullGrad_le_l1 C g ha)

/-- Corollary 4.3 (`\label{cor:binary-bound}`, decoding vector): If $R \subseteq I$ and
$\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times k}$, then $\mathbf{1}_R$ decodes on $I$. -/
theorem isDecodingVector_indicatorVec_of_sum_eq_onesVec {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {R I : Finset (Fin n)} (hRI : R ⊆ I) (hSum : ∑ i ∈ R, B i = onesVec k) :
    IsDecodingVector B I (indicatorVec R) := by
  rw [isDecodingVector_iff, suppVec_indicatorVec, indicatorVec_vecMul]; exact ⟨hRI, hSum⟩

/-- Corollary 4.3: Decoding with
$\mathbf{1}_R$ ($R \subseteq I$) yields
$\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) = \sum_{i \in R} \mathcal{C}(\widehat{\mathbf{g}}_i)$. -/
theorem codedCompressedGrad_indicatorVec [AddCommMonoid E] [Module ℝ E] {n k : ℕ} (C : E → E)
    (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) {R I : Finset (Fin n)} (hRI : R ⊆ I) :
    codedCompressedGrad C B g I (indicatorVec R) = ∑ i ∈ R, C (encodedGrad B g i) := by
  rw [codedCompressedGrad_eq_sum_suppVec C B g (by simpa using hRI), suppVec_indicatorVec]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- For any subset $R \subseteq [n]$, $\|\mathbf{1}_R\|_\infty \le 1$. -/
theorem lInfNormVec_indicatorVec_le_one {n : ℕ} (R : Finset (Fin n)) :
    lInfNormVec (indicatorVec R) ≤ 1 :=
  lInfNormVec_le zero_le_one fun i ↦ by by_cases hi : i ∈ R <;> simp [hi]

/-- For any subset $R \subseteq [n]$, $\|\mathbf{1}_R\|_1 = |R|$. -/
@[simp, grind =]
theorem l1NormVec_indicatorVec {n : ℕ} (R : Finset (Fin n)) :
    l1NormVec (indicatorVec R) = (#R : ℝ) := by
  rw [l1NormVec_def, suppVec_indicatorVec]
  have h : ∀ i ∈ R, |indicatorVec R i| = 1 := fun i hi ↦ by simp [hi]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Corollary 4.3 (`\label{cor:binary-bound}`, exact error identity):
$\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g} =
\sum_{i \in R} \boldsymbol{\varepsilon}_i$. -/
theorem codedCompressedGrad_indicatorVec_sub_fullGrad [AddCommGroup E] [Module ℝ E] {n k : ℕ}
    (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {R I : Finset (Fin n)}
    (hRI : R ⊆ I) (hSum : ∑ i ∈ R, B i = onesVec k) :
    codedCompressedGrad C B g I (indicatorVec R) - fullGrad g =
      ∑ i ∈ R, compressionError C B g i := by
  rw [codedCompressedGrad_sub_fullGrad_eq_sum_suppVec C g
    (isDecodingVector_indicatorVec_of_sum_eq_onesVec hRI hSum), suppVec_indicatorVec]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Corollary 4.3 (`\label{cor:binary-bound}`, first error bound):
$\|\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g}\| \le
\sum_{i \in R} \|\boldsymbol{\varepsilon}_i\|$. -/
theorem norm_codedCompressedGrad_indicatorVec_sub_fullGrad_le [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n k : ℕ} (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E)
    {R I : Finset (Fin n)} (hRI : R ⊆ I) (hSum : ∑ i ∈ R, B i = onesVec k) :
    ‖codedCompressedGrad C B g I (indicatorVec R) - fullGrad g‖ ≤
      ∑ i ∈ R, ‖compressionError C B g i‖ := by
  rw [codedCompressedGrad_indicatorVec_sub_fullGrad C g hRI hSum]
  exact norm_sum_le R (compressionError C B g)

/-- Corollary 4.3 (`\label{cor:binary-bound}`, second inequality):
$\sum_{i \in R} \|\boldsymbol{\varepsilon}_i\| \le
|R| \max_{i \in R} \|\boldsymbol{\varepsilon}_i\|$. -/
theorem sum_norm_compressionError_le_card_mul_maxNormOn [SeminormedAddCommGroup E] [Module ℝ E]
    {n k : ℕ} (C : E → E) (B : Matrix (Fin n) (Fin k) ℝ) (g : Fin k → E) (R : Finset (Fin n)) :
    ∑ i ∈ R, ‖compressionError C B g i‖ ≤ (#R : ℝ) * maxNormOn R (compressionError C B g) :=
  (Finset.sum_le_sum fun _ hi ↦ norm_le_maxNormOn _ hi).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Corollary 4.3 (`\label{cor:binary-bound}`, worst-case bound):
$\|\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) - \mathbf{g}\| \le
|R| \max_{i \in R} \|\boldsymbol{\varepsilon}_i\|$. -/
theorem norm_codedCompressedGrad_indicatorVec_sub_fullGrad_le_card_mul_maxNormOn
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ} (C : E → E)
    {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {R I : Finset (Fin n)} (hRI : R ⊆ I)
    (hSum : ∑ i ∈ R, B i = onesVec k) :
    ‖codedCompressedGrad C B g I (indicatorVec R) - fullGrad g‖ ≤
      (#R : ℝ) * maxNormOn R (compressionError C B g) :=
  (norm_codedCompressedGrad_indicatorVec_sub_fullGrad_le C g hRI hSum).trans
    (sum_norm_compressionError_le_card_mul_maxNormOn C B g R)

end CompressionErrorBounds

/-! ### Proposition 4.4 and Additive Loss Grounding -/

section CoarserPartition

variable {α β E : Type*}

/-- Every row $\mathbf{b}_i$ of a binary matrix $\mathbf{B}$ equals
$\mathbf{1}_{\mathrm{supp}(\mathbf{b}_i)}$. -/
theorem IsBinaryMatrix.row_eq_indicatorVec_suppVec {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) (i : Fin m) : B i = indicatorVec (suppVec (B i)) := by
  ext j; by_cases hj : j ∈ suppVec (B i)
  · simp [hj, hB.eq_one_of_mem_suppVec hj]
  · rw [notMem_suppVec_iff] at hj; simp [hj]

/-- For $\mathbf{B} \in \{0, 1\}^{n \times k}$,
$\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times k}$ iff the supports
$(\mathrm{supp}(\mathbf{b}_i))_{i \in R}$ are pairwise disjoint and cover $[k]$. -/
theorem IsBinaryMatrix.sum_eq_onesVec_iff_pairwiseDisjoint_and_biUnion {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) (R : Finset (Fin n)) :
    ∑ i ∈ R, B i = onesVec k ↔
      (R : Set (Fin n)).PairwiseDisjoint (fun i ↦ suppVec (B i)) ∧
        R.biUnion (fun i ↦ suppVec (B i)) = Finset.univ := by
  have hEq : ∑ i ∈ R, B i = ∑ i ∈ R, indicatorVec (suppVec (B i)) :=
    Finset.sum_congr rfl fun i _ ↦ hB.row_eq_indicatorVec_suppVec i
  rw [hEq, sum_indicatorVec_eq_onesVec_iff_pairwiseDisjoint_and_biUnion]

theorem IsBinaryMatrix.pairwiseDisjoint_suppVec_of_sum_eq_onesVec {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) {R : Finset (Fin n)}
    (hSum : ∑ i ∈ R, B i = onesVec k) :
    (R : Set (Fin n)).PairwiseDisjoint (fun i ↦ suppVec (B i)) :=
  ((hB.sum_eq_onesVec_iff_pairwiseDisjoint_and_biUnion R).mp hSum).1

theorem IsBinaryMatrix.biUnion_suppVec_eq_univ_of_sum_eq_onesVec {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) {R : Finset (Fin n)}
    (hSum : ∑ i ∈ R, B i = onesVec k) :
    R.biUnion (fun i ↦ suppVec (B i)) = Finset.univ :=
  ((hB.sum_eq_onesVec_iff_pairwiseDisjoint_and_biUnion R).mp hSum).2

/-- Coarse dataset chunk $\bar{\mathcal{D}}_i = \bigcup_{j \in S_i} \mathcal{D}_j$. -/
noncomputable def coarseChunk [DecidableEq α] {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (D : Fin k → Finset α) (i : Fin n) : Finset α := (suppVec (B i)).biUnion D

theorem coarseChunk_def [DecidableEq α] {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (D : Fin k → Finset α) (i : Fin n) : coarseChunk B D i = (suppVec (B i)).biUnion D := by rfl

/-- Proposition 4.4 (`\label{prop:coarsening}`, pairwise disjointness): The coarse chunks
$(\bar{\mathcal{D}}_i)_{i \in R}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_coarseChunk [DecidableEq α] {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    (hB : IsBinaryMatrix B) {R : Finset (Fin n)} (hSum : ∑ i ∈ R, B i = onesVec k)
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) :
    (R : Set (Fin n)).PairwiseDisjoint (coarseChunk B D) := by
  have hS := hB.pairwiseDisjoint_suppVec_of_sum_eq_onesVec hSum
  intro i₁ hi₁ i₂ hi₂ hne
  rw [Function.onFun, coarseChunk_def, coarseChunk_def, Finset.disjoint_biUnion_left]
  intro j₁ hj₁; rw [Finset.disjoint_biUnion_right]; intro j₂ hj₂
  exact hD (Set.mem_univ j₁) (Set.mem_univ j₂)
    fun hEq ↦ Finset.disjoint_left.mp (hS hi₁ hi₂ hne) hj₁ (hEq ▸ hj₂)

/-- Proposition 4.4 (`\label{prop:coarsening}`, covering): The coarse chunks
$(\bar{\mathcal{D}}_i)_{i \in R}$ cover $\mathcal{D} = \bigcup_{j \in [k]} \mathcal{D}_j$. -/
theorem biUnion_coarseChunk_eq_biUnion_univ [DecidableEq α] {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) {R : Finset (Fin n)}
    (hSum : ∑ i ∈ R, B i = onesVec k) (D : Fin k → Finset α) :
    R.biUnion (coarseChunk B D) = Finset.univ.biUnion D := by
  have hU := hB.biUnion_suppVec_eq_univ_of_sum_eq_onesVec hSum
  ext x; simp only [coarseChunk_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, _, j, _, hxj⟩ ↦ ⟨j, hxj⟩, fun ⟨j, hxj⟩ ↦ ?_⟩
  rcases Finset.mem_biUnion.mp (hU.symm ▸ Finset.mem_univ j) with ⟨i, hiR, hji⟩
  exact ⟨i, hiR, j, hji, hxj⟩

/-- Proposition 4.4 (`\label{prop:coarsening}`, coarse partition
$\mathcal{D} = \bigsqcup_{i \in R} \bar{\mathcal{D}}_i$): $(\bar{\mathcal{D}}_i)_{i \in R}$
partitions $\mathcal{D}$. -/
theorem isFinsetPartition_coarseChunk [DecidableEq α] {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    (hB : IsBinaryMatrix B) {R : Finset (Fin n)} (hSum : ∑ i ∈ R, B i = onesVec k)
    (hRows : ∀ i ∈ R, (suppVec (B i)).Nonempty) {D : Fin k → Finset α}
    (hD_nonempty : ∀ j : Fin k, (D j).Nonempty)
    (hD_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint D) :
    IsFinsetPartition (Finset.univ.biUnion D) R (coarseChunk B D) := by
  rw [isFinsetPartition_iff]
  refine ⟨fun i hi ↦ ?_, pairwiseDisjoint_coarseChunk hB hSum hD_disj,
    biUnion_coarseChunk_eq_biUnion_univ hB hSum D⟩
  obtain ⟨j, hj⟩ := hRows i hi; obtain ⟨x, hx⟩ := hD_nonempty j
  exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩

/-- In Proposition 4.4,
$\widehat{\mathbf{g}}_i = \nabla L(\bar{\mathcal{D}}_i, \boldsymbol{\beta})$. -/
theorem encodedGrad_partialGrad_eq_partialGrad_coarseChunk [DecidableEq α] [AddCommMonoid E]
    [Module ℝ E] {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    (gSample : α → β → E) {D : Fin k → Finset α}
    (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) (θ : β) (i : Fin n) :
    encodedGrad B (fun j ↦ partialGrad gSample (D j) θ) i =
      partialGrad gSample (coarseChunk B D i) θ := by
  rw [encodedGrad_of_isBinaryMatrix hB, coarseChunk_def]; simp_rw [partialGrad_def]
  exact (Finset.sum_biUnion (hD.subset (Set.subset_univ _))).symm

/-- Proposition 4.4: Decoding with
$\mathbf{1}_R$ yields $\mathcal{C}_I^{\mathrm{cod}}(\mathbf{g}) =
\sum_{i \in R} \mathcal{C}(\nabla L(\bar{\mathcal{D}}_i, \boldsymbol{\beta}))$. -/
theorem codedCompressedGrad_indicatorVec_eq_sum_coarseChunk [DecidableEq α] [AddCommMonoid E]
    [Module ℝ E] {n k : ℕ} (C : E → E) {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    (gSample : α → β → E) {D : Fin k → Finset α}
    (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) (θ : β) {R I : Finset (Fin n)}
    (hRI : R ⊆ I) :
    codedCompressedGrad C B (fun j ↦ partialGrad gSample (D j) θ) I (indicatorVec R) =
      ∑ i ∈ R, C (partialGrad gSample (coarseChunk B D i) θ) := by
  rw [codedCompressedGrad_indicatorVec C B _ hRI]
  exact Finset.sum_congr rfl fun i _ ↦
    by rw [encodedGrad_partialGrad_eq_partialGrad_coarseChunk hB gSample hD θ i]

/-- Fine chunk data weight $w_j = |\mathcal{D}_j| / |\mathcal{D}|$. -/
noncomputable def chunkWeight {α : Type*} [DecidableEq α] {k : ℕ} (D : Fin k → Finset α)
    (j : Fin k) : ℝ :=
  (#(D j) : ℝ) / (#(Finset.univ.biUnion D) : ℝ)

theorem chunkWeight_def {α : Type*} [DecidableEq α] {k : ℕ} (D : Fin k → Finset α) (j : Fin k) :
    chunkWeight D j = (#(D j) : ℝ) / (#(Finset.univ.biUnion D) : ℝ) := by rfl

/-- When every fine chunk $\mathcal{D}_j$ is nonempty, every weight $w_j$ is strictly positive. -/
theorem chunkWeight_pos {α : Type*} [DecidableEq α] {k : ℕ} {D : Fin k → Finset α}
    (hNonempty : ∀ j : Fin k, (D j).Nonempty) (j : Fin k) : 0 < chunkWeight D j := by
  obtain ⟨x, hx⟩ := hNonempty j
  have hj_pos : (0 : ℝ) < #(D j) := Nat.cast_pos.mpr (hNonempty j).card_pos
  have hu_pos : (0 : ℝ) < #(Finset.univ.biUnion D) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨x, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩⟩)
  rw [chunkWeight_def]; exact div_pos hj_pos hu_pos

/-- When $k > 0$ and $(\mathcal{D}_j)_{j \in [k]}$ are nonempty and pairwise disjoint, the
chunk weights sum to $1$. -/
theorem sum_chunkWeight_eq_one {α : Type*} [DecidableEq α] {k : ℕ} (hk : 0 < k)
    {D : Fin k → Finset α} (hNonempty : ∀ j : Fin k, (D j).Nonempty)
    (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) : ∑ j : Fin k, chunkWeight D j = 1 := by
  let j₀ : Fin k := ⟨0, hk⟩; obtain ⟨x₀, hx₀⟩ := hNonempty j₀
  have hu_pos : (0 : ℝ) < #(Finset.univ.biUnion D) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨x₀, Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hx₀⟩⟩)
  have hcard : ∑ j : Fin k, (#(D j) : ℝ) = (#(Finset.univ.biUnion D) : ℝ) := by
    rw [← Nat.cast_sum, Finset.card_biUnion (by simpa using hD)]
  simp_rw [chunkWeight_def, ← Finset.sum_div, hcard]; exact div_self hu_pos.ne'

/-- Coarse partition weight $\bar{w}_i = \sum_{j \in S_i} w_j$. -/
noncomputable def coarseWeight {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (w : Fin k → ℝ)
    (i : Fin n) : ℝ := ∑ j ∈ suppVec (B i), w j

theorem coarseWeight_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (w : Fin k → ℝ) (i : Fin n) :
    coarseWeight B w i = ∑ j ∈ suppVec (B i), w j := by rfl

/-- When $(\mathcal{D}_j)_{j \in [k]}$ are pairwise disjoint,
$\bar{w}_i = |\bar{\mathcal{D}}_i| / |\mathcal{D}|$. -/
theorem coarseWeight_chunkWeight {α : Type*} [DecidableEq α] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) {D : Fin k → Finset α}
    (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) (i : Fin n) :
    coarseWeight B (chunkWeight D) i =
      (#(coarseChunk B D i) : ℝ) / (#(Finset.univ.biUnion D) : ℝ) := by
  rw [coarseWeight_def]; simp_rw [chunkWeight_def, ← Finset.sum_div, ← Nat.cast_sum]
  rw [← Finset.card_biUnion (hD.subset (Set.subset_univ _)), coarseChunk_def]

/-- Fréchet derivative of the coarse empirical loss $L(\bar{\mathcal{D}}_i, \cdot)$ equals
`innerSL ℝ` of the encoded gradient $\widehat{\mathbf{g}}_i$. -/
theorem partialGrad_coarseChunk_hasFDerivAt [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    {φ : α → E → ℝ} {gradSample : α → E → E} {D : Fin k → Finset α}
    (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D) {β : E} {i : Fin n}
    (hDiff : ∀ x ∈ coarseChunk B D i, HasFDerivAt (φ x) (innerSL ℝ (gradSample x β)) β) :
    HasFDerivAt (empiricalLoss φ (coarseChunk B D i))
      (innerSL ℝ (encodedGrad B (fun j ↦ partialGrad gradSample (D j) β) i)) β := by
  rw [encodedGrad_partialGrad_eq_partialGrad_coarseChunk hB gradSample hD β i]
  exact hasFDerivAt_empiricalLoss hDiff

private lemma eq_of_innerSL_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (h : (innerSL ℝ u : E →L[ℝ] ℝ) = innerSL ℝ v) : u = v := by
  have h0 : ⟪u, u - v⟫ = ⟪v, u - v⟫ := by
    simpa using congrArg (fun f : E →L[ℝ] ℝ ↦ f (u - v)) h
  have hsq : ‖u - v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h0, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma additiveLoss_empty [DecidableEq α] {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ x, L (A₁ ∪ A₂) x = L A₁ x + L A₂ x) (x : E) :
    L ∅ x = 0 := by
  have h := hAdd ∅ ∅ (Finset.disjoint_empty_left ∅) x; rw [Finset.empty_union] at h; linarith

private lemma hasFDerivAt_additiveLoss_biUnion_subset [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ x, L (A₁ ∪ A₂) x = L A₁ x + L A₂ x)
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D)
    {g : Fin k → E} {β : E} (S : Finset (Fin k))
    (hDiff : ∀ j ∈ S, HasFDerivAt (L (D j)) (innerSL ℝ (g j)) β) :
    HasFDerivAt (L (S.biUnion D)) (innerSL ℝ (∑ j ∈ S, g j)) β := by
  induction S using Finset.induction_on with
  | empty =>
    have hfun : L ((∅ : Finset (Fin k)).biUnion D) = fun _ ↦ (0 : ℝ) := by
      ext x; rw [Finset.biUnion_empty, additiveLoss_empty hAdd x]
    rw [hfun, Finset.sum_empty, map_zero]; exact hasFDerivAt_const (0 : ℝ) β
  | @insert a s has ih =>
    have hdisj : Disjoint (D a) (s.biUnion D) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ hD (Set.mem_univ a) (Set.mem_univ j) (fun hEq ↦ has (hEq ▸ hj))
    have hfun : L ((insert a s).biUnion D) = fun x ↦ L (D a) x + L (s.biUnion D) x := by
      ext x; rw [Finset.biUnion_insert, hAdd _ _ hdisj x]
    rw [hfun, Finset.sum_insert has, map_add]
    exact (hDiff a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hDiff j (Finset.mem_insert_of_mem hj))

/-- Under Assumption 4.6(1), for any additive set loss $L$, the Fréchet derivative of
$L(\bar{\mathcal{D}}_i, \cdot)$ is `innerSL ℝ` of the encoded gradient $\widehat{\mathbf{g}}_i$. -/
theorem hasFDerivAt_additiveLoss_coarseChunk [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ x, L (A₁ ∪ A₂) x = L A₁ x + L A₂ x)
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D)
    {g : E → Fin k → E} {β : E} (i : Fin n)
    (hDiff : ∀ j ∈ suppVec (B i), HasFDerivAt (L (D j)) (innerSL ℝ (g β j)) β) :
    HasFDerivAt (L (coarseChunk B D i)) (innerSL ℝ (encodedGrad B (g β) i)) β := by
  rw [coarseChunk_def, encodedGrad_of_isBinaryMatrix hB]
  exact hasFDerivAt_additiveLoss_biUnion_subset hAdd hD (suppVec (B i)) hDiff

/-- Under Assumption 4.6(1), for any additive set loss $L$, the Fréchet derivative of
$L(\mathcal{D}, \cdot)$ is `innerSL ℝ` of the full gradient $\mathbf{g} = \sum_j \mathbf{g}_j$. -/
theorem hasFDerivAt_additiveLoss_biUnion [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ x, L (A₁ ∪ A₂) x = L A₁ x + L A₂ x)
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D)
    {g : E → Fin k → E} {β : E}
    (hDiff : ∀ j : Fin k, HasFDerivAt (L (D j)) (innerSL ℝ (g β j)) β) :
    HasFDerivAt (L (Finset.univ.biUnion D)) (innerSL ℝ (fullGrad (g β))) β := by
  rw [fullGrad_def]
  exact hasFDerivAt_additiveLoss_biUnion_subset hAdd hD Finset.univ fun j _ ↦ hDiff j

/-- Uniqueness of coarse-chunk gradients under Assumption 4.6(1): any gradient `G_i` for
$L(\bar{\mathcal{D}}_i, \cdot)$ at $\boldsymbol{\beta}$ equals $\widehat{\mathbf{g}}_i$. -/
theorem eq_encodedGrad_of_hasFDerivAt_additiveLoss [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ x, L (A₁ ∪ A₂) x = L A₁ x + L A₂ x)
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D)
    {g : E → Fin k → E} {β G_i : E} {i : Fin n}
    (hDiff : ∀ j ∈ suppVec (B i), HasFDerivAt (L (D j)) (innerSL ℝ (g β j)) β)
    (hGi : HasFDerivAt (L (coarseChunk B D i)) (innerSL ℝ G_i) β) :
    G_i = encodedGrad B (g β) i :=
  eq_of_innerSL_eq (hGi.unique (hasFDerivAt_additiveLoss_coarseChunk hB hAdd hD i hDiff))

/-- Uniqueness of the full gradient under Assumption 4.6(1): any gradient `G_full` for
$L(\mathcal{D}, \cdot)$ at $\boldsymbol{\beta}$ equals $\mathbf{g} = \sum_j \mathbf{g}_j$. -/
theorem eq_fullGrad_of_hasFDerivAt_additiveLoss [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ x, L (A₁ ∪ A₂) x = L A₁ x + L A₂ x)
    {D : Fin k → Finset α} (hD : (Set.univ : Set (Fin k)).PairwiseDisjoint D)
    {g : E → Fin k → E} {β G_full : E}
    (hDiff : ∀ j : Fin k, HasFDerivAt (L (D j)) (innerSL ℝ (g β j)) β)
    (hG : HasFDerivAt (L (Finset.univ.biUnion D)) (innerSL ℝ G_full) β) :
    G_full = fullGrad (g β) :=
  eq_of_innerSL_eq (hG.unique (hasFDerivAt_additiveLoss_biUnion hAdd hD hDiff))

end CoarserPartition

/-! ### Heterogeneity, Assumption 4.6, and Proposition 4.7 -/

section CoarsePartitionConvergence

variable {E : Type*}

/-- If $S_i = \mathrm{supp}(\mathbf{b}_i)$ is nonempty and $w_j > 0$, then $\bar{w}_i > 0$. -/
theorem coarseWeight_pos {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} {w : Fin k → ℝ}
    (hw : ∀ j : Fin k, 0 < w j) {i : Fin n} (hi : (suppVec (B i)).Nonempty) :
    0 < coarseWeight B w i := Finset.sum_pos (fun j _ ↦ hw j) hi

/-- When $\mathbf{B} \in \{0, 1\}^{n \times k}$ and
$\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times k}$, $\sum_{i \in R} \bar{w}_i = \sum_j w_j$. -/
theorem sum_coarseWeight_eq_sum {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    (w : Fin k → ℝ) {R : Finset (Fin n)} (hSum : ∑ i ∈ R, B i = onesVec k) :
    ∑ i ∈ R, coarseWeight B w i = ∑ j : Fin k, w j := by
  simp_rw [coarseWeight_def]
  rw [← Finset.sum_biUnion (hB.pairwiseDisjoint_suppVec_of_sum_eq_onesVec hSum),
    hB.biUnion_suppVec_eq_univ_of_sum_eq_onesVec hSum]

/-- When $\mathbf{B} \in \{0, 1\}^{n \times k}$,
$\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times k}$, and $\sum_j w_j = 1$,
$\sum_{i \in R} \bar{w}_i = 1$. -/
theorem sum_coarseWeight_eq_one {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B)
    {w : Fin k → ℝ} (hw_sum : ∑ j : Fin k, w j = 1) {R : Finset (Fin n)}
    (hSum : ∑ i ∈ R, B i = onesVec k) : ∑ i ∈ R, coarseWeight B w i = 1 := by
  rw [sum_coarseWeight_eq_sum hB w hSum, hw_sum]

/-- Fine-partition gradient heterogeneity
$\zeta^2(\boldsymbol{\beta}) = \sum_{j \in [n]} \|\mathbf{g}_j - w_j \mathbf{g}\|^2 / w_j$. -/
noncomputable def fineHeterogeneity [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ} (w : Fin n → ℝ)
    (g : Fin n → E) : ℝ := ∑ j : Fin n, ‖g j - w j • fullGrad g‖ ^ 2 / w j

theorem fineHeterogeneity_def [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ} (w : Fin n → ℝ)
    (g : Fin n → E) : fineHeterogeneity w g = ∑ j : Fin n, ‖g j - w j • fullGrad g‖ ^ 2 / w j := by
  rfl

theorem fineHeterogeneity_nonneg [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j : Fin n, 0 < w j) (g : Fin n → E) : 0 ≤ fineHeterogeneity w g :=
  Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hw j).le

/-- Coarse-partition gradient heterogeneity $\bar{\zeta}_R^2(\boldsymbol{\beta}) =
\sum_{i \in R} \|\widehat{\mathbf{g}}_i - \bar{w}_i \mathbf{g}\|^2 / \bar{w}_i$. -/
noncomputable def coarseHeterogeneity [SeminormedAddCommGroup E] [Module ℝ E] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) (w : Fin k → ℝ) (g : Fin k → E) (R : Finset (Fin n)) : ℝ :=
  ∑ i ∈ R, ‖encodedGrad B g i - coarseWeight B w i • fullGrad g‖ ^ 2 / coarseWeight B w i

theorem coarseHeterogeneity_def [SeminormedAddCommGroup E] [Module ℝ E] {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℝ) (w : Fin k → ℝ) (g : Fin k → E) (R : Finset (Fin n)) :
    coarseHeterogeneity B w g R =
      ∑ i ∈ R, ‖encodedGrad B g i - coarseWeight B w i • fullGrad g‖ ^ 2 / coarseWeight B w i := by
  rfl

theorem coarseHeterogeneity_nonneg [SeminormedAddCommGroup E] [Module ℝ E] {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} {w : Fin k → ℝ} (hw : ∀ j : Fin k, 0 < w j) (g : Fin k → E)
    {R : Finset (Fin n)} (hRows : ∀ i ∈ R, (suppVec (B i)).Nonempty) :
    0 ≤ coarseHeterogeneity B w g R :=
  Finset.sum_nonneg fun i hi ↦ div_nonneg (sq_nonneg _) (coarseWeight_pos hw (hRows i hi)).le

/-- When $w_j > 0$, $\zeta^2(\boldsymbol{\beta}) = 0$ iff $\mathbf{g}_j = w_j \mathbf{g}$ for all
$j \in [n]$. -/
theorem fineHeterogeneity_eq_zero_iff [NormedAddCommGroup E] [Module ℝ E] {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j : Fin n, 0 < w j) (g : Fin n → E) :
    fineHeterogeneity w g = 0 ↔ ∀ j : Fin n, g j = w j • fullGrad g := by
  rw [fineHeterogeneity_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ div_nonneg (sq_nonneg _) (hw j).le)]
  refine forall_congr' fun j ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, div_eq_zero_iff, or_iff_left (hw j).ne',
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- When $\mathbf{B} = I_n$,
$\bar{\zeta}_{[n]}^2(\boldsymbol{\beta}) = \zeta^2(\boldsymbol{\beta})$. -/
theorem coarseHeterogeneity_one_univ [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (w : Fin n → ℝ) (g : Fin n → E) :
    coarseHeterogeneity (1 : Matrix (Fin n) (Fin n) ℝ) w g Finset.univ =
      fineHeterogeneity w g := by
  rw [coarseHeterogeneity_def, fineHeterogeneity_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsupp : suppVec ((1 : Matrix (Fin n) (Fin n) ℝ) i) = {i} := by
    ext j; simp [Matrix.one_apply, eq_comm]
  have hcw : coarseWeight (1 : Matrix (Fin n) (Fin n) ℝ) w i = w i := by
    rw [coarseWeight_def, hsupp, Finset.sum_singleton]
  have heg : encodedGrad (1 : Matrix (Fin n) (Fin n) ℝ) g i = g i := by
    rw [encodedGrad_eq_sum_suppVec, hsupp, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
  rw [hcw, heg]

/-- When $\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times k}$,
$\sum_{i \in R} \widehat{\mathbf{g}}_i = \mathbf{g}$. -/
theorem sum_encodedGrad_eq_fullGrad_of_sum_eq_onesVec [AddCommMonoid E] [Module ℝ E] {n k : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (g : Fin k → E) {R : Finset (Fin n)}
    (hSum : ∑ i ∈ R, B i = onesVec k) : ∑ i ∈ R, encodedGrad B g i = fullGrad g := by
  have hDec := isDecodingVector_indicatorVec_of_sum_eq_onesVec Finset.Subset.rfl hSum
  rw [← decodedGrad_indicatorVec_of_subset B g Finset.Subset.rfl, decodedGrad_eq_fullGrad g hDec]

/-- Titu's lemma / Sedrakyan's inequality: for positive weights $p_i > 0$ on $S$,
$(\sum_{i \in S} a_i)^2 \le (\sum_{i \in S} p_i) \sum_{i \in S} a_i^2 / p_i$. -/
theorem sq_sum_le_sum_mul_sum_div {ι : Type*} (S : Finset ι) (a p : ι → ℝ)
    (hp : ∀ i ∈ S, 0 < p i) : (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, a i ^ 2 / p i := by
  by_cases hS : S.Nonempty
  · set A := ∑ i ∈ S, a i; set P := ∑ i ∈ S, p i; have hP : 0 < P := Finset.sum_pos hp hS
    have hnonneg : 0 ≤ ∑ i ∈ S, p i * (a i / p i - A / P) ^ 2 :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp i hi).le (sq_nonneg _)
    have hterm : ∀ i ∈ S, p i * (a i / p i - A / P) ^ 2 =
        a i ^ 2 / p i - 2 * (A / P) * a i + (A / P) ^ 2 * p i := fun i hi ↦ by
      have hpi : p i ≠ 0 := (hp i hi).ne'; field_simp; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hnonneg
    have hmul : 0 ≤ P * (∑ i ∈ S, a i ^ 2 / p i - 2 * (A / P) * A + (A / P) ^ 2 * P) :=
      mul_nonneg hP.le hnonneg
    have hring : P * (∑ i ∈ S, a i ^ 2 / p i - 2 * (A / P) * A + (A / P) ^ 2 * P) =
        P * (∑ i ∈ S, a i ^ 2 / p i) - A ^ 2 := by
      have hPne : P ≠ 0 := hP.ne'; field_simp; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Weighted Cauchy-Schwarz / Jensen inequality for vector norms. -/
theorem norm_sum_sq_le_sum_mul_sum_div [SeminormedAddCommGroup E] {ι : Type*} (S : Finset ι)
    (v : ι → E) (p : ι → ℝ) (hp : ∀ i ∈ S, 0 < p i) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, ‖v i‖ ^ 2 / p i :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2).trans
    (sq_sum_le_sum_mul_sum_div S (fun i ↦ ‖v i‖) p hp)

/-- Equation `\eqref{eq:decomp}` in the proof of Proposition 4.7:
$\sum_{i \in R} \|\widehat{\mathbf{g}}_i\|^2 / \bar{w}_i =
\|\mathbf{g}\|^2 + \bar{\zeta}_R^2(\boldsymbol{\beta})$. -/
theorem sum_norm_encodedGrad_sq_div_coarseWeight [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) {w : Fin k → ℝ}
    (hw_pos : ∀ j : Fin k, 0 < w j) (hw_sum : ∑ j : Fin k, w j = 1) (g : Fin k → E)
    {R : Finset (Fin n)} (hSum : ∑ i ∈ R, B i = onesVec k)
    (hRows : ∀ i ∈ R, (suppVec (B i)).Nonempty) :
    ∑ i ∈ R, ‖encodedGrad B g i‖ ^ 2 / coarseWeight B w i =
      ‖fullGrad g‖ ^ 2 + coarseHeterogeneity B w g R := by
  set u : Fin n → E := fun i ↦ encodedGrad B g i - coarseWeight B w i • fullGrad g
  have hcw_sum : ∑ i ∈ R, coarseWeight B w i = 1 := sum_coarseWeight_eq_one hB hw_sum hSum
  have heg_sum : ∑ i ∈ R, encodedGrad B g i = fullGrad g :=
    sum_encodedGrad_eq_fullGrad_of_sum_eq_onesVec g hSum
  have hu_sum : ∑ i ∈ R, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, heg_sum, ← Finset.sum_smul, hcw_sum, one_smul, sub_self]
  have hterm : ∀ i ∈ R, ‖encodedGrad B g i‖ ^ 2 / coarseWeight B w i =
      coarseWeight B w i * ‖fullGrad g‖ ^ 2 + 2 * ⟪fullGrad g, u i⟫ +
        ‖u i‖ ^ 2 / coarseWeight B w i := fun i hi ↦ by
    have hwi_pos : 0 < coarseWeight B w i := coarseWeight_pos hw_pos (hRows i hi)
    have hwi_ne : coarseWeight B w i ≠ 0 := hwi_pos.ne'
    have hdecomp : encodedGrad B g i = coarseWeight B w i • fullGrad g + u i := by simp [u]
    have hsq := norm_add_sq_real (coarseWeight B w i • fullGrad g) (u i)
    rw [← hdecomp, norm_smul, Real.norm_of_nonneg hwi_pos.le, mul_pow,
      real_inner_smul_left] at hsq; rw [hsq]; field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hcw_sum, one_mul, ← Finset.mul_sum, ← inner_sum, hu_sum, inner_zero_right,
    mul_zero, add_zero, coarseHeterogeneity_def]

/-- Eq. `\eqref{eq:comp-err}`: quadratic compression error bound. -/
theorem norm_codedCompressedGrad_indicatorVec_sub_fullGrad_sq_le [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n k : ℕ} {δ : ℝ} {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {B : Matrix (Fin n) (Fin k) ℝ}
    (hB : IsBinaryMatrix B) {w : Fin k → ℝ} (hw_pos : ∀ j : Fin k, 0 < w j)
    (hw_sum : ∑ j : Fin k, w j = 1) (g : Fin k → E) {R I : Finset (Fin n)} (hRI : R ⊆ I)
    (hSum : ∑ i ∈ R, B i = onesVec k) (hRows : ∀ i ∈ R, (suppVec (B i)).Nonempty) :
    ‖codedCompressedGrad C B g I (indicatorVec R) - fullGrad g‖ ^ 2 ≤
      (1 - δ) * (‖fullGrad g‖ ^ 2 + coarseHeterogeneity B w g R) := by
  rw [codedCompressedGrad_indicatorVec_sub_fullGrad C g hRI hSum]
  have hcw_pos : ∀ i ∈ R, 0 < coarseWeight B w i := fun i hi ↦ coarseWeight_pos hw_pos (hRows i hi)
  have hcw_sum : ∑ i ∈ R, coarseWeight B w i = 1 := sum_coarseWeight_eq_one hB hw_sum hSum
  calc
    ‖∑ i ∈ R, compressionError C B g i‖ ^ 2
      ≤ (∑ i ∈ R, coarseWeight B w i) *
          ∑ i ∈ R, ‖compressionError C B g i‖ ^ 2 / coarseWeight B w i :=
        norm_sum_sq_le_sum_mul_sum_div R (compressionError C B g) (coarseWeight B w) hcw_pos
    _ = ∑ i ∈ R, ‖compressionError C B g i‖ ^ 2 / coarseWeight B w i := by rw [hcw_sum, one_mul]
    _ ≤ ∑ i ∈ R, ((1 - δ) * ‖encodedGrad B g i‖ ^ 2) / coarseWeight B w i :=
        Finset.sum_le_sum fun i hi ↦
          div_le_div_of_nonneg_right (hC.apply (encodedGrad B g i)) (hcw_pos i hi).le
    _ = (1 - δ) * ∑ i ∈ R, ‖encodedGrad B g i‖ ^ 2 / coarseWeight B w i := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum]
    _ = (1 - δ) * (‖fullGrad g‖ ^ 2 + coarseHeterogeneity B w g R) := by
        rw [sum_norm_encodedGrad_sq_div_coarseWeight hB hw_pos hw_sum g hSum hRows]

/-- Eq. `\eqref{eq:one-step}`: one-step descent with $\mathbf{1}_R$. -/
theorem loss_gdStep_codedCompressedGrad_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin k → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β))) {δ : ℝ} {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_nonneg : 0 ≤ γ)
    (hγρ : γ ≤ 1 / ρ) {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) {w : Fin k → ℝ}
    (hw_pos : ∀ j : Fin k, 0 < w j) (hw_sum : ∑ j : Fin k, w j = 1) {R I : Finset (Fin n)}
    (hRI : R ⊆ I) (hSum : ∑ i ∈ R, B i = onesVec k) (hRows : ∀ i ∈ R, (suppVec (B i)).Nonempty)
    (β : E) :
    L (β - γ • codedCompressedGrad C B (g β) I (indicatorVec R)) ≤
      L β - (γ * δ / 2) * ‖fullGrad (g β)‖ ^ 2 +
        (γ * (1 - δ) / 2) * coarseHeterogeneity B w (g β) R := by
  set c := codedCompressedGrad C B (g β) I (indicatorVec R); set gFull := fullGrad (g β)
  have hγρ_mul : γ * ρ ≤ 1 := (le_div_iff₀ hρ).mp hγρ
  have hdesc := hSmooth.apply_le_add_inner_add_div_norm_sq β (β - γ • c)
  have hdiff : (β - γ • c) - β = -(γ • c) := sub_sub_cancel_left β (γ • c)
  rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hγ_nonneg, mul_pow] at hdesc
  change L (β - γ • c) ≤ L β + -(γ * ⟪gFull, c⟫) + ρ / 2 * (γ ^ 2 * ‖c‖ ^ 2) at hdesc
  have hquad_le : (ρ / 2) * (γ ^ 2 * ‖c‖ ^ 2) ≤ (γ / 2) * ‖c‖ ^ 2 := by
    have hcoef : (ρ / 2) * γ ^ 2 ≤ γ / 2 := by nlinarith
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖c‖)
  have hnorm_sub : ‖c - gFull‖ ^ 2 = ‖c‖ ^ 2 - 2 * ⟪gFull, c⟫ + ‖gFull‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hγ_norm : (γ / 2) * ‖c - gFull‖ ^ 2 =
      (γ / 2) * ‖c‖ ^ 2 - γ * ⟪gFull, c⟫ + (γ / 2) * ‖gFull‖ ^ 2 := by rw [hnorm_sub]; ring
  have herr := norm_codedCompressedGrad_indicatorVec_sub_fullGrad_sq_le
    hC hB hw_pos hw_sum (g β) hRI hSum hRows
  change ‖c - gFull‖ ^ 2 ≤ (1 - δ) * (‖gFull‖ ^ 2 + coarseHeterogeneity B w (g β) R) at herr
  have hstep1 : L (β - γ • c) ≤ L β - (γ / 2) * (‖gFull‖ ^ 2 - ‖c - gFull‖ ^ 2) := by linarith
  have hstep2 : (γ / 2) * ‖c - gFull‖ ^ 2 ≤
      (γ / 2) * ((1 - δ) * (‖gFull‖ ^ 2 + coarseHeterogeneity B w (g β) R)) :=
    mul_le_mul_of_nonneg_left herr (by linarith)
  linarith

private lemma avg_sq_le_of_one_step_descent {L : E → ℝ} {LStar γ δ' : ℝ} (δ : ℝ) (hγ : 0 < γ)
    (hδ' : 0 < δ') {T : ℕ} (hT : 0 < T) (β : ℕ → E) (hLStar : LStar ≤ L (β T)) (A Z : ℕ → ℝ)
    (hStep : ∀ t < T, L (β (t + 1)) ≤ L (β t) - (γ * δ' / 2) * A t + (γ * (1 - δ) / 2) * Z t) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, A t ≤
      2 * (L (β 0) - LStar) / (δ' * γ * (T : ℝ)) +
        ((1 - δ) / (δ' * (T : ℝ))) * ∑ t ∈ Finset.range T, Z t := by
  have hsum_step : ∑ t ∈ Finset.range T, ((γ * δ' / 2) * A t) ≤
      (L (β 0) - L (β T)) + ∑ t ∈ Finset.range T, ((γ * (1 - δ) / 2) * Z t) := by
    have htele : ∑ t ∈ Finset.range T, (L (β t) - L (β (t + 1))) = L (β 0) - L (β T) :=
      Finset.sum_range_sub' (fun t ↦ L (β t)) T
    have hle : ∑ t ∈ Finset.range T, ((γ * δ' / 2) * A t) ≤
        ∑ t ∈ Finset.range T, ((L (β t) - L (β (t + 1))) + (γ * (1 - δ) / 2) * Z t) :=
      Finset.sum_le_sum fun t ht ↦ by linarith [hStep t (Finset.mem_range.mp ht)]
    rwa [Finset.sum_add_distrib, htele] at hle
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_step
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdenom_pos : 0 < δ' * γ * (T : ℝ) := mul_pos (mul_pos hδ' hγ) hT_pos
  have hbound : ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, A t) * (δ' * γ * (T : ℝ)) ≤
      2 * (L (β 0) - LStar) + γ * (1 - δ) * ∑ t ∈ Finset.range T, Z t := by
    have hcancel : ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, A t) * (δ' * γ * (T : ℝ)) =
        2 * ((γ * δ' / 2) * ∑ t ∈ Finset.range T, A t) := by
      have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'; field_simp
    linarith
  rw [← le_div_iff₀ hdenom_pos] at hbound; refine hbound.trans_eq ?_
  have hγ_ne : γ ≠ 0 := hγ.ne'; have hδ'_ne : δ' ≠ 0 := hδ'.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'; field_simp

/-- Proposition 4.7(1): Average squared gradient bound in terms of the
coarse-partition heterogeneity $\bar{\zeta}_{R_t}^2(\boldsymbol{\beta}_t)$. -/
theorem avg_norm_fullGrad_sq_le_coarseHeterogeneity [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} {ρ LStar : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin k → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : E, LStar ≤ L β) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {B : Matrix (Fin n) (Fin k) ℝ} (hB : IsBinaryMatrix B) {w : Fin k → ℝ}
    (hw_pos : ∀ j : Fin k, 0 < w j) (hw_sum : ∑ j : Fin k, w j = 1) {T : ℕ} (hT : 0 < T)
    (β : ℕ → E) (I R : ℕ → Finset (Fin n)) (hRI : ∀ t < T, R t ⊆ I t)
    (hSum : ∀ t < T, ∑ i ∈ R t, B i = onesVec k)
    (hRows : ∀ t < T, ∀ i ∈ R t, (suppVec (B i)).Nonempty) (hIter : ∀ t < T, β (t + 1) =
      β t - γ • codedCompressedGrad C B (g (β t)) (I t) (indicatorVec (R t))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / (δ * γ * (T : ℝ)) + ((1 - δ) / (δ * (T : ℝ))) *
        ∑ t ∈ Finset.range T, coarseHeterogeneity B w (g (β t)) (R t) := by
  refine avg_sq_le_of_one_step_descent δ hγ_pos hδ.1 hT β (hLStar (β T))
    (fun t ↦ ‖fullGrad (g (β t))‖ ^ 2) (fun t ↦ coarseHeterogeneity B w (g (β t)) (R t))
    fun t ht ↦ ?_
  rw [hIter t ht]
  exact loss_gdStep_codedCompressedGrad_le hρ hSmooth hC hγ_pos.le hγρ hB hw_pos hw_sum
    (hRI t ht) (hSum t ht) (hRows t ht) (β t)

/-- Coarse-to-fine heterogeneity inequality from Proposition 4.7(2):
$\bar{\zeta}_R^2(\boldsymbol{\beta}) \le \zeta^2(\boldsymbol{\beta})$. -/
theorem coarseHeterogeneity_le_fineHeterogeneity [SeminormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsBinaryMatrix B) {w : Fin n → ℝ}
    (hw_pos : ∀ j : Fin n, 0 < w j) (g : Fin n → E) {R : Finset (Fin n)}
    (hSum : ∑ i ∈ R, B i = onesVec n) (hRows : ∀ i ∈ R, (suppVec (B i)).Nonempty) :
    coarseHeterogeneity B w g R ≤ fineHeterogeneity w g := by
  have hterm : ∀ i ∈ R,
      ‖encodedGrad B g i - coarseWeight B w i • fullGrad g‖ ^ 2 / coarseWeight B w i ≤
        ∑ j ∈ suppVec (B i), ‖g j - w j • fullGrad g‖ ^ 2 / w j := fun i hi ↦ by
    have hcw_pos : 0 < coarseWeight B w i := coarseWeight_pos hw_pos (hRows i hi)
    have hdiff : encodedGrad B g i - coarseWeight B w i • fullGrad g =
        ∑ j ∈ suppVec (B i), (g j - w j • fullGrad g) := by
      rw [encodedGrad_of_isBinaryMatrix hB, coarseWeight_def, Finset.sum_sub_distrib,
        Finset.sum_smul]
    rw [hdiff, div_le_iff₀ hcw_pos, mul_comm]
    exact norm_sum_sq_le_sum_mul_sum_div (suppVec (B i))
      (fun j ↦ g j - w j • fullGrad g) w (fun j _ ↦ hw_pos j)
  calc
    coarseHeterogeneity B w g R
      ≤ ∑ i ∈ R, ∑ j ∈ suppVec (B i), ‖g j - w j • fullGrad g‖ ^ 2 / w j :=
        Finset.sum_le_sum hterm
    _ = fineHeterogeneity w g := by
        rw [← Finset.sum_biUnion (hB.pairwiseDisjoint_suppVec_of_sum_eq_onesVec hSum),
          hB.biUnion_suppVec_eq_univ_of_sum_eq_onesVec hSum, fineHeterogeneity_def]

/-- Proposition 4.7(2): Under Assumption 4.6
with $\delta_M = 1 - (1 - \delta)(1 + M) > 0$, average squared gradient convergence bound. -/
theorem avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {ρ LStar : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin n → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : E, LStar ≤ L β) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsBinaryMatrix B) {w : Fin n → ℝ}
    (hw_pos : ∀ j : Fin n, 0 < w j) (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ}
    (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → E) (I R : ℕ → Finset (Fin n)) (hRI : ∀ t < T, R t ⊆ I t)
    (hSum : ∀ t < T, ∑ i ∈ R t, B i = onesVec n)
    (hRows : ∀ t < T, ∀ i ∈ R t, (suppVec (B i)).Nonempty) (hIter : ∀ t < T, β (t + 1) =
      β t - γ • codedCompressedGrad C B (g (β t)) (I t) (indicatorVec (R t))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 := by
  set δM := 1 - (1 - δ) * (1 + M); have hδM_pos : 0 < δM := sub_pos.mpr hδM
  have hle := avg_sq_le_of_one_step_descent δ hγ_pos hδM_pos hT β (hLStar (β T))
    (fun t ↦ ‖fullGrad (g (β t))‖ ^ 2) (fun _ ↦ ζStar ^ 2) fun t ht ↦ ?_
  · refine hle.trans_eq ?_; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    have hδM_ne : δM ≠ 0 := hδM_pos.ne'; field_simp
  · have hstep := loss_gdStep_codedCompressedGrad_le hρ hSmooth hC hγ_pos.le hγρ hB hw_pos hw_sum
      (hRI t ht) (hSum t ht) (hRows t ht) (β t)
    have hcoarse_le : coarseHeterogeneity B w (g (β t)) (R t) ≤
        ζStar ^ 2 + M * ‖fullGrad (g (β t))‖ ^ 2 :=
      (coarseHeterogeneity_le_fineHeterogeneity hB hw_pos (g (β t))
        (hSum t ht) (hRows t ht)).trans (hFine (β t))
    have hmul : (γ * (1 - δ) / 2) * coarseHeterogeneity B w (g (β t)) (R t) ≤
        (γ * (1 - δ) / 2) * (ζStar ^ 2 + M * ‖fullGrad (g (β t))‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcoarse_le
        (div_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hδ.2)) zero_le_two)
    rw [hIter t ht]; dsimp only [δM]; linarith

/-- End-to-end dataset-loss formulation of Proposition 4.7(2) for
`empiricalLoss φ (Finset.univ.biUnion D)` with weights `chunkWeight D` and `partialGrad`. -/
theorem avg_norm_fullGrad_sq_le_of_empiricalLoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n) {ρ LStar : ℝ} (hρ : 0 < ρ)
    {φ : α → E → ℝ} {gradSample : α → E → E} {D : Fin n → Finset α}
    (hD_nonempty : ∀ j : Fin n, (D j).Nonempty)
    (hD_disj : (Set.univ : Set (Fin n)).PairwiseDisjoint D)
    (hSmooth : TauCeti.HasLipschitzGrad ρ (empiricalLoss φ (Finset.univ.biUnion D))
      (fun β ↦ partialGrad gradSample (Finset.univ.biUnion D) β))
    (hLStar : ∀ β : E, LStar ≤ empiricalLoss φ (Finset.univ.biUnion D) β)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsBinaryMatrix B) {ζStar M : ℝ}
    (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity (chunkWeight D) (fun j ↦ partialGrad gradSample (D j) β) ≤
        ζStar ^ 2 + M * ‖partialGrad gradSample (Finset.univ.biUnion D) β‖ ^ 2)
    {T : ℕ} (hT : 0 < T) (β : ℕ → E) (I R : ℕ → Finset (Fin n)) (hRI : ∀ t < T, R t ⊆ I t)
    (hSum : ∀ t < T, ∑ i ∈ R t, B i = onesVec n)
    (hRows : ∀ t < T, ∀ i ∈ R t, (suppVec (B i)).Nonempty) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad C B (fun j ↦ partialGrad gradSample (D j) (β t)) (I t)
        (indicatorVec (R t))) :
    (1 / (T : ℝ)) *
        ∑ t ∈ Finset.range T, ‖partialGrad gradSample (Finset.univ.biUnion D) (β t)‖ ^ 2 ≤
      2 * (empiricalLoss φ (Finset.univ.biUnion D) (β 0) - LStar) /
          ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 := by
  have hg_eq : ∀ β : E, fullGrad (fun j ↦ partialGrad gradSample (D j) β) =
      partialGrad gradSample (Finset.univ.biUnion D) β :=
    fun β ↦ fullGrad_partialGrad_eq_partialGrad_biUnion gradSample D hD_disj β
  have hSmooth' : TauCeti.HasLipschitzGrad ρ (empiricalLoss φ (Finset.univ.biUnion D))
      (fun β ↦ fullGrad (fun j ↦ partialGrad gradSample (D j) β)) := by rwa [funext hg_eq]
  have hFine' : ∀ β : E,
      fineHeterogeneity (chunkWeight D) (fun j ↦ partialGrad gradSample (D j) β) ≤
        ζStar ^ 2 + M * ‖fullGrad (fun j ↦ partialGrad gradSample (D j) β)‖ ^ 2 :=
    fun β ↦ by simpa only [hg_eq β] using hFine β
  simpa only [hg_eq] using avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth' hLStar
    hδ hC hγ_pos hγρ hB (fun j ↦ chunkWeight_pos hD_nonempty j)
    (sum_chunkWeight_eq_one hn hD_nonempty hD_disj) hδM hFine' hT β I R hRI hSum hRows hIter

/-- End-to-end Proposition 4.7(2) for an additive set loss `L`
satisfying Assumption 4.6(1)–(4). -/
theorem avg_norm_fullGrad_sq_le_of_additiveLoss [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n) {ρ LStar : ℝ} (hρ : 0 < ρ)
    {L : Finset α → E → ℝ}
    (hAdd : ∀ A₁ A₂, Disjoint A₁ A₂ → ∀ β, L (A₁ ∪ A₂) β = L A₁ β + L A₂ β)
    {D : Fin n → Finset α} (hD_nonempty : ∀ j : Fin n, (D j).Nonempty)
    (hD_disj : (Set.univ : Set (Fin n)).PairwiseDisjoint D) {gChunk : E → Fin n → E}
    {gFull : E → E}
    (hDiffChunk : ∀ j : Fin n, ∀ β : E, HasFDerivAt (L (D j)) (innerSL ℝ (gChunk β j)) β)
    (hSmooth : TauCeti.HasLipschitzGrad ρ (L (Finset.univ.biUnion D)) gFull)
    (hLStar : ∀ β : E, LStar ≤ L (Finset.univ.biUnion D) β) {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E} (hC : Optimization.IsDetContractiveCompressor C δ)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγρ : γ ≤ 1 / ρ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsBinaryMatrix B) {ζStar M : ℝ} (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity (chunkWeight D) (gChunk β) ≤ ζStar ^ 2 + M * ‖gFull β‖ ^ 2)
    {T : ℕ} (hT : 0 < T) (β : ℕ → E) (I R : ℕ → Finset (Fin n)) (hRI : ∀ t < T, R t ⊆ I t)
    (hSum : ∀ t < T, ∑ i ∈ R t, B i = onesVec n)
    (hRows : ∀ t < T, ∀ i ∈ R t, (suppVec (B i)).Nonempty) (hIter : ∀ t < T, β (t + 1) =
      β t - γ • codedCompressedGrad C B (gChunk (β t)) (I t) (indicatorVec (R t))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖gFull (β t)‖ ^ 2 ≤
      2 * (L (Finset.univ.biUnion D) (β 0) - LStar) /
          ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 := by
  have hg_eq : ∀ β : E, gFull β = fullGrad (gChunk β) := fun β ↦
    eq_fullGrad_of_hasFDerivAt_additiveLoss hAdd hD_disj (fun j ↦ hDiffChunk j β)
      (hSmooth.hasFDerivAt β)
  have hSmooth' : TauCeti.HasLipschitzGrad ρ (L (Finset.univ.biUnion D))
      (fun β ↦ fullGrad (gChunk β)) := by rwa [← funext hg_eq]
  have hFine' : ∀ β : E, fineHeterogeneity (chunkWeight D) (gChunk β) ≤
      ζStar ^ 2 + M * ‖fullGrad (gChunk β)‖ ^ 2 := fun β ↦ by simpa only [← hg_eq β] using hFine β
  simpa only [← hg_eq] using avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth' hLStar
    hδ hC hγ_pos hγρ hB (fun j ↦ chunkWeight_pos hD_nonempty j)
    (sum_chunkWeight_eq_one hn hD_nonempty hD_disj) hδM hFine' hT β I R hRI hSum hRows hIter

end CoarsePartitionConvergence

/-! ### Corollary 4.8 — BCGC, FRC, and Top-$\kappa$ -/

section Corollary48AndTopK

variable {E : Type*}

/-- For $(s + 1) \mid n$ with $s < n$, every row of $\mathbf{B}_{\mathrm{FRC}}$ is nonzero. -/
theorem suppVec_frcMatrix_row_nonempty {n s : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n) (i : Fin n) :
    (suppVec (frcMatrix n s i)).Nonempty := by
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hℓ_pos : 0 < n / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hl_lt : (i.1 % (n / (s + 1))) * (s + 1) < n := by
    have hmul := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt i.1 hℓ_pos) (Nat.succ_pos s)
    rwa [hℓ_mul] at hmul
  refine ⟨⟨(i.1 % (n / (s + 1))) * (s + 1), hl_lt⟩, ?_⟩
  rw [mem_suppVec_iff, frcMatrix_apply, Nat.mul_div_cancel _ (Nat.succ_pos s)]; simp

/-- Every row of $\mathbf{B}'_{\mathrm{FRC}}$ is nonzero. -/
theorem suppVec_frcPermMatrix_row_nonempty {n s : ℕ} (i : Fin n) :
    (suppVec (frcPermMatrix n s i)).Nonempty :=
  ⟨i, by simp [mem_suppVec_iff, frcPermMatrix_apply]⟩

/-- At most $s$ stragglers ($|I| \ge n - s$) leave some BCGC class $K_j \subseteq I$. -/
theorem exists_bcgcClass_subset_of_card_ge {n s : ℕ} {I : Finset (Fin n)} (hI : n - s ≤ #I) :
    ∃ j : Fin (s + 1), bcgcClass n s j ⊆ I :=
  exists_subset_of_pairwiseDisjoint_of_card_ge (pairwiseDisjoint_bcgcClass n s) hI

/-- At most $s$ stragglers ($|I| \ge n - s$) leave some FRC worker block in $I$. -/
theorem exists_frcClassBlock_subset_of_card_ge {n s : ℕ} {I : Finset (Fin n)} (hI : n - s ≤ #I) :
    ∃ j : Fin (s + 1), frcClassBlock n s j ⊆ I :=
  exists_subset_of_pairwiseDisjoint_of_card_ge (pairwiseDisjoint_frcClassBlock n s) hI

/-- Corollary 4.8(1) (`\label{cor:topk}`, BCGC): Convergence bound for BCGC (`bcgcMatrix n s`). -/
theorem avg_norm_fullGrad_sq_le_bcgc [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n s : ℕ}
    (hs : s < n) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin n → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : E, LStar ≤ L β) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ} (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → E) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, bcgcClass n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad C (bcgcMatrix n s) (g (β t)) (I t) (indicatorVec (bcgcClass n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 :=
  avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth hLStar hδ hC hγ_pos hγρ
    (isBinaryMatrix_bcgcMatrix n s) hw_pos hw_sum hδM hFine hT β I (fun t ↦ bcgcClass n s (j t))
    hClass (fun t _ ↦ sum_bcgcClass_bcgcMatrix_eq_onesVec hs (j t))
    (fun _ _ i _ ↦ (suppVec_bcgcMatrix_row n s i).symm ▸ bcgcSupport_nonempty n s i) hIter

/-- Corollary 4.8(1) (`\label{cor:topk}`, FRC): Convergence bound for FRC (`frcMatrix n s`). -/
theorem avg_norm_fullGrad_sq_le_frc [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n s : ℕ}
    (hdvd : (s + 1) ∣ n) (hs : s < n) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin n → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : E, LStar ≤ L β) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ} (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → E) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, frcClassBlock n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad C (frcMatrix n s) (g (β t)) (I t)
        (indicatorVec (frcClassBlock n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 :=
  avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth hLStar hδ hC hγ_pos hγρ
    (isBinaryMatrix_frcMatrix n s) hw_pos hw_sum hδM hFine hT β I (fun t ↦ frcClassBlock n s (j t))
    hClass (fun t _ ↦ sum_frcClassBlock_frcMatrix_eq_onesVec hdvd (j t))
    (fun _ _ i _ ↦ suppVec_frcMatrix_row_nonempty hdvd hs i) hIter

/-- Corollary 4.8(1) (`\label{cor:topk}`, block-diagonal FRC): Bound for `frcPermMatrix n s`. -/
theorem avg_norm_fullGrad_sq_le_frcPerm [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n s : ℕ}
    (hdvd : (s + 1) ∣ n) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : E → ℝ} {g : E → Fin n → E}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : E, LStar ≤ L β) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {C : E → E}
    (hC : Optimization.IsDetContractiveCompressor C δ) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ} (hδM : (1 - δ) * (1 + M) < 1) (hFine : ∀ β : E,
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → E) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, bcgcClass n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad C (frcPermMatrix n s) (g (β t)) (I t)
        (indicatorVec (bcgcClass n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (1 - δ) * (1 + M)) * γ * (T : ℝ)) +
        ((1 - δ) / (1 - (1 - δ) * (1 + M))) * ζStar ^ 2 :=
  avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth hLStar hδ hC hγ_pos hγρ
    (isBinaryMatrix_frcPermMatrix n s) hw_pos hw_sum hδM hFine hT β I (fun t ↦ bcgcClass n s (j t))
    hClass (fun t _ ↦ sum_bcgcClass_frcPermMatrix_eq_onesVec hdvd (j t))
    (fun _ _ i _ ↦ suppVec_frcPermMatrix_row_nonempty i) hIter

/-- Corollary 4.8(2): For $1 \le \kappa \le d$,
`Optimization.topKApply (Fin d) κ` is a $(\kappa / d)$-contractive deterministic compressor. -/
theorem isDetContractiveCompressor_topKApply {d κ : ℕ} (hκ1 : 1 ≤ κ) (hκd : κ ≤ d) :
    Optimization.IsDetContractiveCompressor (Optimization.topKApply (Fin d) κ)
      ((κ : ℝ) / (d : ℝ)) := fun u ↦ by
  simpa only [Fintype.card_fin] using Optimization.norm_topKApply_sub_sq_le_div
    (by simpa using hκ1.trans hκd) (by simpa using hκd) u

private lemma avg_norm_fullGrad_sq_le_topKApply_of_binaryMatrix {n d κ : ℕ} (hκ1 : 1 ≤ κ)
    (hκd : κ ≤ d) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : EuclideanSpace ℝ (Fin d), LStar ≤ L β) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsBinaryMatrix B) {w : Fin n → ℝ}
    (hw_pos : ∀ j : Fin n, 0 < w j) (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ}
    (hδM : ((d : ℝ) - (κ : ℝ)) * (1 + M) < (d : ℝ)) (hFine : ∀ β : EuclideanSpace ℝ (Fin d),
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → EuclideanSpace ℝ (Fin d)) (I R : ℕ → Finset (Fin n)) (hRI : ∀ t < T, R t ⊆ I t)
    (hSum : ∀ t < T, ∑ i ∈ R t, B i = onesVec n)
    (hRows : ∀ t < T, ∀ i ∈ R t, (suppVec (B i)).Nonempty) (hIter : ∀ t < T, β (t + 1) =
      β t - γ • codedCompressedGrad (Optimization.topKApply (Fin d) κ) B (g (β t)) (I t)
        (indicatorVec (R t))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)) * γ * (T : ℝ)) +
        (((d : ℝ) - (κ : ℝ)) / ((d : ℝ) * (1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)))) *
          ζStar ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hκ1.trans hκd))
  have h1sub : 1 - (κ : ℝ) / (d : ℝ) = ((d : ℝ) - (κ : ℝ)) / (d : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
  have hδM' : (1 - (κ : ℝ) / (d : ℝ)) * (1 + M) < 1 := by
    rw [h1sub, div_mul_eq_mul_div, div_lt_one hd_pos]; exact hδM
  have hδ_mem : ((κ : ℝ) / (d : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa [Optimization.topKRatio_def] using
      Optimization.topKRatio_mem_Ioc (ι := Fin d) hκ1 (by simpa using hκd)
  refine (avg_norm_fullGrad_sq_le_of_fineHeterogeneity_bound hρ hSmooth hLStar hδ_mem
    (isDetContractiveCompressor_topKApply hκ1 hκd) hγ_pos hγρ hB hw_pos hw_sum hδM' hFine hT
    β I R hRI hSum hRows hIter).trans_eq ?_
  rw [h1sub, div_div]

/-- Corollary 4.8(2) (`\label{cor:topk}`, BCGC): Convergence bound for BCGC with `topKApply`. -/
theorem avg_norm_fullGrad_sq_le_topKApply_bcgc {n s d κ : ℕ} (hs : s < n) (hκ1 : 1 ≤ κ)
    (hκd : κ ≤ d) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : EuclideanSpace ℝ (Fin d), LStar ≤ L β) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ}
    (hδM : ((d : ℝ) - (κ : ℝ)) * (1 + M) < (d : ℝ)) (hFine : ∀ β : EuclideanSpace ℝ (Fin d),
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → EuclideanSpace ℝ (Fin d)) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, bcgcClass n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad (Optimization.topKApply (Fin d) κ) (bcgcMatrix n s) (g (β t)) (I t)
        (indicatorVec (bcgcClass n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)) * γ * (T : ℝ)) +
        (((d : ℝ) - (κ : ℝ)) / ((d : ℝ) * (1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)))) *
          ζStar ^ 2 :=
  avg_norm_fullGrad_sq_le_topKApply_of_binaryMatrix hκ1 hκd hρ hSmooth hLStar hγ_pos hγρ
    (isBinaryMatrix_bcgcMatrix n s) hw_pos hw_sum hδM hFine hT β I (fun t ↦ bcgcClass n s (j t))
    hClass (fun t _ ↦ sum_bcgcClass_bcgcMatrix_eq_onesVec hs (j t))
    (fun _ _ i _ ↦ (suppVec_bcgcMatrix_row n s i).symm ▸ bcgcSupport_nonempty n s i) hIter

/-- Corollary 4.8(2) (`\label{cor:topk}`, FRC): Convergence bound for FRC with `topKApply`. -/
theorem avg_norm_fullGrad_sq_le_topKApply_frc {n s d κ : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n)
    (hκ1 : 1 ≤ κ) (hκd : κ ≤ d) {ρ LStar : ℝ} (hρ : 0 < ρ) {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)}
    (hSmooth : TauCeti.HasLipschitzGrad ρ L (fun β ↦ fullGrad (g β)))
    (hLStar : ∀ β : EuclideanSpace ℝ (Fin d), LStar ≤ L β) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγρ : γ ≤ 1 / ρ) {w : Fin n → ℝ} (hw_pos : ∀ j : Fin n, 0 < w j)
    (hw_sum : ∑ j : Fin n, w j = 1) {ζStar M : ℝ}
    (hδM : ((d : ℝ) - (κ : ℝ)) * (1 + M) < (d : ℝ)) (hFine : ∀ β : EuclideanSpace ℝ (Fin d),
      fineHeterogeneity w (g β) ≤ ζStar ^ 2 + M * ‖fullGrad (g β)‖ ^ 2) {T : ℕ} (hT : 0 < T)
    (β : ℕ → EuclideanSpace ℝ (Fin d)) (I : ℕ → Finset (Fin n)) (j : ℕ → Fin (s + 1))
    (hClass : ∀ t < T, frcClassBlock n s (j t) ⊆ I t) (hIter : ∀ t < T, β (t + 1) = β t - γ •
      codedCompressedGrad (Optimization.topKApply (Fin d) κ) (frcMatrix n s) (g (β t)) (I t)
        (indicatorVec (frcClassBlock n s (j t)))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖fullGrad (g (β t))‖ ^ 2 ≤
      2 * (L (β 0) - LStar) / ((1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)) * γ * (T : ℝ)) +
        (((d : ℝ) - (κ : ℝ)) / ((d : ℝ) * (1 - (((d : ℝ) - (κ : ℝ)) / (d : ℝ)) * (1 + M)))) *
          ζStar ^ 2 :=
  avg_norm_fullGrad_sq_le_topKApply_of_binaryMatrix hκ1 hκd hρ hSmooth hLStar hγ_pos hγρ
    (isBinaryMatrix_frcMatrix n s) hw_pos hw_sum hδM hFine hT β I (fun t ↦ frcClassBlock n s (j t))
    hClass (fun t _ ↦ sum_frcClassBlock_frcMatrix_eq_onesVec hdvd (j t))
    (fun _ _ i _ ↦ suppVec_frcMatrix_row_nonempty hdvd hs i) hIter

private lemma hasFDerivAt_quarter_norm_sq_add_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v β : V) :
    HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2 / 8 + ⟪v, x⟫) (innerSL ℝ ((1 / 4 : ℝ) • β + v)) β := by
  have hq0 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt β
  have hq : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2 / 8) (innerSL ℝ ((1 / 4 : ℝ) • β)) β := by
    convert hq0.fun_const_smul (1 / 4 : ℝ) using 1
    · ext x; simp [smul_eq_mul]; ring
    · simp [map_smul]
  have hadd := hq.fun_add (innerSL ℝ v).hasFDerivAt
  rw [← map_add] at hadd; simpa using hadd

/-- Heterogeneous quadratic witness for Corollary 4.8: $n = 4, s = 1, d = 4$,
`topKApply (Fin 4) 2` ($\delta = 1/2$), $\rho = 1$, $M = 0$, $\zeta_*^2 = 16 > 0$. -/
theorem exists_bcgc_heterogeneous_topK_witness :
    ∃ (φ : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (L : EuclideanSpace ℝ (Fin 4) → ℝ)
      (g : EuclideanSpace ℝ (Fin 4) → Fin 4 → EuclideanSpace ℝ (Fin 4))
      (w : Fin 4 → ℝ) (ζStar : ℝ),
      (∀ β, L β = empiricalLoss φ Finset.univ β) ∧
      (∀ j β, HasFDerivAt (φ j) (innerSL ℝ (g β j)) β) ∧
      TauCeti.HasLipschitzGrad 1 L (fun β ↦ fullGrad (g β)) ∧ (∀ β, 0 ≤ L β) ∧
      (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      Optimization.IsDetContractiveCompressor (Optimization.topKApply (Fin 4) 2) (1 / 2) ∧
      (∀ j : Fin 4, 0 < w j) ∧ ∑ j : Fin 4, w j = 1 ∧ 0 < ζStar ∧
      (∀ β, fineHeterogeneity w (g β) = ζStar ^ 2) ∧ (∀ β, 0 < fineHeterogeneity w (g β)) ∧
      (1 - (1 / 2 : ℝ)) * (1 + 0) < 1 := by
  let e0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0)
  let e1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 1 then (1 : ℝ) else 0)
  let c : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![e0, -e0, e1, -e1]
  let φ : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ := fun j β ↦ ‖β‖ ^ 2 / 8 + ⟪c j, β⟫
  let L : EuclideanSpace ℝ (Fin 4) → ℝ := fun β ↦ ‖β‖ ^ 2 / 2
  let w : Fin 4 → ℝ := fun _ ↦ (1 : ℝ) / 4
  let g : EuclideanSpace ℝ (Fin 4) → Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    fun β j ↦ (1 / 4 : ℝ) • β + c j
  have hc_sum : ∑ j : Fin 4, c j = 0 := by rw [Fin.sum_univ_four]; dsimp [c]; abel
  have he0_sq : ‖e0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; norm_num [e0]
  have he1_sq : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; norm_num [e1]
  have hc_sq : ∀ j : Fin 4, ‖c j‖ ^ 2 = 1 := fun j ↦ by
    fin_cases j
    · exact he0_sq
    · change ‖-e0‖ ^ 2 = 1; rwa [norm_neg]
    · exact he1_sq
    · change ‖-e1‖ ^ 2 = 1; rwa [norm_neg]
  have hL_eq : ∀ β, L β = empiricalLoss φ Finset.univ β := fun β ↦ by
    rw [empiricalLoss_def]; simp only [φ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_inner, hc_sum, inner_zero_left,
      add_zero]; dsimp [L]; ring
  have hDiff : ∀ j β, HasFDerivAt (φ j) (innerSL ℝ (g β j)) β :=
    fun j β ↦ hasFDerivAt_quarter_norm_sq_add_inner (c j) β
  have hfull : (fun β ↦ fullGrad (g β)) = id := by
    ext1 β; rw [fullGrad_def]
    simp only [g, Finset.sum_add_distrib, hc_sum, add_zero, id_eq, ← Finset.sum_smul]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hw_pos : ∀ j : Fin 4, 0 < w j := fun _ ↦ by dsimp [w]; norm_num
  have hw_sum : ∑ j : Fin 4, w j = 1 := by rw [Fin.sum_univ_four]; norm_num [w]
  have hHet : ∀ β, fineHeterogeneity w (g β) = (4 : ℝ) ^ 2 := fun β ↦ by
    have hfb : fullGrad (g β) = β := congrFun hfull β; rw [fineHeterogeneity_def, hfb]
    have hterm : ∀ j : Fin 4, ‖g β j - w j • β‖ ^ 2 / w j = 4 := fun j ↦ by
      rw [show g β j - w j • β = c j by dsimp [g, w]; abel, hc_sq j]; dsimp [w]; norm_num
    simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  refine ⟨φ, L, g, w, 4, hL_eq, hDiff, ?_, fun β ↦ div_nonneg (sq_nonneg _) zero_le_two,
    by constructor <;> norm_num, ?_, hw_pos, hw_sum, by norm_num, hHet, fun β ↦ ?_, by norm_num⟩
  · rw [hfull]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  · have hcomp := isDetContractiveCompressor_topKApply (d := 4) (κ := 2) (by decide) (by decide)
    simpa only [show ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num] using hcomp
  · rw [hHet β]; norm_num

end Corollary48AndTopK

end Papers.arxiv_2610_20087

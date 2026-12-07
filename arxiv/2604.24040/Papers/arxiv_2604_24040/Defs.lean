module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushal Raj Bhandari, Adarsh Singh, Jianxi
   Gao, Soham Dan, Vivek Gupta, "Improving Robustness of Tabular Retrieval via Representational
   Stability", arXiv:2604.24040 (v2), https://arxiv.org/abs/2604.24040v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Centroid-Aligned Tabular Retrieval

This module defines the shared mathematical objects, model components, loss functionals, and
evaluation metrics for *Improving Robustness of Tabular Retrieval via Representational Stability*
(`arXiv:2604.24040v2`):

1. **Relational tables, serialization categories, and view embeddings**
   (`Paper/MainPaper/motivation_and_problem_setup.tex`,
   `Paper/Appendix/dataset_and_embedding_models.tex`): `Table`, row/column permutations
   `Table.permuteRows` and `Table.permuteCols`, transposition `Table.transpose`, the four
   serialization categories `SerializationCategory`, the seventeen formats `SerializationFormat`,
   view embeddings `viewEmbedding`, and the centroid `tableCentroid`.
2. **Perturbation shifts and residuals**
   (`Paper/MainPaper/mathematical_framework.tex`, `Paper/Appendix/evaluation_metric.tex`):
   `avgShift`, `empiricalFormatShift`, `tableIndependentShift`, `tableDependentResidual`, and
   `meanResidualMagnitude`.
3. **GELU and residual bottleneck adapter** (`Paper/MainPaper/adapter.tex`,
   `Paper/Appendix/algorithm_and_implementation.tex`): `gelu`, `ResidualBottleneckAdapter`,
   `ResidualBottleneckAdapter.correction`, `ResidualBottleneckAdapter.forward`, and
   `ResidualBottleneckAdapter.infer`.
4. **VICReg-inspired composite transport objective** (`Paper/MainPaper/adapter.tex`,
   `Paper/Appendix/vicreg_loss.tex`, `Paper/Appendix/algorithm_and_implementation.tex`,
   `Paper/Appendix/detailed_recall_score.tex`): `cosineSimilarity`, `vicregIdLoss`,
   `vicregInvLoss`, `vicregVarLoss`, `vicregCovLoss`, and `vicregTotalLoss`.
5. **Evaluation metrics** (`Paper/MainPaper/motivation_and_problem_setup.tex`,
   `Paper/MainPaper/mathematical_framework.tex`, `Paper/Appendix/evaluation_metric.tex`):
   `recallAtOne`, `datasetRecallAtOne`, `recallRange`, `meanPairwiseScoreDiff`,
   `meanPairwiseRankDiff`, `logRankDelta`, and `meanLogRankDelta`.

## Main declarations

- `Papers.arxiv_2604_24040.Table`, `Papers.arxiv_2604_24040.SerializationCategory`,
  `Papers.arxiv_2604_24040.SerializationFormat`, `Papers.arxiv_2604_24040.viewEmbedding`,
  `Papers.arxiv_2604_24040.tableCentroid`.
- `Papers.arxiv_2604_24040.avgShift`, `Papers.arxiv_2604_24040.empiricalFormatShift`,
  `Papers.arxiv_2604_24040.tableIndependentShift`,
  `Papers.arxiv_2604_24040.tableDependentResidual`,
  `Papers.arxiv_2604_24040.meanResidualMagnitude`.
- `Papers.arxiv_2604_24040.gelu`, `Papers.arxiv_2604_24040.ResidualBottleneckAdapter`,
  `Papers.arxiv_2604_24040.ResidualBottleneckAdapter.correction`,
  `Papers.arxiv_2604_24040.ResidualBottleneckAdapter.forward`,
  `Papers.arxiv_2604_24040.ResidualBottleneckAdapter.infer`.
- `Papers.arxiv_2604_24040.cosineSimilarity`, `Papers.arxiv_2604_24040.vicregIdLoss`,
  `Papers.arxiv_2604_24040.vicregInvLoss`, `Papers.arxiv_2604_24040.vicregVarLoss`,
  `Papers.arxiv_2604_24040.vicregCovLoss`, `Papers.arxiv_2604_24040.vicregTotalLoss`.
- `Papers.arxiv_2604_24040.recallAtOne`, `Papers.arxiv_2604_24040.datasetRecallAtOne`,
  `Papers.arxiv_2604_24040.recallRange`, `Papers.arxiv_2604_24040.meanPairwiseScoreDiff`,
  `Papers.arxiv_2604_24040.meanPairwiseRankDiff`, `Papers.arxiv_2604_24040.logRankDelta`,
  `Papers.arxiv_2604_24040.meanLogRankDelta`.

## Source correspondence

- Section 2 (`Paper/MainPaper/motivation_and_problem_setup.tex`) and Appendix A
  (`Paper/Appendix/dataset_and_embedding_models.tex`, Table 4): `Table`, `SerializationCategory`,
  `SerializationFormat`, `viewEmbedding`.
- Section 3 (`Paper/MainPaper/mathematical_framework.tex`) and Appendix B
  (`Paper/Appendix/evaluation_metric.tex`): `tableCentroid`, `avgShift`, `empiricalFormatShift`,
  `tableIndependentShift`, `tableDependentResidual`, `meanResidualMagnitude`, evaluation metrics.
- Section 4 (`Paper/MainPaper/adapter.tex`), Appendix E (`Paper/Appendix/vicreg_loss.tex`),
  Appendix G (`Paper/Appendix/algorithm_and_implementation.tex`), and Appendix H
  (`Paper/Appendix/detailed_recall_score.tex` for `cosineSimilarity`): `gelu`,
  `ResidualBottleneckAdapter`, `cosineSimilarity`, `vicregIdLoss`, `vicregInvLoss`,
  `vicregVarLoss`, `vicregCovLoss`, `vicregTotalLoss`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24040

open ProbabilityTheory

/-! ### Relational Tables and Serialization Taxonomy -/

section TableSetup

/-- A rectangular relational table with `numRows` rows, `numCols` columns, column headers, and
string cell entries. -/
@[ext]
structure Table where
  /-- Number of data rows. -/
  numRows : ℕ
  /-- Number of columns. -/
  numCols : ℕ
  /-- Column header strings indexed by column position. -/
  headers : Fin numCols → String
  /-- Cell contents indexed by `(row, column)`. -/
  cells : Fin numRows → Fin numCols → String

namespace Table

/-- Permute the rows of a table `T` by a row permutation `σ`. -/
def permuteRows (T : Table) (σ : Equiv.Perm (Fin T.numRows)) : Table where
  numRows := T.numRows
  numCols := T.numCols
  headers := T.headers
  cells r c := T.cells (σ r) c

/-- Permute the columns of a table `T` (along with their headers) by `τ`. -/
def permuteCols (T : Table) (τ : Equiv.Perm (Fin T.numCols)) : Table where
  numRows := T.numRows
  numCols := T.numCols
  headers c := T.headers (τ c)
  cells r c := T.cells r (τ c)

/-- Transpose a table, exchanging row and column axes with stringified row indices `0, 1, ...`
as new column headers and `cells c r = T.cells r c`. -/
def transpose (T : Table) : Table where
  numRows := T.numCols
  numCols := T.numRows
  headers r := toString r.val
  cells c r := T.cells r c

@[simp, grind =]
lemma permuteRows_numRows (T : Table) (σ : Equiv.Perm (Fin T.numRows)) :
    (T.permuteRows σ).numRows = T.numRows := rfl

@[simp, grind =]
lemma permuteRows_numCols (T : Table) (σ : Equiv.Perm (Fin T.numRows)) :
    (T.permuteRows σ).numCols = T.numCols := rfl

@[simp, grind =]
lemma permuteRows_headers (T : Table) (σ : Equiv.Perm (Fin T.numRows)) :
    (T.permuteRows σ).headers = T.headers := rfl

@[simp, grind =]
lemma permuteRows_cells (T : Table) (σ : Equiv.Perm (Fin T.numRows))
    (r : Fin T.numRows) (c : Fin T.numCols) :
    (T.permuteRows σ).cells r c = T.cells (σ r) c := rfl

@[simp, grind =]
lemma permuteCols_numRows (T : Table) (τ : Equiv.Perm (Fin T.numCols)) :
    (T.permuteCols τ).numRows = T.numRows := rfl

@[simp, grind =]
lemma permuteCols_numCols (T : Table) (τ : Equiv.Perm (Fin T.numCols)) :
    (T.permuteCols τ).numCols = T.numCols := rfl

@[simp, grind =]
lemma permuteCols_headers (T : Table) (τ : Equiv.Perm (Fin T.numCols)) (c : Fin T.numCols) :
    (T.permuteCols τ).headers c = T.headers (τ c) := rfl

@[simp, grind =]
lemma permuteCols_cells (T : Table) (τ : Equiv.Perm (Fin T.numCols))
    (r : Fin T.numRows) (c : Fin T.numCols) :
    (T.permuteCols τ).cells r c = T.cells r (τ c) := rfl

@[simp, grind =]
lemma transpose_numRows (T : Table) : T.transpose.numRows = T.numCols := rfl

@[simp, grind =]
lemma transpose_numCols (T : Table) : T.transpose.numCols = T.numRows := rfl

@[simp, grind =]
lemma transpose_headers (T : Table) (r : Fin T.numRows) :
    T.transpose.headers r = toString r.val := rfl

@[simp, grind =]
lemma transpose_cells (T : Table) (c : Fin T.numCols) (r : Fin T.numRows) :
    T.transpose.cells c r = T.cells r c := rfl

@[simp, grind =]
lemma permuteRows_one (T : Table) : T.permuteRows 1 = T := by
  ext <;> rfl

@[simp, grind =]
lemma permuteCols_one (T : Table) : T.permuteCols 1 = T := by
  ext <;> rfl

@[simp, grind =]
lemma permuteRows_permuteRows (T : Table) (σ₁ σ₂ : Equiv.Perm (Fin T.numRows)) :
    (T.permuteRows σ₁).permuteRows σ₂ = T.permuteRows (σ₁ * σ₂) := by
  ext <;> rfl

@[simp, grind =]
lemma permuteCols_permuteCols (T : Table) (τ₁ τ₂ : Equiv.Perm (Fin T.numCols)) :
    (T.permuteCols τ₁).permuteCols τ₂ = T.permuteCols (τ₁ * τ₂) := by
  ext <;> rfl

@[simp, grind =]
lemma transpose_transpose_cells (T : Table) (r : Fin T.numRows) (c : Fin T.numCols) :
    T.transpose.transpose.cells r c = T.cells r c := rfl

end Table

/-- The four grouping categories of table serialization formats: popular text delimiters,
structured data formats, structural permutations, and schema definitions. -/
inductive SerializationCategory
  | popular
  | data
  | structural
  | schema
  deriving DecidableEq, Repr

/-- The seventeen table serialization formats spanning popular delimiter-based formats, data
serialization formats, structural table perturbations, and schema representations. -/
inductive SerializationFormat
  | pipe
  | token
  | space
  | csv
  | tsv
  | html
  | markdown
  | latex
  | dict
  | json
  | xml
  | shuffledRows
  | shuffledCols
  | transpose
  | mschema
  | macschema
  | ddl
  deriving DecidableEq, Repr

namespace SerializationFormat

/-- Category membership mapping each of the seventeen serialization formats to its format category.
-/
def category : SerializationFormat → SerializationCategory
  | pipe | token | space => .popular
  | csv | tsv | html | markdown | latex | dict | json | xml => .data
  | shuffledRows | shuffledCols | transpose => .structural
  | mschema | macschema | ddl => .schema

/-- Finite list of formats belonging to a given serialization category. -/
def categoryList : SerializationCategory → List SerializationFormat
  | .popular => [.pipe, .token, .space]
  | .data => [.csv, .tsv, .html, .markdown, .latex, .dict, .json, .xml]
  | .structural => [.shuffledRows, .shuffledCols, .transpose]
  | .schema => [.mschema, .macschema, .ddl]

/-- Finite set of serialization formats belonging to a given category (`*POPULAR`, `*DATA`,
`*STRUCTURAL`, `*SCHEMA`). -/
def categoryFormats (k : SerializationCategory) : Finset SerializationFormat :=
  (categoryList k).toFinset

/-- Complete finite set of all seventeen serialization formats (`*ALL`). -/
def allFormats : Finset SerializationFormat :=
  [.pipe, .token, .space, .csv, .tsv, .html, .markdown, .latex, .dict, .json, .xml,
    .shuffledRows, .shuffledCols, .transpose, .mschema, .macschema, .ddl].toFinset

/-- Complete finite set of the four serialization categories. -/
def allCategories : Finset SerializationCategory :=
  [.popular, .data, .structural, .schema].toFinset

@[simp]
lemma mem_allFormats (s : SerializationFormat) : s ∈ allFormats := by
  cases s <;> decide

@[simp]
lemma mem_allCategories (k : SerializationCategory) : k ∈ allCategories := by
  cases k <;> decide

@[simp, grind =]
lemma mem_categoryFormats_iff (k : SerializationCategory) (s : SerializationFormat) :
    s ∈ categoryFormats k ↔ s.category = k := by
  cases k <;> cases s <;> decide

lemma categoryFormats_nonempty (k : SerializationCategory) : (categoryFormats k).Nonempty := by
  cases k <;> decide

lemma categoryFormats_card_popular : (categoryFormats .popular).card = 3 := by decide
lemma categoryFormats_card_data : (categoryFormats .data).card = 8 := by decide
lemma categoryFormats_card_structural : (categoryFormats .structural).card = 3 := by decide
lemma categoryFormats_card_schema : (categoryFormats .schema).card = 3 := by decide
lemma allFormats_card : allFormats.card = 17 := by decide

lemma pairwiseDisjoint_categoryFormats :
    Set.PairwiseDisjoint (allCategories : Set SerializationCategory) categoryFormats := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [mem_categoryFormats_iff] at hs₁ hs₂
  exact hne (hs₁.symm.trans hs₂)

lemma allFormats_eq_disjiUnion :
    allFormats = allCategories.disjiUnion categoryFormats pairwiseDisjoint_categoryFormats := by
  ext s
  simp only [mem_allFormats, Finset.mem_disjiUnion, mem_allCategories, mem_categoryFormats_iff,
    true_and, true_iff]
  exact ⟨s.category, rfl⟩

end SerializationFormat

end TableSetup

/-! ### View Embeddings, Centroids, and Shift Decomposition -/

section CentroidDefs

/-- Serialization view embedding `z_s(T) := f (ser s T)` produced by a frozen encoder
`f : String → E` on a serialized representation `ser s T`. -/
def viewEmbedding {TableT Ser E : Type*} (f : String → E) (ser : Ser → TableT → String)
    (s : Ser) (T : TableT) : E :=
  f (ser s T)

lemma viewEmbedding_def {TableT Ser E : Type*} (f : String → E) (ser : Ser → TableT → String)
    (s : Ser) (T : TableT) : viewEmbedding f ser s T = f (ser s T) := rfl

/-- Centroid embedding `c(T) := S.centroid ℝ (fun s ↦ viewEmbedding f ser s T)` of a table `T`
across its finite serialization family `S`, defined using Mathlib's canonical `Finset.centroid`. -/
noncomputable def tableCentroid {TableT Ser E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : String → E) (ser : Ser → TableT → String) (S : Finset Ser) (T : TableT) : E :=
  S.centroid ℝ (fun s ↦ viewEmbedding f ser s T)

lemma tableCentroid_def {TableT Ser E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : String → E) (ser : Ser → TableT → String) (S : Finset Ser) (T : TableT) :
    tableCentroid f ser S T = S.centroid ℝ (fun s ↦ viewEmbedding f ser s T) := rfl

/-- Average format-specific shift `δ̄ := S.centroid ℝ δ = S.card⁻¹ • ∑ s ∈ S, δ s`. -/
noncomputable def avgShift {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (δ : ι → E) : E :=
  S.centroid ℝ δ

lemma avgShift_def {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (δ : ι → E) : avgShift S δ = S.centroid ℝ δ := rfl

/-- Empirical format-specific shift relative to the table centroid: `δ_s(T) = z_s(T) - c(T)`. -/
noncomputable def empiricalFormatShift {TableT Ser E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : String → E) (ser : Ser → TableT → String) (S : Finset Ser)
    (s : Ser) (T : TableT) : E :=
  viewEmbedding f ser s T - tableCentroid f ser S T

lemma empiricalFormatShift_def {TableT Ser E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : String → E) (ser : Ser → TableT → String) (S : Finset Ser)
    (s : Ser) (T : TableT) :
    empiricalFormatShift f ser S s T = viewEmbedding f ser s T - tableCentroid f ser S T := rfl

/-- Table-independent component `μ_{δ_s} = |𝒯|⁻¹ • ∑ T ∈ 𝒯, δ_s(T)` of format shift `δ_s`. -/
noncomputable def tableIndependentShift {TableT E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (𝒯 : Finset TableT) (δs : TableT → E) : E :=
  𝒯.centroid ℝ δs

lemma tableIndependentShift_def {TableT E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒯 : Finset TableT) (δs : TableT → E) :
    tableIndependentShift 𝒯 δs = 𝒯.centroid ℝ δs := rfl

/-- Table-dependent residual `ε_s(T) = δ_s(T) - μ_{δ_s}`. -/
noncomputable def tableDependentResidual {TableT E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (𝒯 : Finset TableT) (δs : TableT → E) (T : TableT) : E :=
  δs T - tableIndependentShift 𝒯 δs

lemma tableDependentResidual_def {TableT E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒯 : Finset TableT) (δs : TableT → E) (T : TableT) :
    tableDependentResidual 𝒯 δs T = δs T - tableIndependentShift 𝒯 δs := rfl

/-- Mean residual magnitude `ε̄_s = |𝒯|⁻¹ * ∑ T ∈ 𝒯, ‖ε_s(T)‖`. -/
noncomputable def meanResidualMagnitude {TableT E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (𝒯 : Finset TableT) (δs : TableT → E) : ℝ :=
  (𝒯.card : ℝ)⁻¹ * ∑ T ∈ 𝒯, ‖tableDependentResidual 𝒯 δs T‖

lemma meanResidualMagnitude_def {TableT E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒯 : Finset TableT) (δs : TableT → E) :
    meanResidualMagnitude 𝒯 δs =
      (𝒯.card : ℝ)⁻¹ * ∑ T ∈ 𝒯, ‖tableDependentResidual 𝒯 δs T‖ := rfl

end CentroidDefs

/-! ### GELU Activation and Residual Bottleneck Adapter -/

section AdapterDefs

/-- Exact Gaussian Error Linear Unit activation `gelu x = x * Φ(x)`, where `Φ` is the cumulative
distribution function of the standard normal distribution `gaussianReal 0 1`. -/
noncomputable def gelu (x : ℝ) : ℝ :=
  x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

lemma gelu_def (x : ℝ) :
    gelu x = x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := rfl

/-- Residual bottleneck adapter `z ↦ z + α · Up(DropOut(GELU(Down(LN(z)))))` operating on
frozen `d`-dimensional embeddings through an `r`-dimensional bottleneck. -/
@[ext]
structure ResidualBottleneckAdapter (d r : ℕ) where
  /-- Affine layer normalization applied to the input embedding. -/
  ln : NeuralNetwork.LayerNormAffine d
  /-- Positive stabilizer `ε` inside layer-normalization variance denominator. -/
  lnEps : ℝ
  /-- Bottleneck down-projection from `ℝ^d` to `ℝ^r`. -/
  downProj : NeuralNetwork.AffineLayer d r
  /-- Bottleneck up-projection from `ℝ^r` back to `ℝ^d`. -/
  upProj : NeuralNetwork.AffineLayer r d
  /-- Residual scaling factor `α`. -/
  alpha : ℝ

namespace ResidualBottleneckAdapter

variable {d r : ℕ} (A : ResidualBottleneckAdapter d r)

/-- Unscaled bottleneck correction vector `Up(drop ⊙ GELU(Down(LN(z))))` on `Fin d → ℝ`, where
`drop : Fin r → ℝ` models an inverted-dropout coordinate mask (`1` at inference). -/
noncomputable def correction (drop : Fin r → ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  A.upProj.eval fun j ↦
    drop j * NeuralNetwork.multidimAct gelu (A.downProj.eval (A.ln.eval A.lnEps z)) j

lemma correction_def (drop : Fin r → ℝ) (z : Fin d → ℝ) :
    A.correction drop z =
      A.upProj.eval (fun j ↦
        drop j * NeuralNetwork.multidimAct gelu (A.downProj.eval (A.ln.eval A.lnEps z)) j) :=
  rfl

/-- Adapted embedding `z + α • Up(drop ⊙ GELU(Down(LN(z))))` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def forward (drop : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  z + A.alpha • WithLp.toLp 2 (A.correction drop (WithLp.ofLp z))

lemma forward_def (drop : Fin r → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    A.forward drop z = z + A.alpha • WithLp.toLp 2 (A.correction drop (WithLp.ofLp z)) := rfl

/-- Deterministic inference output with dropout disabled (`drop = 1`) followed by `ℓ₂`
normalization `NormedSpace.normalize`. -/
noncomputable def infer (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  NormedSpace.normalize (A.forward 1 z)

lemma infer_def (z : EuclideanSpace ℝ (Fin d)) :
    A.infer z = NormedSpace.normalize (A.forward 1 z) := rfl

end ResidualBottleneckAdapter

end AdapterDefs

/-! ### VICReg-Inspired Composite Loss and Evaluation Metrics -/

section LossAndMetricDefs

open scoped RealInnerProductSpace

/-- Cosine similarity `⟪u, v⟫ / (‖u‖ * ‖v‖)` on a real inner product space, totalized to `0` if
either vector vanishes. -/
noncomputable def cosineSimilarity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ :=
  ⟪u, v⟫ / (‖u‖ * ‖v‖)

lemma cosineSimilarity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : cosineSimilarity u v = ⟪u, v⟫ / (‖u‖ * ‖v‖) := rfl

/-- Identity preservation loss `L_id = |ι|⁻¹ * ∑ i, (1 - cosineSimilarity (z i) (e i))`, anchoring
adapted representations `z` to original frozen representations `e`. -/
noncomputable def vicregIdLoss {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (z e : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (1 - cosineSimilarity (z i) (e i))

lemma vicregIdLoss_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (z e : ι → E) :
    vicregIdLoss z e = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (1 - cosineSimilarity (z i) (e i)) :=
  rfl

/-- Invariance loss `L_inv = |B|⁻¹ * ∑ t ∈ B, |S_t|⁻¹ * ∑ i ∈ S_t, ‖z i - c t‖ ^ 2` pulling
adapted views of each table `t` toward its target anchor `c t`. -/
noncomputable def vicregInvLoss {E TableT ι : Type*} [NormedAddCommGroup E] (B : Finset TableT)
    (views : TableT → Finset ι) (z : ι → E) (c : TableT → E) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ t ∈ B, ((views t).card : ℝ)⁻¹ * ∑ i ∈ views t, ‖z i - c t‖ ^ 2

lemma vicregInvLoss_def {E TableT ι : Type*} [NormedAddCommGroup E] (B : Finset TableT)
    (views : TableT → Finset ι) (z : ι → E) (c : TableT → E) :
    vicregInvLoss B views z c =
      (B.card : ℝ)⁻¹ * ∑ t ∈ B, ((views t).card : ℝ)⁻¹ * ∑ i ∈ views t, ‖z i - c t‖ ^ 2 :=
  rfl

/-- Coordinatewise feature variance hinge loss
`L_var = d⁻¹ * ∑ j : Fin d, max 0 (γ - sampleStdDev (z · j)) ^ 2`. -/
noncomputable def vicregVarLoss {ι : Type*} [Fintype ι] {d : ℕ} (γ : ℝ)
    (z : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ *
    ∑ j : Fin d, (max 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j))) ^ 2

lemma vicregVarLoss_def {ι : Type*} [Fintype ι] {d : ℕ} (γ : ℝ)
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    vicregVarLoss γ z =
      (d : ℝ)⁻¹ *
        ∑ j : Fin d, (max 0 (γ - ProbabilityTheory.sampleStdDev (fun i ↦ z i j))) ^ 2 :=
  rfl

/-- Off-diagonal feature covariance regularization loss
`L_cov = (d * (d - 1))⁻¹ * ∑ p ≠ q, sampleCovariance (z · p) (z · q) ^ 2`. -/
noncomputable def vicregCovLoss {ι : Type*} [Fintype ι] {d : ℕ}
    (z : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((d : ℝ) * ((d - 1 : ℕ) : ℝ))⁻¹ *
    ∑ p : Fin d, ∑ q : Fin d,
      if p = q then 0 else
        ProbabilityTheory.sampleCovariance (fun i ↦ z i p) (fun i ↦ z i q) ^ 2

lemma vicregCovLoss_def {ι : Type*} [Fintype ι] {d : ℕ}
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    vicregCovLoss z =
      ((d : ℝ) * ((d - 1 : ℕ) : ℝ))⁻¹ *
        ∑ p : Fin d, ∑ q : Fin d,
          if p = q then 0 else
            ProbabilityTheory.sampleCovariance (fun i ↦ z i p) (fun i ↦ z i q) ^ 2 :=
  rfl

/-- Full composite VICReg-inspired adapter transport objective:
`λ_inv * L_inv + λ_var * L_var + λ_cov * L_cov + λ_id * L_id`. -/
noncomputable def vicregTotalLoss {TableT ι : Type*} [Fintype ι] {d : ℕ}
    (lamInv lamVar lamCov lamId γ : ℝ) (B : Finset TableT) (views : TableT → Finset ι)
    (z e : ι → EuclideanSpace ℝ (Fin d)) (c : TableT → EuclideanSpace ℝ (Fin d)) : ℝ :=
  lamInv * vicregInvLoss B views z c + lamVar * vicregVarLoss γ z +
    lamCov * vicregCovLoss z + lamId * vicregIdLoss z e

lemma vicregTotalLoss_def {TableT ι : Type*} [Fintype ι] {d : ℕ}
    (lamInv lamVar lamCov lamId γ : ℝ) (B : Finset TableT) (views : TableT → Finset ι)
    (z e : ι → EuclideanSpace ℝ (Fin d)) (c : TableT → EuclideanSpace ℝ (Fin d)) :
    vicregTotalLoss lamInv lamVar lamCov lamId γ B views z e c =
      lamInv * vicregInvLoss B views z c + lamVar * vicregVarLoss γ z +
        lamCov * vicregCovLoss z + lamId * vicregIdLoss z e :=
  rfl

/-- Per-query indicator `Recall@1 = 1[rank = 1]`. -/
def recallAtOne (rank : ℕ) : ℝ :=
  if rank = 1 then 1 else 0

lemma recallAtOne_def (rank : ℕ) : recallAtOne rank = if rank = 1 then 1 else 0 := rfl

/-- Dataset-level mean `Recall@1` over a finite query set `Q`. -/
noncomputable def datasetRecallAtOne {QId : Type*} (Q : Finset QId) (rank : QId → ℕ) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, recallAtOne (rank q)

lemma datasetRecallAtOne_def {QId : Type*} (Q : Finset QId) (rank : QId → ℕ) :
    datasetRecallAtOne Q rank = (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, recallAtOne (rank q) := rfl

/-- Range `max - min` of a real-valued metric (e.g. `Recall@1`) across a nonempty finite family
`S` of serializations. -/
noncomputable def recallRange {Ser : Type*} (S : Finset Ser) (hS : S.Nonempty) (r : Ser → ℝ) : ℝ :=
  S.sup' hS r - S.inf' hS r

lemma recallRange_def {Ser : Type*} (S : Finset Ser) (hS : S.Nonempty) (r : Ser → ℝ) :
    recallRange S hS r = S.sup' hS r - S.inf' hS r := rfl

/-- Mean pairwise retrieval score difference
`δ̄(s₁, s₂) = |Q|⁻¹ * ∑ q ∈ Q, (score q s₁ - score q s₂)`. -/
noncomputable def meanPairwiseScoreDiff {QId Ser : Type*} (Q : Finset QId)
    (score : QId → Ser → ℝ) (s₁ s₂ : Ser) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, (score q s₁ - score q s₂)

lemma meanPairwiseScoreDiff_def {QId Ser : Type*} (Q : Finset QId)
    (score : QId → Ser → ℝ) (s₁ s₂ : Ser) :
    meanPairwiseScoreDiff Q score s₁ s₂ =
      (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, (score q s₁ - score q s₂) :=
  rfl

/-- Average paired rank difference `Δ_{i,j} = |Q|⁻¹ * ∑ q ∈ Q, (rank q i - rank q j)`, where a
positive value indicates format `j` outranks format `i` on average. -/
noncomputable def meanPairwiseRankDiff {QId Ser : Type*} (Q : Finset QId)
    (rank : QId → Ser → ℕ) (s₁ s₂ : Ser) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, ((rank q s₁ : ℝ) - (rank q s₂ : ℝ))

lemma meanPairwiseRankDiff_def {QId Ser : Type*} (Q : Finset QId)
    (rank : QId → Ser → ℕ) (s₁ s₂ : Ser) :
    meanPairwiseRankDiff Q rank s₁ s₂ =
      (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, ((rank q s₁ : ℝ) - (rank q s₂ : ℝ)) :=
  rfl

/-- Log-rank improvement `Δ_{log-rank} = log(1 + r_base) - log(1 + r_adapted)`. Note `1 + (r : ℝ)`
is strictly positive for every `r : ℕ`, keeping `Real.log` strictly within its domain `(0, ∞)`. -/
noncomputable def logRankDelta (rBase rAdapted : ℕ) : ℝ :=
  Real.log (1 + (rBase : ℝ)) - Real.log (1 + (rAdapted : ℝ))

lemma logRankDelta_def (rBase rAdapted : ℕ) :
    logRankDelta rBase rAdapted = Real.log (1 + (rBase : ℝ)) - Real.log (1 + (rAdapted : ℝ)) :=
  rfl

/-- Dataset-level mean log-rank improvement `|Q|⁻¹ * ∑ q ∈ Q, logRankDelta (rBase q) (rAdapted q)`.
-/
noncomputable def meanLogRankDelta {QId : Type*} (Q : Finset QId)
    (rBase rAdapted : QId → ℕ) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, logRankDelta (rBase q) (rAdapted q)

lemma meanLogRankDelta_def {QId : Type*} (Q : Finset QId) (rBase rAdapted : QId → ℕ) :
    meanLogRankDelta Q rBase rAdapted =
      (Q.card : ℝ)⁻¹ * ∑ q ∈ Q, logRankDelta (rBase q) (rAdapted q) :=
  rfl

end LossAndMetricDefs

end Papers.arxiv_2604_24040

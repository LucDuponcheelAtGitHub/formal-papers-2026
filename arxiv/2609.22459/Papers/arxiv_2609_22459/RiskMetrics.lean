module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22459.SimplexManifold
public import TauCeti.Geometry.Manifold.Riemannian.Conformal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Market, Fisher–Rao, and Endogenous Risk Metrics on the Allocation Simplex

This module formalizes the Riemannian risk metric matrices, induced $(n - 1) \times (n - 1)$ chart
matrices, positive-definiteness and $C^\infty$ smoothness guarantees, conformal rescaling identity,
and `TauCeti.WithMetric` Riemannian manifold carriers on the global simplex chart
`simplexChartOpens n` from Sections 3.3, 4.3, 5, and 8 of
`paper.tex` (`arXiv:2609.22459`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2609.22459».fisherDiagMatrix`, `Papers.«arxiv-2609.22459».marketFisherMatrix`,
  `Papers.«arxiv-2609.22459».naturalFisherScale`: the Fisher–Rao (Shahshahani) diagonal matrix
  $\mathrm{diag}(1/w_1, \dots, 1/w_n)$, the combined market-plus-concentration matrix
  $G(w) = \Sigma + \kappa\,\mathrm{diag}(1/w)$, and the natural scale
  $\kappa_0 = \mathrm{tr}(\Sigma)/n^2$.
* `Papers.«arxiv-2609.22459».coholdingSum`, `Papers.«arxiv-2609.22459».instabilityPhi`,
  `Papers.«arxiv-2609.22459».endoRiskMatrix`, `Papers.«arxiv-2609.22459».transactionCostMatrix`:
  the crowded co-holding sum $\sum_{(i,j) \in \mathcal{C}} w_i w_j$, the instability scalar field
  $\Phi(w) = 1 + \eta \sum_{(i,j) \in \mathcal{C}} w_i w_j$, the endogenous risk metric matrix
  $G_{\mathrm{endo}}(w) = \Phi(w) G(w)$, and the quadratic market-impact extension
  $G(w) + \Lambda$.
* `Papers.«arxiv-2609.22459».inducedChartMatrix`,
  `Papers.«arxiv-2609.22459».posDef_inducedChartMatrix`:
  the induced $(n - 1) \times (n - 1)$ chart metric $g(u) = J^\top G(w(u)) J$ and its
  positive-definiteness via congruence with the injective Jacobian $J$.
* `Papers.«arxiv-2609.22459».simplexMarketFisherMetric`,
  `Papers.«arxiv-2609.22459».simplexEndoMetric`,
  `Papers.«arxiv-2609.22459».simplexPureFisherMetric`,
  `Papers.«arxiv-2609.22459».simplexMarketOnlyMetric`,
  `Papers.«arxiv-2609.22459».simplexTransactionCostMetric`:
  genuine $C^\infty$ `Bundle.ContMDiffRiemannianMetric` structures on `simplexChartOpens n`,
  together with conformal rescaling (`simplexEndoMetric_eq_rescale`), reduction lemmas,
  `TauCeti.WithMetric` metric-space instances, and inner-product / velocity-norm reading formulas.

## Source correspondence

* `paper.tex`:
  * Section 3.3 (`A risk metric on the simplex`, lines 237–269): `fisherDiagMatrix`,
    `marketFisherMatrix`, `inducedChartMatrix`, `marketFisherMatrix_posDef`,
    `posDef_inducedChartMatrix`, `simplexMarketFisherMetric`, `simplexMarketOnlyMetric`,
    `simplexMarketFisherMetric_kappa_zero`.
  * Section 4.3 (`Where large savings come from: endogenous, crowding-driven risk`, lines 417–436):
    `coholdingSum`, `instabilityPhi`, `endoRiskMatrix`, `endoRiskMatrix_posDef`,
    `simplexEndoMetric`, `simplexEndoMetric_eq_rescale`, `simplexEndoMetric_eta_zero`,
    `endoRiskMatrix_kappa_zero_eta_zero`.
  * Section 5 (`Computational methodology`, lines 451–455): `naturalFisherScale`,
    `naturalFisherScale_pos`, `naturalFisherScale_mul_inv_centroid`.
  * Section 8 (`Limitations and extensions`, lines 677–682): `transactionCostMatrix`,
    `transactionCostMatrix_posDef`, `simplexTransactionCostMetric`.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2609_22459

/-! ### 1. Market, Fisher–Rao, and Endogenous Risk Metric Matrices -/

section RiskMetricMatrices

/-- The Fisher–Rao (Shahshahani) diagonal matrix $\mathrm{diag}(1/w_1, \dots, 1/w_n)$ on
$\mathbb{R}^n$. -/
def fisherDiagMatrix {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (w i)⁻¹)

/-- Definitional unfolding of `fisherDiagMatrix`. -/
theorem fisherDiagMatrix_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    fisherDiagMatrix w = Matrix.diagonal (fun i ↦ (w i)⁻¹) :=
  rfl

/-- Entrywise evaluation of `fisherDiagMatrix`. -/
@[simp, grind =]
theorem fisherDiagMatrix_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    fisherDiagMatrix w i j = if i = j then (w i)⁻¹ else 0 :=
  Matrix.diagonal_apply (fun k ↦ (w k)⁻¹) i j

/-- `fisherDiagMatrix w` is symmetric. -/
theorem isSymm_fisherDiagMatrix {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (fisherDiagMatrix w).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Action of `Matrix.toEuclideanLin (fisherDiagMatrix w)` on a vector `v`. -/
theorem toEuclideanLin_fisherDiagMatrix_apply {n : ℕ} (w v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (Matrix.toEuclideanLin (fisherDiagMatrix w) v) i = (w i)⁻¹ * v i := by
  simp [Matrix.toEuclideanLin, fisherDiagMatrix_def, Matrix.mulVec_diagonal]

/-- Euclidean inner product pairing for `fisherDiagMatrix w`. -/
theorem inner_toEuclideanLin_fisherDiagMatrix {n : ℕ} (w v u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (Matrix.toEuclideanLin (fisherDiagMatrix w) u) =
      ∑ i : Fin n, (w i)⁻¹ * v i * u i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, toEuclideanLin_fisherDiagMatrix_apply]
  ring

/-- The market-plus-concentration risk metric matrix
$G(w) = \Sigma + \kappa\,\mathrm{diag}(1/w_1, \dots, 1/w_n)$. -/
def marketFisherMatrix {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Sigma + kappa • fisherDiagMatrix w

/-- Definitional unfolding of `marketFisherMatrix`. -/
theorem marketFisherMatrix_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    marketFisherMatrix Sigma kappa w = Sigma + kappa • fisherDiagMatrix w :=
  rfl

/-- Entrywise evaluation of `marketFisherMatrix`. -/
theorem marketFisherMatrix_apply {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    marketFisherMatrix Sigma kappa w i j =
      Sigma i j + kappa * (if i = j then (w i)⁻¹ else 0) := by
  simp [marketFisherMatrix_def]

/-- Setting $\kappa = 0$ in `marketFisherMatrix` recovers the market covariance $\Sigma$. -/
@[simp, grind =]
theorem marketFisherMatrix_kappa_zero {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    marketFisherMatrix Sigma 0 w = Sigma := by
  simp [marketFisherMatrix_def]

/-- Symmetry of `marketFisherMatrix Sigma kappa w` when `Sigma` is symmetric. -/
theorem isSymm_marketFisherMatrix {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.IsSymm) (kappa : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    (marketFisherMatrix Sigma kappa w).IsSymm := by
  rw [marketFisherMatrix_def]
  change (Sigma + kappa • fisherDiagMatrix w)ᵀ = Sigma + kappa • fisherDiagMatrix w
  rw [Matrix.transpose_add, Matrix.transpose_smul, hSigma.eq, (isSymm_fisherDiagMatrix w).eq]

/-- The natural Fisher scale $\kappa_0 = \bar{\Sigma}_{ii}/n = \mathrm{tr}(\Sigma)/n^2$ that makes
the Fisher concentration term commensurate with the market covariance at the centroid. -/
def naturalFisherScale {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Sigma.trace / (n : ℝ) ^ 2

/-- Definitional unfolding of `naturalFisherScale`. -/
theorem naturalFisherScale_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    naturalFisherScale Sigma = Sigma.trace / (n : ℝ) ^ 2 :=
  rfl

/-- For `n ≠ 0` and positive-definite `Sigma`, `naturalFisherScale Sigma` is strictly positive. -/
theorem naturalFisherScale_pos {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) :
    0 < naturalFisherScale Sigma := by
  rw [naturalFisherScale_def]
  exact div_pos hSigma.trace_pos (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)))

/-- For positive-semidefinite `Sigma`, `naturalFisherScale Sigma` is nonnegative. -/
theorem naturalFisherScale_nonneg {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) :
    0 ≤ naturalFisherScale Sigma := by
  rw [naturalFisherScale_def]
  exact div_nonneg hSigma.trace_nonneg (sq_nonneg (n : ℝ))

/-- At the centroid $w = (1/n, \dots, 1/n)$, the scaled Fisher diagonal entry
$\kappa_0 / w_i = \kappa_0 n$ equals the average diagonal variance $\mathrm{tr}(\Sigma)/n$. -/
theorem naturalFisherScale_mul_inv_centroid {n : ℕ} [NeZero n]
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    naturalFisherScale Sigma * (centroid n i)⁻¹ = Sigma.trace / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [naturalFisherScale_def, centroid_apply, inv_inv]
  field_simp [hn]

/-- The crowded co-holding bilinear sum $\sum_{(i,j) \in \mathcal{C}} w_i w_j$. -/
def coholdingSum {n : ℕ} (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ p ∈ C, w p.1 * w p.2

/-- Definitional unfolding of `coholdingSum`. -/
theorem coholdingSum_def {n : ℕ} (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) :
    coholdingSum C w = ∑ p ∈ C, w p.1 * w p.2 :=
  rfl

/-- An empty crowded-pair set yields a vanishing co-holding sum. -/
@[simp, grind =]
theorem coholdingSum_empty {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    coholdingSum ∅ w = 0 := by
  simp [coholdingSum_def]

/-- `coholdingSum C w` is nonnegative whenever every coordinate of `w` is nonnegative. -/
theorem coholdingSum_nonneg {n : ℕ} (C : Finset (Fin n × Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ coholdingSum C w := by
  rw [coholdingSum_def]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hw p.1) (hw p.2)

/-- `coholdingSum C w` is nonnegative for any `w ∈ openSimplexWeights n`. -/
theorem coholdingSum_nonneg_of_mem {n : ℕ} (C : Finset (Fin n × Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    0 ≤ coholdingSum C w :=
  coholdingSum_nonneg C fun i ↦ ((mem_openSimplexWeights_iff.mp hw).1 i).le

/-- The scalar instability field $\Phi(w) = 1 + \eta \sum_{(i,j) \in \mathcal{C}} w_i w_j$. -/
def instabilityPhi {n : ℕ} (C : Finset (Fin n × Fin n)) (eta : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + eta * coholdingSum C w

/-- Definitional unfolding of `instabilityPhi`. -/
theorem instabilityPhi_def {n : ℕ} (C : Finset (Fin n × Fin n)) (eta : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    instabilityPhi C eta w = 1 + eta * coholdingSum C w :=
  rfl

/-- At crowding strength $\eta = 0$, the instability field reduces identically to $1$. -/
@[simp, grind =]
theorem instabilityPhi_eta_zero {n : ℕ} (C : Finset (Fin n × Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    instabilityPhi C 0 w = 1 := by
  simp [instabilityPhi_def]

/-- With an empty crowded-pair set, the instability field reduces identically to $1$. -/
@[simp, grind =]
theorem instabilityPhi_empty {n : ℕ} (eta : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    instabilityPhi ∅ eta w = 1 := by
  simp [instabilityPhi_def]

/-- For $\eta \ge 0$ and nonnegative weights, $\Phi(w) \ge 1$. -/
theorem instabilityPhi_ge_one_of_nonneg {n : ℕ} {C : Finset (Fin n × Fin n)} {eta : ℝ}
    (heta : 0 ≤ eta) {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i) :
    1 ≤ instabilityPhi C eta w := by
  rw [instabilityPhi_def]
  linarith [mul_nonneg heta (coholdingSum_nonneg C hw)]

/-- For $\eta \ge 0$ and nonnegative weights, $\Phi(w) > 0$. -/
theorem instabilityPhi_pos_of_nonneg {n : ℕ} {C : Finset (Fin n × Fin n)} {eta : ℝ}
    (heta : 0 ≤ eta) {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i) :
    0 < instabilityPhi C eta w :=
  lt_of_lt_of_le zero_lt_one (instabilityPhi_ge_one_of_nonneg heta hw)

/-- For $\eta \ge 0$ and $w \in \Delta^{n-1}$, $\Phi(w) \ge 1$. -/
theorem instabilityPhi_ge_one_of_mem {n : ℕ} {C : Finset (Fin n × Fin n)} {eta : ℝ}
    (heta : 0 ≤ eta) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    1 ≤ instabilityPhi C eta w :=
  instabilityPhi_ge_one_of_nonneg heta fun i ↦ ((mem_openSimplexWeights_iff.mp hw).1 i).le

/-- For $\eta \ge 0$ and $w \in \Delta^{n-1}$, $\Phi(w) > 0$. -/
theorem instabilityPhi_pos_of_mem {n : ℕ} {C : Finset (Fin n × Fin n)} {eta : ℝ}
    (heta : 0 ≤ eta) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    0 < instabilityPhi C eta w :=
  instabilityPhi_pos_of_nonneg heta fun i ↦ ((mem_openSimplexWeights_iff.mp hw).1 i).le

/-- For nonempty $\mathcal{C}$, $\eta > 0$, and $w \in \Delta^{n-1}$, $\Phi(w) > 1$. -/
theorem one_lt_instabilityPhi_of_mem {n : ℕ} {C : Finset (Fin n × Fin n)} (hC : C.Nonempty)
    {eta : ℝ} (heta : 0 < eta) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    1 < instabilityPhi C eta w := by
  rw [instabilityPhi_def, lt_add_iff_pos_right]
  have hsum : 0 < coholdingSum C w := by
    rw [coholdingSum_def]
    exact Finset.sum_pos
      (fun p _ ↦ mul_pos ((mem_openSimplexWeights_iff.mp hw).1 p.1)
        ((mem_openSimplexWeights_iff.mp hw).1 p.2))
      hC
  exact mul_pos heta hsum

/-- The endogenous risk metric matrix
$G_{\mathrm{endo}}(w) = \Phi(w)(\Sigma + \kappa\,\mathrm{diag}(1/w))$. -/
def endoRiskMatrix {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa eta : ℝ)
    (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  instabilityPhi C eta w • marketFisherMatrix Sigma kappa w

/-- Definitional unfolding of `endoRiskMatrix`. -/
theorem endoRiskMatrix_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa eta : ℝ)
    (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) :
    endoRiskMatrix Sigma kappa eta C w =
      instabilityPhi C eta w • marketFisherMatrix Sigma kappa w :=
  rfl

/-- Entrywise evaluation of `endoRiskMatrix`. -/
theorem endoRiskMatrix_apply {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa eta : ℝ)
    (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    endoRiskMatrix Sigma kappa eta C w i j =
      instabilityPhi C eta w * marketFisherMatrix Sigma kappa w i j :=
  rfl

/-- Setting $\eta = 0$ in `endoRiskMatrix` recovers `marketFisherMatrix`. -/
@[simp, grind =]
theorem endoRiskMatrix_eta_zero {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) :
    endoRiskMatrix Sigma kappa 0 C w = marketFisherMatrix Sigma kappa w := by
  simp [endoRiskMatrix_def]

/-- An empty crowded-pair set reduces `endoRiskMatrix` to `marketFisherMatrix`. -/
@[simp, grind =]
theorem endoRiskMatrix_empty {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa eta : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    endoRiskMatrix Sigma kappa eta ∅ w = marketFisherMatrix Sigma kappa w := by
  simp [endoRiskMatrix_def]

/-- Setting $\kappa = 0$ and $\eta = 0$ in `endoRiskMatrix` recovers $\Sigma$. -/
theorem endoRiskMatrix_kappa_zero_eta_zero {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n × Fin n)) (w : EuclideanSpace ℝ (Fin n)) :
    endoRiskMatrix Sigma 0 0 C w = Sigma := by
  simp

/-- Symmetry of `endoRiskMatrix` when `Sigma` is symmetric. -/
theorem isSymm_endoRiskMatrix {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.IsSymm) (kappa eta : ℝ) (C : Finset (Fin n × Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    (endoRiskMatrix Sigma kappa eta C w).IsSymm := by
  rw [endoRiskMatrix_def]
  change (instabilityPhi C eta w • marketFisherMatrix Sigma kappa w)ᵀ = _
  rw [Matrix.transpose_smul, (isSymm_marketFisherMatrix hSigma kappa w).eq]

/-- Quadratic transaction-cost extension
$G(w) + \Lambda = (\Sigma + \Lambda) + \kappa\,\mathrm{diag}(1/w)$. -/
def transactionCostMatrix {n : ℕ} (Sigma Lambda : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  marketFisherMatrix (Sigma + Lambda) kappa w

/-- Definitional unfolding of `transactionCostMatrix`. -/
theorem transactionCostMatrix_def {n : ℕ} (Sigma Lambda : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    transactionCostMatrix Sigma Lambda kappa w = marketFisherMatrix (Sigma + Lambda) kappa w :=
  rfl

/-- Additive decomposition of `transactionCostMatrix` as `marketFisherMatrix + Lambda`. -/
theorem transactionCostMatrix_eq_add {n : ℕ} (Sigma Lambda : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    transactionCostMatrix Sigma Lambda kappa w = marketFisherMatrix Sigma kappa w + Lambda := by
  rw [transactionCostMatrix_def, marketFisherMatrix_def, marketFisherMatrix_def]
  abel

/-- Zero market-impact matrix $\Lambda = 0$ recovers `marketFisherMatrix`. -/
@[simp, grind =]
theorem transactionCostMatrix_zero {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    transactionCostMatrix Sigma 0 kappa w = marketFisherMatrix Sigma kappa w := by
  simp [transactionCostMatrix_def]

/-- The induced $(n - 1) \times (n - 1)$ chart matrix $g(u) = J^\top G(w(u)) J$ on the global
simplex chart `simplexChartOpens n`. -/
def inducedChartMatrix {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (simplexJacobian n)ᵀ * G (simplexEmbed n u) * simplexJacobian n

/-- Definitional unfolding of `inducedChartMatrix`. -/
theorem inducedChartMatrix_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    inducedChartMatrix G u =
      (simplexJacobian n)ᵀ * G (simplexEmbed n u) * simplexJacobian n :=
  rfl

/-- Entrywise double-sum expansion of `inducedChartMatrix G u`. -/
theorem inducedChartMatrix_apply {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) (i j : Fin (n - 1)) :
    inducedChartMatrix G u i j =
      ∑ k : Fin n, ∑ l : Fin n,
        simplexJacobian n k i * G (simplexEmbed n u) k l * simplexJacobian n l j := by
  rw [inducedChartMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Additivity of `inducedChartMatrix` in the ambient matrix field `G`. -/
@[simp]
theorem inducedChartMatrix_add {n : ℕ}
    (G₁ G₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    inducedChartMatrix (fun w ↦ G₁ w + G₂ w) u =
      inducedChartMatrix G₁ u + inducedChartMatrix G₂ u := by
  simp [inducedChartMatrix_def, Matrix.mul_add, Matrix.add_mul]

/-- Constant scalar homogeneity of `inducedChartMatrix`. -/
@[simp]
theorem inducedChartMatrix_smul {n : ℕ} (c : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    inducedChartMatrix (fun w ↦ c • G w) u = c • inducedChartMatrix G u := by
  simp [inducedChartMatrix_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Pointwise scalar homogeneity of `inducedChartMatrix` for a scalar field `c`. -/
theorem inducedChartMatrix_smul_fun {n : ℕ} (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    inducedChartMatrix (fun w ↦ c w • G w) u =
      c (simplexEmbed n u) • inducedChartMatrix G u := by
  simp [inducedChartMatrix_def, Matrix.mul_smul, Matrix.smul_mul]

/-- For a constant ambient matrix `M`, `inducedChartMatrix (fun _ ↦ M) u` is independent of `u`. -/
theorem inducedChartMatrix_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    inducedChartMatrix (fun _ ↦ M) u = (simplexJacobian n)ᵀ * M * simplexJacobian n :=
  rfl

/-- Symmetry of `inducedChartMatrix G u` when `G (simplexEmbed n u)` is symmetric. -/
theorem isSymm_inducedChartMatrix {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin (n - 1))} (hG : (G (simplexEmbed n u)).IsSymm) :
    (inducedChartMatrix G u).IsSymm := by
  rw [inducedChartMatrix_def]
  change ((simplexJacobian n)ᵀ * G (simplexEmbed n u) * simplexJacobian n)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hG.eq, Matrix.mul_assoc]

private lemma toEuclideanLin_mul_apply {m k l : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin l) ℝ)
    (v : EuclideanSpace ℝ (Fin l)) :
    Matrix.toEuclideanLin (A * B) v =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_transpose_left {m n : ℕ}
    (J : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (Matrix.toEuclideanLin Jᵀ y) = inner ℝ (Matrix.toEuclideanLin J v) y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic/bilinear form identity relating the induced chart matrix $J^\top G(w(u)) J$ to the
ambient metric matrix $G(w(u))$ along the Jacobian pushforward $J v, J w$. -/
theorem inner_toEuclideanLin_inducedChartMatrix {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v w : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ v (Matrix.toEuclideanLin (inducedChartMatrix G u) w) =
      inner ℝ (Matrix.toEuclideanLin (simplexJacobian n) v)
        (Matrix.toEuclideanLin (G (simplexEmbed n u))
          (Matrix.toEuclideanLin (simplexJacobian n) w)) := by
  rw [inducedChartMatrix_def, Matrix.mul_assoc, toEuclideanLin_mul_apply,
    inner_toEuclideanLin_transpose_left, toEuclideanLin_mul_apply]

/-- `TauCeti.Manifold.matrixBilinearForm` pullback identity for `inducedChartMatrix`. -/
theorem matrixBilinearForm_inducedChartMatrix {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v w : EuclideanSpace ℝ (Fin (n - 1))) :
    TauCeti.Manifold.matrixBilinearForm (inducedChartMatrix G u) v w =
      TauCeti.Manifold.matrixBilinearForm (G (simplexEmbed n u))
        (Matrix.toEuclideanLin (simplexJacobian n) v)
        (Matrix.toEuclideanLin (simplexJacobian n) w) := by
  rw [TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
    TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_inducedChartMatrix]

end RiskMetricMatrices

/-! ### 2. Positive-Definiteness and `C^∞` Regularity on `simplexChartOpens n` -/

section PosDefAndSmoothness

/-- The Fisher–Rao diagonal matrix $\mathrm{diag}(1/w_1, \dots, 1/w_n)$ is positive definite on
strictly positive allocations. -/
theorem fisherDiagMatrix_posDef {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ i, 0 < w i) :
    (fisherDiagMatrix w).PosDef := by
  rw [fisherDiagMatrix_def]
  exact Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (hw i)

/-- The market-plus-concentration matrix `marketFisherMatrix Sigma kappa w` is positive definite
whenever `Sigma.PosDef`, `0 ≤ kappa`, and `∀ i, 0 < w i`. -/
theorem marketFisherMatrix_posDef {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    (marketFisherMatrix Sigma kappa w).PosDef := by
  rw [marketFisherMatrix_def]
  exact hSigma.add_posSemidef ((fisherDiagMatrix_posDef hw).posSemidef.smul hkappa)

/-- The endogenous risk matrix `endoRiskMatrix Sigma kappa eta C w` is positive definite whenever
`Sigma.PosDef`, `0 ≤ kappa`, `0 ≤ eta`, and `∀ i, 0 < w i`. -/
theorem endoRiskMatrix_posDef {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (C : Finset (Fin n × Fin n)) {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    (endoRiskMatrix Sigma kappa eta C w).PosDef := by
  rw [endoRiskMatrix_def]
  exact (marketFisherMatrix_posDef hSigma hkappa hw).smul
    (instabilityPhi_pos_of_nonneg heta fun i ↦ (hw i).le)

/-- The transaction-cost matrix `transactionCostMatrix Sigma Lambda kappa w` is positive definite
when `Sigma.PosDef`, `Lambda.PosSemidef`, `0 ≤ kappa`, and `∀ i, 0 < w i`. -/
theorem transactionCostMatrix_posDef_of_posSemidef {n : ℕ}
    {Sigma Lambda : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (hLambda : Lambda.PosSemidef) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    (transactionCostMatrix Sigma Lambda kappa w).PosDef := by
  rw [transactionCostMatrix_def]
  exact marketFisherMatrix_posDef (hSigma.add_posSemidef hLambda) hkappa hw

/-- The transaction-cost matrix `transactionCostMatrix Sigma Lambda kappa w` is positive definite
when `Sigma.PosDef`, `Lambda.PosDef`, `0 ≤ kappa`, and `∀ i, 0 < w i`. -/
theorem transactionCostMatrix_posDef {n : ℕ} {Sigma Lambda : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (hLambda : Lambda.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 < w i) :
    (transactionCostMatrix Sigma Lambda kappa w).PosDef :=
  transactionCostMatrix_posDef_of_posSemidef hSigma hLambda.posSemidef hkappa hw

/-- Congruence along the injective Jacobian `simplexJacobian n` preserves positive-definiteness:
if `G (simplexEmbed n u)` is `PosDef`, then `inducedChartMatrix G u` is `PosDef`. -/
theorem posDef_inducedChartMatrix {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin (n - 1))}
    (hG : (G (simplexEmbed n u)).PosDef) :
    (inducedChartMatrix G u).PosDef := by
  rw [TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos]
  refine ⟨isSymm_inducedChartMatrix hG.isHermitian, fun v hv ↦ ?_⟩
  rw [inner_toEuclideanLin_inducedChartMatrix]
  have hJv : Matrix.toEuclideanLin (simplexJacobian n) v ≠ 0 := fun h0 ↦
    hv (injective_toEuclideanLin_simplexJacobian n (h0.trans (map_zero _).symm))
  exact ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos _).1 hG).2 _ hJv

/-- For `n ≠ 0`, `0 < kappa`, and `u ∈ simplexChartOpens n`, the pure Fisher–Rao chart matrix
(without any market covariance term) is positive definite. -/
theorem pureFisherChartMatrix_posDef {n : ℕ} [NeZero n] {kappa : ℝ} (hkappa : 0 < kappa)
    {u : EuclideanSpace ℝ (Fin (n - 1))} (hu : u ∈ simplexChartOpens n) :
    (inducedChartMatrix (fun w ↦ kappa • fisherDiagMatrix w) u).PosDef := by
  have hw : ∀ i, 0 < simplexEmbed n u i :=
    (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1
  exact posDef_inducedChartMatrix ((fisherDiagMatrix_posDef hw).smul hkappa)

private theorem contDiff_simplexEmbed_coord {n : ℕ} (k : Fin n) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦ simplexEmbed n u k) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
    (contDiff_simplexEmbed n)

/-- The co-holding sum composed with `simplexEmbed n` is `C^∞` on
`EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem contDiff_coholdingSum_embed {n : ℕ} (C : Finset (Fin n × Fin n)) :
    ContDiff ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦ coholdingSum C (simplexEmbed n u)) := by
  simpa only [coholdingSum_def] using ContDiff.sum fun p _ ↦
    (contDiff_simplexEmbed_coord p.1).mul (contDiff_simplexEmbed_coord p.2)

/-- The instability field $\Phi(w(u))$ is globally `C^∞` on `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem contDiff_instabilityPhi_embed {n : ℕ} (C : Finset (Fin n × Fin n)) (eta : ℝ) :
    ContDiff ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦ instabilityPhi C eta (simplexEmbed n u)) := by
  simpa only [instabilityPhi_def] using
    contDiff_const.add (contDiff_const.mul (contDiff_coholdingSum_embed C))

/-- The instability field $\Phi(w(u))$ is `C^∞` on `simplexChartOpens n`. -/
theorem contDiffOn_instabilityPhi_embed {n : ℕ} (C : Finset (Fin n × Fin n)) (eta : ℝ) :
    ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦ instabilityPhi C eta (simplexEmbed n u))
      (simplexChartOpens n) :=
  (contDiff_instabilityPhi_embed C eta).contDiffOn

/-- The instability field $\Phi(w(x))$ is `C^∞` as a real-valued function on the manifold
`simplexChartOpens n`. -/
theorem contMDiff_instabilityPhi_embed_chart {n : ℕ} (C : Finset (Fin n × Fin n)) (eta : ℝ) :
    ContMDiff (𝓡 (n - 1)) 𝓘(ℝ) ∞
      (fun x : simplexChartOpens n ↦ instabilityPhi C eta (simplexEmbed n x.1)) :=
  (contDiff_instabilityPhi_embed C eta).contMDiff.comp
    (contMDiff_subtype_val (I := 𝓡 (n - 1)) (U := simplexChartOpens n))

/-- Entrywise `ContDiffOn` transfer from an ambient matrix field `G ∘ simplexEmbed n` to
`inducedChartMatrix G`. -/
theorem contDiffOn_inducedChartMatrix {n : ℕ} {m : ℕ∞ω}
    {U : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ k l, ContDiffOn ℝ m (fun u ↦ G (simplexEmbed n u) k l) U)
    (i j : Fin (n - 1)) :
    ContDiffOn ℝ m (fun u ↦ inducedChartMatrix G u i j) U := by
  simp only [inducedChartMatrix_apply]
  exact ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
    (contDiffOn_const.mul (hG k l)).mul contDiffOn_const

/-- Entrywise `ContDiff` transfer from an ambient matrix field `G ∘ simplexEmbed n` to
`inducedChartMatrix G`. -/
theorem contDiff_inducedChartMatrix {n : ℕ} {m : ℕ∞ω}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ k l, ContDiff ℝ m (fun u ↦ G (simplexEmbed n u) k l))
    (i j : Fin (n - 1)) :
    ContDiff ℝ m (fun u ↦ inducedChartMatrix G u i j) := by
  simp only [inducedChartMatrix_apply]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_const.mul (hG k l)).mul contDiff_const

/-- Entrywise `C^∞` smoothness of `fisherDiagMatrix (simplexEmbed n u)` on `simplexChartOpens n`. -/
theorem contDiffOn_fisherDiagMatrix_embed {n : ℕ} [NeZero n] (k l : Fin n) :
    ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦ fisherDiagMatrix (simplexEmbed n u) k l)
      (simplexChartOpens n) := by
  simp only [fisherDiagMatrix_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    exact (contDiff_simplexEmbed_coord k).contDiffOn.inv fun u hu ↦
      ((mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1 k).ne'
  · simp only [hkl, ↓reduceIte]
    exact contDiffOn_const

/-- Entrywise `C^∞` smoothness of `marketFisherMatrix Sigma kappa (simplexEmbed n u)` on
`simplexChartOpens n`. -/
theorem contDiffOn_marketFisherMatrix_embed {n : ℕ} [NeZero n]
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ) (k l : Fin n) :
    ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦
        marketFisherMatrix Sigma kappa (simplexEmbed n u) k l)
      (simplexChartOpens n) := by
  simpa only [marketFisherMatrix_apply, fisherDiagMatrix_apply] using
    contDiffOn_const.add
      (contDiffOn_const.mul (by
        simpa only [fisherDiagMatrix_apply] using contDiffOn_fisherDiagMatrix_embed k l))

/-- Entrywise `C^∞` smoothness of `endoRiskMatrix Sigma kappa eta C (simplexEmbed n u)` on
`simplexChartOpens n`. -/
theorem contDiffOn_endoRiskMatrix_embed {n : ℕ} [NeZero n]
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa eta : ℝ) (C : Finset (Fin n × Fin n))
    (k l : Fin n) :
    ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦
        endoRiskMatrix Sigma kappa eta C (simplexEmbed n u) k l)
      (simplexChartOpens n) := by
  simpa only [endoRiskMatrix_apply] using
    (contDiffOn_instabilityPhi_embed C eta).mul
      (contDiffOn_marketFisherMatrix_embed Sigma kappa k l)

/-- Entrywise `C^∞` smoothness of the induced market-plus-concentration chart matrix on
`simplexChartOpens n`. -/
theorem contDiffOn_inducedChartMatrix_marketFisher {n : ℕ} [NeZero n]
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ) (i j : Fin (n - 1)) :
    ContDiffOn ℝ ∞
      (fun u ↦ inducedChartMatrix (marketFisherMatrix Sigma kappa) u i j)
      (simplexChartOpens n) :=
  contDiffOn_inducedChartMatrix (contDiffOn_marketFisherMatrix_embed Sigma kappa) i j

/-- Entrywise `C^∞` smoothness of the induced endogenous risk chart matrix on
`simplexChartOpens n`. -/
theorem contDiffOn_inducedChartMatrix_endoRisk {n : ℕ} [NeZero n]
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (kappa eta : ℝ) (C : Finset (Fin n × Fin n))
    (i j : Fin (n - 1)) :
    ContDiffOn ℝ ∞
      (fun u ↦ inducedChartMatrix (endoRiskMatrix Sigma kappa eta C) u i j)
      (simplexChartOpens n) :=
  contDiffOn_inducedChartMatrix (contDiffOn_endoRiskMatrix_embed Sigma kappa eta C) i j

/-- Entrywise `C^∞` smoothness of the induced pure Fisher–Rao chart matrix on
`simplexChartOpens n`. -/
theorem contDiffOn_inducedChartMatrix_pureFisher {n : ℕ} [NeZero n] (kappa : ℝ)
    (i j : Fin (n - 1)) :
    ContDiffOn ℝ ∞
      (fun u ↦ inducedChartMatrix (fun w ↦ kappa • fisherDiagMatrix w) u i j)
      (simplexChartOpens n) :=
  contDiffOn_inducedChartMatrix
    (fun k l ↦ contDiffOn_const.mul (contDiffOn_fisherDiagMatrix_embed k l)) i j

/-- Entrywise global `C^∞` smoothness of the constant induced market-only chart matrix. -/
theorem contDiff_inducedChartMatrix_marketOnly {n : ℕ}
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (i j : Fin (n - 1)) :
    ContDiff ℝ ∞ (fun u ↦ inducedChartMatrix (fun _ ↦ Sigma) u i j) :=
  contDiff_inducedChartMatrix (fun _ _ ↦ contDiff_const) i j

/-- Entrywise `C^∞` smoothness of the constant induced market-only chart matrix on
`simplexChartOpens n`. -/
theorem contDiffOn_inducedChartMatrix_marketOnly {n : ℕ}
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (i j : Fin (n - 1)) :
    ContDiffOn ℝ ∞ (fun u ↦ inducedChartMatrix (fun _ ↦ Sigma) u i j) (simplexChartOpens n) :=
  (contDiff_inducedChartMatrix_marketOnly Sigma i j).contDiffOn

/-- Entrywise `C^∞` smoothness of the induced transaction-cost chart matrix on
`simplexChartOpens n`. -/
theorem contDiffOn_inducedChartMatrix_transactionCost {n : ℕ} [NeZero n]
    (Sigma Lambda : Matrix (Fin n) (Fin n) ℝ) (kappa : ℝ) (i j : Fin (n - 1)) :
    ContDiffOn ℝ ∞
      (fun u ↦ inducedChartMatrix (transactionCostMatrix Sigma Lambda kappa) u i j)
      (simplexChartOpens n) :=
  contDiffOn_inducedChartMatrix_marketFisher (Sigma + Lambda) kappa i j

end PosDefAndSmoothness

/-! ### 3. `ContMDiffRiemannianMetric` & `TauCeti.WithMetric` Carriers on `simplexChartOpens n` -/

section SimplexRiemannianMetrics

/-- The `C^∞` market-plus-concentration Riemannian metric on the global simplex chart
`simplexChartOpens n`, induced by $G(w) = \Sigma + \kappa\,\mathrm{diag}(1/w)$. -/
def simplexMarketFisherMetric {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x) :=
  openMatrixRiemannianMetric (simplexChartOpens n)
    (inducedChartMatrix (marketFisherMatrix Sigma kappa))
    (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa)
    (fun _ hu ↦ posDef_inducedChartMatrix
      (marketFisherMatrix_posDef hSigma hkappa
        (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1))

/-- Definitional unfolding of `simplexMarketFisherMetric`. -/
theorem simplexMarketFisherMetric_def {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    simplexMarketFisherMetric hSigma hkappa =
      openMatrixRiemannianMetric (simplexChartOpens n)
        (inducedChartMatrix (marketFisherMatrix Sigma kappa))
        (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa)
        (fun _ hu ↦ posDef_inducedChartMatrix
          (marketFisherMatrix_posDef hSigma hkappa
            (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1)) :=
  rfl

/-- The `C^∞` endogenous risk Riemannian metric on `simplexChartOpens n`, induced by
$G_{\mathrm{endo}}(w) = \Phi(w)(\Sigma + \kappa\,\mathrm{diag}(1/w))$. -/
def simplexEndoMetric {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (C : Finset (Fin n × Fin n)) :
    Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x) :=
  openMatrixRiemannianMetric (simplexChartOpens n)
    (inducedChartMatrix (endoRiskMatrix Sigma kappa eta C))
    (contDiffOn_inducedChartMatrix_endoRisk Sigma kappa eta C)
    (fun _ hu ↦ posDef_inducedChartMatrix
      (endoRiskMatrix_posDef hSigma hkappa heta C
        (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1))

/-- Definitional unfolding of `simplexEndoMetric`. -/
theorem simplexEndoMetric_def {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (C : Finset (Fin n × Fin n)) :
    simplexEndoMetric hSigma hkappa heta C =
      openMatrixRiemannianMetric (simplexChartOpens n)
        (inducedChartMatrix (endoRiskMatrix Sigma kappa eta C))
        (contDiffOn_inducedChartMatrix_endoRisk Sigma kappa eta C)
        (fun _ hu ↦ posDef_inducedChartMatrix
          (endoRiskMatrix_posDef hSigma hkappa heta C
            (mem_openSimplexWeights_iff.mp
              (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1)) :=
  rfl

/-- The `C^∞` pure Fisher–Rao (Shahshahani) Riemannian metric on `simplexChartOpens n` for
`0 < kappa` (with no market covariance term). -/
def simplexPureFisherMetric {n : ℕ} [NeZero n] {kappa : ℝ} (hkappa : 0 < kappa) :
    Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x) :=
  openMatrixRiemannianMetric (simplexChartOpens n)
    (inducedChartMatrix (fun w ↦ kappa • fisherDiagMatrix w))
    (contDiffOn_inducedChartMatrix_pureFisher kappa)
    (fun _ hu ↦ pureFisherChartMatrix_posDef hkappa hu)

/-- Definitional unfolding of `simplexPureFisherMetric`. -/
theorem simplexPureFisherMetric_def {n : ℕ} [NeZero n] {kappa : ℝ} (hkappa : 0 < kappa) :
    simplexPureFisherMetric hkappa =
      openMatrixRiemannianMetric (simplexChartOpens n)
        (inducedChartMatrix (fun w ↦ kappa • fisherDiagMatrix w))
        (contDiffOn_inducedChartMatrix_pureFisher kappa)
        (fun _ hu ↦ pureFisherChartMatrix_posDef hkappa hu) :=
  rfl

/-- The `C^∞` constant market-only Riemannian metric on `simplexChartOpens n`, induced by the
constant covariance matrix $\Sigma$. -/
def simplexMarketOnlyMetric {n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) :
    Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x) :=
  openMatrixRiemannianMetric (simplexChartOpens n)
    (inducedChartMatrix (fun _ ↦ Sigma))
    (contDiffOn_inducedChartMatrix_marketOnly Sigma)
    (fun _ _ ↦ posDef_inducedChartMatrix hSigma)

/-- Definitional unfolding of `simplexMarketOnlyMetric`. -/
theorem simplexMarketOnlyMetric_def {n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) :
    simplexMarketOnlyMetric hSigma =
      openMatrixRiemannianMetric (simplexChartOpens n)
        (inducedChartMatrix (fun _ ↦ Sigma))
        (contDiffOn_inducedChartMatrix_marketOnly Sigma)
        (fun _ _ ↦ posDef_inducedChartMatrix hSigma) :=
  rfl

/-- The `C^∞` quadratic market-impact transaction-cost Riemannian metric on `simplexChartOpens n`,
induced by $(\Sigma + \Lambda) + \kappa\,\mathrm{diag}(1/w)$. -/
def simplexTransactionCostMetric {n : ℕ} [NeZero n]
    {Sigma Lambda : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (hLambda : Lambda.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) ∞ (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x) :=
  openMatrixRiemannianMetric (simplexChartOpens n)
    (inducedChartMatrix (transactionCostMatrix Sigma Lambda kappa))
    (contDiffOn_inducedChartMatrix_transactionCost Sigma Lambda kappa)
    (fun _ hu ↦ posDef_inducedChartMatrix
      (transactionCostMatrix_posDef hSigma hLambda hkappa
        (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1))

/-- Definitional unfolding of `simplexTransactionCostMetric`. -/
theorem simplexTransactionCostMetric_def {n : ℕ} [NeZero n]
    {Sigma Lambda : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (hLambda : Lambda.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    simplexTransactionCostMetric hSigma hLambda hkappa =
      openMatrixRiemannianMetric (simplexChartOpens n)
        (inducedChartMatrix (transactionCostMatrix Sigma Lambda kappa))
        (contDiffOn_inducedChartMatrix_transactionCost Sigma Lambda kappa)
        (fun _ hu ↦ posDef_inducedChartMatrix
          (transactionCostMatrix_posDef hSigma hLambda hkappa
            (mem_openSimplexWeights_iff.mp
              (simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).1)) :=
  rfl

/-- Adding a constant quadratic transaction-cost matrix $\Lambda$ replaces $\Sigma$ by
$\Sigma + \Lambda$ in `simplexMarketFisherMetric`. -/
theorem simplexTransactionCostMetric_eq_marketFisher {n : ℕ} [NeZero n]
    {Sigma Lambda : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (hLambda : Lambda.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    simplexTransactionCostMetric hSigma hLambda hkappa =
      simplexMarketFisherMetric (hSigma.add hLambda) hkappa :=
  rfl

/-- Setting $\kappa = 0$ in `simplexMarketFisherMetric` yields `simplexMarketOnlyMetric`. -/
theorem simplexMarketFisherMetric_kappa_zero {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) :
    simplexMarketFisherMetric hSigma (le_refl 0) = simplexMarketOnlyMetric hSigma := by
  ext x v w
  rw [simplexMarketFisherMetric_def, simplexMarketOnlyMetric_def,
    openMatrixRiemannianMetric_apply, openMatrixRiemannianMetric_apply]
  have hk : marketFisherMatrix Sigma 0 = fun _ ↦ Sigma := by
    funext y
    exact marketFisherMatrix_kappa_zero Sigma y
  simp [hk]

/-- If `kappa = 0`, `simplexMarketFisherMetric hSigma hkappa` equals
`simplexMarketOnlyMetric hSigma`. -/
theorem simplexMarketFisherMetric_eq_marketOnly {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) (hk0 : kappa = 0) :
    simplexMarketFisherMetric hSigma hkappa = simplexMarketOnlyMetric hSigma := by
  subst hk0
  exact simplexMarketFisherMetric_kappa_zero hSigma

/-- **Conformal rescaling law for the endogenous risk metric:** `simplexEndoMetric` equals the
conformal rescaling of `simplexMarketFisherMetric` by the positive $C^\infty$ scalar field
$\Phi(w(u))$. -/
theorem simplexEndoMetric_eq_rescale {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (C : Finset (Fin n × Fin n)) :
    simplexEndoMetric hSigma hkappa heta C =
      (simplexMarketFisherMetric hSigma hkappa).rescale
        (fun x : simplexChartOpens n ↦ instabilityPhi C eta (simplexEmbed n x.1))
        (contMDiff_instabilityPhi_embed_chart C eta)
        (fun x ↦ instabilityPhi_pos_of_mem heta
          (simplexEmbed_mem_openSimplexWeights_iff.mpr x.2)) := by
  ext x v w
  rw [simplexEndoMetric_def, openMatrixRiemannianMetric_inner,
    Bundle.ContMDiffRiemannianMetric.rescale_inner,
    simplexMarketFisherMetric_def, openMatrixRiemannianMetric_inner]
  have heq : endoRiskMatrix Sigma kappa eta C =
      fun y ↦ instabilityPhi C eta y • marketFisherMatrix Sigma kappa y :=
    funext (endoRiskMatrix_def Sigma kappa eta C)
  have hmat : inducedChartMatrix (endoRiskMatrix Sigma kappa eta C) x.1 =
      instabilityPhi C eta (simplexEmbed n x.1) •
        inducedChartMatrix (marketFisherMatrix Sigma kappa) x.1 := by
    rw [heq]
    exact inducedChartMatrix_smul_fun (instabilityPhi C eta) (marketFisherMatrix Sigma kappa) x.1
  rw [hmat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Setting $\eta = 0$ in `simplexEndoMetric` recovers `simplexMarketFisherMetric`. -/
theorem simplexEndoMetric_eta_zero {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) (C : Finset (Fin n × Fin n)) :
    simplexEndoMetric hSigma hkappa (le_refl 0) C =
      simplexMarketFisherMetric hSigma hkappa := by
  rw [simplexEndoMetric_eq_rescale]
  ext x v w
  simp

/-- If `eta = 0`, `simplexEndoMetric hSigma hkappa heta C` equals `simplexMarketFisherMetric`. -/
theorem simplexEndoMetric_eq_marketFisher {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) (he0 : eta = 0)
    (C : Finset (Fin n × Fin n)) :
    simplexEndoMetric hSigma hkappa heta C =
      simplexMarketFisherMetric hSigma hkappa := by
  subst he0
  exact simplexEndoMetric_eta_zero hSigma hkappa C

/-- An empty crowded-pair set reduces `simplexEndoMetric` to `simplexMarketFisherMetric`. -/
theorem simplexEndoMetric_empty {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) :
    simplexEndoMetric hSigma hkappa heta ∅ = simplexMarketFisherMetric hSigma hkappa := by
  rw [simplexEndoMetric_eq_rescale]
  ext x v w
  simp

/-- Setting both $\kappa = 0$ and $\eta = 0$ reduces `simplexEndoMetric` to
`simplexMarketOnlyMetric`. -/
theorem simplexEndoMetric_kappa_zero_eta_zero {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (C : Finset (Fin n × Fin n)) :
    simplexEndoMetric hSigma (le_refl 0) (le_refl 0) C =
      simplexMarketOnlyMetric hSigma :=
  (simplexEndoMetric_eta_zero hSigma (le_refl 0) C).trans
    (simplexMarketFisherMetric_kappa_zero hSigma)

/-- Fiberwise inner product formula for `simplexMarketFisherMetric` via `Matrix.toEuclideanLin`. -/
theorem simplexMarketFisherMetric_inner {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) (x : simplexChartOpens n)
    (v w : TangentSpace (𝓡 (n - 1)) x) :
    (simplexMarketFisherMetric hSigma hkappa).inner x v w =
      inner ℝ
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) x v))
        (Matrix.toEuclideanLin (marketFisherMatrix Sigma kappa (simplexEmbed n x.1))
          (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) x w))) := by
  rw [simplexMarketFisherMetric_def, openMatrixRiemannianMetric_inner_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_inducedChartMatrix]

/-- Fiberwise inner product formula for `simplexEndoMetric` via `Matrix.toEuclideanLin`. -/
theorem simplexEndoMetric_inner {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (C : Finset (Fin n × Fin n)) (x : simplexChartOpens n)
    (v w : TangentSpace (𝓡 (n - 1)) x) :
    (simplexEndoMetric hSigma hkappa heta C).inner x v w =
      inner ℝ
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) x v))
        (Matrix.toEuclideanLin (endoRiskMatrix Sigma kappa eta C (simplexEmbed n x.1))
          (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) x w))) := by
  rw [simplexEndoMetric_def, openMatrixRiemannianMetric_inner_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_inducedChartMatrix]

/-- Fiberwise inner product formula for `simplexPureFisherMetric` via `Matrix.toEuclideanLin`. -/
theorem simplexPureFisherMetric_inner {n : ℕ} [NeZero n] {kappa : ℝ} (hkappa : 0 < kappa)
    (x : simplexChartOpens n) (v w : TangentSpace (𝓡 (n - 1)) x) :
    (simplexPureFisherMetric hkappa).inner x v w =
      kappa * inner ℝ
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) x v))
        (Matrix.toEuclideanLin (fisherDiagMatrix (simplexEmbed n x.1))
          (Matrix.toEuclideanLin (simplexJacobian n)
            (tangentSpaceCastModel (𝓡 (n - 1)) x w))) := by
  rw [simplexPureFisherMetric_def, openMatrixRiemannianMetric_inner_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_inducedChartMatrix, map_smul, LinearMap.smul_apply, inner_smul_right]

/-- Fiberwise inner product formula for `simplexMarketOnlyMetric` via `Matrix.toEuclideanLin`. -/
theorem simplexMarketOnlyMetric_inner {n : ℕ}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (x : simplexChartOpens n) (v w : TangentSpace (𝓡 (n - 1)) x) :
    (simplexMarketOnlyMetric hSigma).inner x v w =
      inner ℝ
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) x v))
        (Matrix.toEuclideanLin Sigma
          (Matrix.toEuclideanLin (simplexJacobian n)
            (tangentSpaceCastModel (𝓡 (n - 1)) x w))) := by
  rw [simplexMarketOnlyMetric_def, openMatrixRiemannianMetric_inner_eq_inner_toEuclideanLin,
    inner_toEuclideanLin_inducedChartMatrix]

section WithMetricInstancesAndReading

private lemma tangentSpaceCastModel_mfderiv_ofWithMetric_chart {d : ℕ} {m : ℕ∞ω}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 d) m (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x))
    (p : TauCeti.WithMetric g) (v : TangentSpace (𝓡 d) p) :
    tangentSpaceCastModel (𝓡 d) p.ofWithMetric
        (mfderiv (𝓡 d) (𝓡 d) TauCeti.WithMetric.ofWithMetric p v) =
      tangentSpaceCastModel (𝓡 d) p v := by
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

section GeneralSimplexChartWithMetric

variable {n : ℕ} {m : ℕ∞ω}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
    (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))

/-- Reading a curve in `TauCeti.WithMetric g` in the global simplex chart recovers its
ambient coordinate curve in `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem writtenInExtChartAt_withMetric_simplexChart
    (γ : ℝ → TauCeti.WithMetric g) (t : ℝ) :
    writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) t γ =
      Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ := by
  funext r
  simp [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

/-- Within-set manifold differentiability of a curve in `TauCeti.WithMetric g` over
`simplexChartOpens n` is equivalent to ambient Fréchet differentiability. -/
theorem mdifferentiableWithinAt_withMetric_simplexChart_iff
    (γ : ℝ → TauCeti.WithMetric g) (s : Set ℝ) (t : ℝ) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) γ s t ↔
      DifferentiableWithinAt ℝ (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t := by
  constructor
  · intro h
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 (n - 1))
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero
        (γ t)).comp_mdifferentiableWithinAt t h
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 (n - 1))
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      (contMDiff_subtype_val.mdifferentiable one_ne_zero _).comp_mdifferentiableWithinAt t h1
    exact mdifferentiableWithinAt_iff_differentiableWithinAt.mp h2
  · intro hd
    have hcont_sub : ContinuousWithinAt (TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hd.continuousWithinAt
    have hcont : ContinuousWithinAt γ s t := by
      simpa [Function.comp_def, TauCeti.WithMetric.toWithMetric_ofWithMetric] using
        (TauCeti.WithMetric.continuous_toWithMetric (g := g)).continuousAt.comp_continuousWithinAt
          hcont_sub
    rw [mdifferentiableWithinAt_iff]
    refine ⟨hcont, ?_⟩
    change DifferentiableWithinAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) t γ) _ _
    rw [writtenInExtChartAt_withMetric_simplexChart]
    simpa [extChartAt] using hd

/-- Smoothness (`C^k`) on `s` of a curve in `TauCeti.WithMetric g` over `simplexChartOpens n`
is equivalent to ambient `ContDiffOn ℝ k` of its coordinate curve. -/
theorem contMDiffOn_withMetric_simplexChart_iff {k : ℕ∞ω}
    (γ : ℝ → TauCeti.WithMetric g) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n - 1)) k γ s ↔
      ContDiffOn ℝ k (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s := by
  rw [← contMDiffOn_iff_contDiffOn]
  constructor
  · intro h
    exact contMDiff_subtype_val.comp_contMDiffOn
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn h)
  · intro h
    have hsub : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n - 1)) k
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s :=
      (TauCeti.ContMDiffOn.subtypeVal_comp_iff (simplexChartOpens n)
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s).mp h
    simpa [Function.comp_def, TauCeti.WithMetric.toWithMetric_ofWithMetric] using
      (TauCeti.WithMetric.contMDiff_toWithMetric (g := g)).comp_contMDiffOn hsub

/-- Lifting a chart curve `c : ℝ → simplexChartOpens n` into `TauCeti.WithMetric g` is `C^k`
on `s` if and only if `Subtype.val ∘ c` is `ContDiffOn ℝ k` on `s`. -/
theorem contMDiffOn_toWithMetric_simplexChart_iff {k : ℕ∞ω}
    (c : ℝ → simplexChartOpens n) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n - 1)) k (TauCeti.WithMetric.toWithMetric g ∘ c) s ↔
      ContDiffOn ℝ k (Subtype.val ∘ c) s := by
  simpa [Function.comp_def] using
    contMDiffOn_withMetric_simplexChart_iff g (TauCeti.WithMetric.toWithMetric g ∘ c) s

/-- Coordinate reading lemma for `mfderivWithin` of a curve in `TauCeti.WithMetric g` over
`simplexChartOpens n`. -/
theorem tangentSpaceCastModel_mfderivWithin_simplexChart
    (γ : ℝ → TauCeti.WithMetric g) (s : Set ℝ) (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    tangentSpaceCastModel (𝓡 (n - 1)) (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n - 1)) γ s t v) =
      fderivWithin ℝ (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t
        (tangentSpaceCastModel 𝓘(ℝ, ℝ) t v) := by
  have hcomp : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) t γ =
      Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ :=
    writtenInExtChartAt_withMetric_simplexChart g γ t
  have hset : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by
    simp [extChartAt]
  by_cases h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 (n - 1)) γ s t
  · simp only [mfderivWithin, h, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    rw [hcomp, hset]
    rfl
  · have h' : ¬ DifferentiableWithinAt ℝ
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t :=
      (mdifferentiableWithinAt_withMetric_simplexChart_iff g γ s t).not.mp h
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt h,
      fderivWithin_zero_of_not_differentiableWithinAt h']
    simp

/-- Coordinate reading lemma for `TauCeti.Manifold.curveVelocityWithin` of a curve in
`TauCeti.WithMetric g` over `simplexChartOpens n`. -/
theorem tangentSpaceCastModel_curveVelocityWithin_simplexChart
    (γ : ℝ → TauCeti.WithMetric g) (s : Set ℝ) (t : ℝ) :
    tangentSpaceCastModel (𝓡 (n - 1)) (γ t)
        (TauCeti.Manifold.curveVelocityWithin (𝓡 (n - 1)) γ s t) =
      derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t := by
  rw [TauCeti.Manifold.curveVelocityWithin_apply]
  change tangentSpaceCastModel (𝓡 (n - 1)) (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n - 1)) γ s t
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (1 : ℝ))) = _
  rw [tangentSpaceCastModel_mfderivWithin_simplexChart g,
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).apply_symm_apply, fderivWithin_derivWithin]

/-- Coordinate reading lemma for `TauCeti.Manifold.curveVelocity` of a curve in
`TauCeti.WithMetric g` over `simplexChartOpens n`. -/
theorem tangentSpaceCastModel_curveVelocity_simplexChart
    (γ : ℝ → TauCeti.WithMetric g) (t : ℝ) :
    tangentSpaceCastModel (𝓡 (n - 1)) (γ t)
        (TauCeti.Manifold.curveVelocity (𝓡 (n - 1)) γ t) =
      deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t := by
  rw [← TauCeti.Manifold.curveVelocityWithin_univ,
    tangentSpaceCastModel_curveVelocityWithin_simplexChart g, derivWithin_univ]

end GeneralSimplexChartWithMetric

section MarketFisherWithMetric

variable {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
  {kappa : ℝ} (hkappa : 0 ≤ kappa)

/-- Regular-space structure on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
instance instRegularSpaceWithMetricSimplexMarketFisher :
    RegularSpace (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isInducing.regularSpace
/-- `T0Space` structure on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
instance instT0SpaceWithMetricSimplexMarketFisher :
    T0Space (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t0Space
/-- Hausdorff (`T2Space`) structure on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
instance instT2SpaceWithMetricSimplexMarketFisher :
    T2Space (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space
/-- Preconnectedness of `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
instance instPreconnectedSpaceWithMetricSimplexMarketFisher :
    PreconnectedSpace (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) :=
  preconnectedSpace_iff_univ.mpr <| by
    simpa only [← (TauCeti.WithMetric.homeomorph _).symm.surjective.range_eq, image_univ] using
      isPreconnected_univ.image _ (TauCeti.WithMetric.homeomorph _).symm.continuous.continuousOn
/-- Connectedness of `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
instance instConnectedSpaceWithMetricSimplexMarketFisher :
    ConnectedSpace (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous
/-- Riemannian distance metric space on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
@[reducible] instance instMetricSpaceWithMetricSimplexMarketFisher :
    MetricSpace (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (n - 1)) _
/-- Riemannian manifold structure on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
instance instIsRiemannianManifoldWithMetricSimplexMarketFisher :
    IsRiemannianManifold (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) := inferInstance

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`
expressed via `Matrix.toEuclideanLin` and `simplexEmbed n`. -/
theorem inner_withMetric_simplexMarketFisherMetric
    (p : TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa))
    (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (marketFisherMatrix Sigma kappa (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w))) := by
  rw [TauCeti.WithMetric.inner_def, simplexMarketFisherMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart]

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`
expressed via `TauCeti.Manifold.matrixBilinearForm` and `simplexEmbed n`. -/
theorem inner_withMetric_simplexMarketFisherMetric_eq_matrixBilinearForm
    (p : TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa))
    (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = TauCeti.Manifold.matrixBilinearForm
      (marketFisherMatrix Sigma kappa (simplexEmbed n p.ofWithMetric.1))
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w)) := by
  rw [inner_withMetric_simplexMarketFisherMetric,
    TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin]

/-- Squared Riemannian norm on `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
theorem norm_sq_withMetric_simplexMarketFisherMetric
    (p : TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa))
    (v : TangentSpace (𝓡 (n - 1)) p) :
    ‖v‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (marketFisherMatrix Sigma kappa (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))) := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_simplexMarketFisherMetric]

/-- Squared Riemannian within-set speed of a curve in
`TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
theorem norm_sq_curveVelocityWithin_withMetric_simplexMarketFisherMetric
    (γ : ℝ → TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) (s : Set ℝ) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocityWithin (𝓡 (n - 1)) γ s t‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n)
        (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t))
      (Matrix.toEuclideanLin (marketFisherMatrix Sigma kappa (simplexEmbed n (γ t).ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t))) := by
  rw [norm_sq_withMetric_simplexMarketFisherMetric,
    tangentSpaceCastModel_curveVelocityWithin_simplexChart]

/-- Squared Riemannian speed of a curve in `TauCeti.WithMetric (simplexMarketFisherMetric ...)`. -/
theorem norm_sq_curveVelocity_withMetric_simplexMarketFisherMetric
    (γ : ℝ → TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 (n - 1)) γ t‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n)
        (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t))
      (Matrix.toEuclideanLin (marketFisherMatrix Sigma kappa (simplexEmbed n (γ t).ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n)
          (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t))) := by
  rw [norm_sq_withMetric_simplexMarketFisherMetric,
    tangentSpaceCastModel_curveVelocity_simplexChart]

end MarketFisherWithMetric

section EndoWithMetric

variable {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
  {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) (C : Finset (Fin n × Fin n))

/-- Regular-space structure on `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
instance instRegularSpaceWithMetricSimplexEndo :
    RegularSpace (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) :=
  (TauCeti.WithMetric.homeomorph _).isInducing.regularSpace
/-- `T0Space` structure on `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
instance instT0SpaceWithMetricSimplexEndo :
    T0Space (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t0Space
/-- Hausdorff (`T2Space`) structure on `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
instance instT2SpaceWithMetricSimplexEndo :
    T2Space (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space
/-- Preconnectedness of `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
instance instPreconnectedSpaceWithMetricSimplexEndo :
    PreconnectedSpace (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) :=
  preconnectedSpace_iff_univ.mpr <| by
    simpa only [← (TauCeti.WithMetric.homeomorph _).symm.surjective.range_eq, image_univ] using
      isPreconnected_univ.image _ (TauCeti.WithMetric.homeomorph _).symm.continuous.continuousOn
/-- Connectedness of `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
instance instConnectedSpaceWithMetricSimplexEndo :
    ConnectedSpace (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) :=
  (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous
/-- Riemannian distance metric space on `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
@[reducible] instance instMetricSpaceWithMetricSimplexEndo :
    MetricSpace (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (n - 1)) _
/-- Riemannian manifold structure on `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
instance instIsRiemannianManifoldWithMetricSimplexEndo :
    IsRiemannianManifold (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) := inferInstance

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (simplexEndoMetric ...)` expressed
via `Matrix.toEuclideanLin` and `simplexEmbed n`. -/
theorem inner_withMetric_simplexEndoMetric
    (p : TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C))
    (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (endoRiskMatrix Sigma kappa eta C (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w))) := by
  rw [TauCeti.WithMetric.inner_def, simplexEndoMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart]

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (simplexEndoMetric ...)` expressed
via `TauCeti.Manifold.matrixBilinearForm` and `simplexEmbed n`. -/
theorem inner_withMetric_simplexEndoMetric_eq_matrixBilinearForm
    (p : TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C))
    (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = TauCeti.Manifold.matrixBilinearForm
      (endoRiskMatrix Sigma kappa eta C (simplexEmbed n p.ofWithMetric.1))
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w)) := by
  rw [inner_withMetric_simplexEndoMetric,
    TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin]

/-- Conformal rescaling factor pulled out of the fiberwise inner product on
`TauCeti.WithMetric (simplexEndoMetric ...)`. -/
theorem inner_withMetric_simplexEndoMetric_eq_phi_mul
    (p : TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C))
    (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = instabilityPhi C eta (simplexEmbed n p.ofWithMetric.1) * inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (marketFisherMatrix Sigma kappa (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w))) := by
  rw [inner_withMetric_simplexEndoMetric, endoRiskMatrix_def, map_smul, LinearMap.smul_apply,
    inner_smul_right]

/-- Squared Riemannian norm on `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
theorem norm_sq_withMetric_simplexEndoMetric
    (p : TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C))
    (v : TangentSpace (𝓡 (n - 1)) p) :
    ‖v‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (endoRiskMatrix Sigma kappa eta C (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))) := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_simplexEndoMetric]

/-- Squared Riemannian within-set speed of a curve in
`TauCeti.WithMetric (simplexEndoMetric ...)`. -/
theorem norm_sq_curveVelocityWithin_withMetric_simplexEndoMetric
    (γ : ℝ → TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) (s : Set ℝ) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocityWithin (𝓡 (n - 1)) γ s t‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n)
        (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t))
      (Matrix.toEuclideanLin
        (endoRiskMatrix Sigma kappa eta C (simplexEmbed n (γ t).ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t))) := by
  rw [norm_sq_withMetric_simplexEndoMetric, tangentSpaceCastModel_curveVelocityWithin_simplexChart]

/-- Squared Riemannian speed of a curve in `TauCeti.WithMetric (simplexEndoMetric ...)`. -/
theorem norm_sq_curveVelocity_withMetric_simplexEndoMetric
    (γ : ℝ → TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 (n - 1)) γ t‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n)
        (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t))
      (Matrix.toEuclideanLin
        (endoRiskMatrix Sigma kappa eta C (simplexEmbed n (γ t).ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n)
          (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t))) := by
  rw [norm_sq_withMetric_simplexEndoMetric, tangentSpaceCastModel_curveVelocity_simplexChart]

end EndoWithMetric

section PureFisherWithMetric

variable {n : ℕ} [NeZero n]

/-- Regular-space structure on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
instance instRegularSpaceWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    RegularSpace (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isInducing.regularSpace
/-- `T0Space` structure on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
instance instT0SpaceWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    T0Space (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t0Space
/-- Hausdorff (`T2Space`) structure on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
instance instT2SpaceWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    T2Space (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space
/-- Preconnectedness of `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
instance instPreconnectedSpaceWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    PreconnectedSpace (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) :=
  preconnectedSpace_iff_univ.mpr <| by
    simpa only [← (TauCeti.WithMetric.homeomorph _).symm.surjective.range_eq, image_univ] using
      isPreconnected_univ.image _ (TauCeti.WithMetric.homeomorph _).symm.continuous.continuousOn
/-- Connectedness of `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
instance instConnectedSpaceWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    ConnectedSpace (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) :=
  (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous
/-- Riemannian distance metric space on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
@[reducible] instance instMetricSpaceWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    MetricSpace (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (n - 1)) _
/-- Riemannian manifold structure on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
instance instIsRiemannianManifoldWithMetricSimplexPureFisher {kappa : ℝ} (hkappa : 0 < kappa) :
    IsRiemannianManifold (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa)) := inferInstance

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
theorem inner_withMetric_simplexPureFisherMetric {kappa : ℝ} (hkappa : 0 < kappa)
    (p : TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa))
    (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = kappa * inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (fisherDiagMatrix (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w))) := by
  rw [TauCeti.WithMetric.inner_def, simplexPureFisherMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart]

/-- Squared Riemannian norm on `TauCeti.WithMetric (simplexPureFisherMetric ...)`. -/
theorem norm_sq_withMetric_simplexPureFisherMetric {kappa : ℝ} (hkappa : 0 < kappa)
    (p : TauCeti.WithMetric (simplexPureFisherMetric (n := n) hkappa))
    (v : TangentSpace (𝓡 (n - 1)) p) :
    ‖v‖ ^ 2 = kappa * inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin (fisherDiagMatrix (simplexEmbed n p.ofWithMetric.1))
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))) := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_simplexPureFisherMetric]

end PureFisherWithMetric

section MarketOnlyWithMetric

variable {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)

/-- Regular-space structure on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
instance instRegularSpaceWithMetricSimplexMarketOnly :
    RegularSpace (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :=
  (TauCeti.WithMetric.homeomorph _).isInducing.regularSpace
/-- `T0Space` structure on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
instance instT0SpaceWithMetricSimplexMarketOnly :
    T0Space (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t0Space
/-- Hausdorff (`T2Space`) structure on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
instance instT2SpaceWithMetricSimplexMarketOnly :
    T2Space (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :=
  (TauCeti.WithMetric.homeomorph _).isEmbedding.t2Space
/-- Preconnectedness of `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
instance instPreconnectedSpaceWithMetricSimplexMarketOnly :
    PreconnectedSpace (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :=
  preconnectedSpace_iff_univ.mpr <| by
    simpa only [← (TauCeti.WithMetric.homeomorph _).symm.surjective.range_eq, image_univ] using
      isPreconnected_univ.image _ (TauCeti.WithMetric.homeomorph _).symm.continuous.continuousOn
/-- Connectedness of `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
instance instConnectedSpaceWithMetricSimplexMarketOnly :
    ConnectedSpace (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :=
  (TauCeti.WithMetric.homeomorph _).symm.surjective.connectedSpace
    (TauCeti.WithMetric.homeomorph _).symm.continuous
/-- Riemannian distance metric space on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
@[reducible] instance instMetricSpaceWithMetricSimplexMarketOnly :
    MetricSpace (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (n - 1)) _
/-- Riemannian manifold structure on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
instance instIsRiemannianManifoldWithMetricSimplexMarketOnly :
    IsRiemannianManifold (𝓡 (n - 1))
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) := inferInstance

/-- Fiberwise Riemannian inner product on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
theorem inner_withMetric_simplexMarketOnlyMetric
    (p : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) (v w : TangentSpace (𝓡 (n - 1)) p) :
    inner ℝ v w = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin Sigma
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p w))) := by
  rw [TauCeti.WithMetric.inner_def, simplexMarketOnlyMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart,
    tangentSpaceCastModel_mfderiv_ofWithMetric_chart]

/-- Squared Riemannian norm on `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
theorem norm_sq_withMetric_simplexMarketOnlyMetric
    (p : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) (v : TangentSpace (𝓡 (n - 1)) p) :
    ‖v‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))
      (Matrix.toEuclideanLin Sigma
        (Matrix.toEuclideanLin (simplexJacobian n) (tangentSpaceCastModel (𝓡 (n - 1)) p v))) := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_simplexMarketOnlyMetric]

/-- Squared Riemannian within-set speed of a curve in
`TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
theorem norm_sq_curveVelocityWithin_withMetric_simplexMarketOnlyMetric
    (γ : ℝ → TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) (s : Set ℝ) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocityWithin (𝓡 (n - 1)) γ s t‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n)
        (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t))
      (Matrix.toEuclideanLin Sigma
        (Matrix.toEuclideanLin (simplexJacobian n)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) s t))) := by
  rw [norm_sq_withMetric_simplexMarketOnlyMetric,
    tangentSpaceCastModel_curveVelocityWithin_simplexChart]

/-- Squared Riemannian speed of a curve in `TauCeti.WithMetric (simplexMarketOnlyMetric ...)`. -/
theorem norm_sq_curveVelocity_withMetric_simplexMarketOnlyMetric
    (γ : ℝ → TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 (n - 1)) γ t‖ ^ 2 = inner ℝ
      (Matrix.toEuclideanLin (simplexJacobian n)
        (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t))
      (Matrix.toEuclideanLin Sigma
        (Matrix.toEuclideanLin (simplexJacobian n)
          (deriv (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) t))) := by
  rw [norm_sq_withMetric_simplexMarketOnlyMetric, tangentSpaceCastModel_curveVelocity_simplexChart]

end MarketOnlyWithMetric

end WithMetricInstancesAndReading

end SimplexRiemannianMetrics

end Papers.arxiv_2609_22459

end
end

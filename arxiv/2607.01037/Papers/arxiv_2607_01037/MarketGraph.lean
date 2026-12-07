module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romina Yalovetzky, Martin J. A. Schuetz,
   Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond, Shauna Sahay, Kishore Perla, Ruben S. Andrist,
   Grant Salton, Helmut G. Katzgraber, Roger Bongiovanni, Niraj Kumar, Rob Otter,
   "Quantum-Informed Portfolio Selection: An End-to-End Pipeline Validated on Trapped-Ion
   Hardware with Real Market Data", arXiv:2607.01037 (v2), https://arxiv.org/abs/2607.01037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Market Graph, Portfolio Selection Problem, and Risk Bounds

Formalization of the financial market-graph construction, the Portfolio Selection Problem as
Maximum Independent Set (PSP-MIS), and portfolio risk upper bounds from Section II (lines
250–289) and Appendix B (lines 878–935) of Yalovetzky et al., arXiv:2607.01037 (v2), under
standard Lean axioms.

## Source Mapping

* Sample covariance estimator $\Sigma = \mathcal{T}^{-1} X X^\top$ (Appendix B, line 880):
  `sampleCovariance`, `sampleCovariance_isHermitian`, `sampleCovariance_posSemidef`.
* Normalized correlation matrix $C = D^{-1/2} \Sigma D^{-1/2}$ with $-1 \le c_{ij} \le 1$
  (Appendix B, lines 881–889, eq. (9)): `correlationCoeff`, `correlationMatrix`,
  `abs_correlationCoeff_le_one`, `correlationCoeff_self`, `correlationMatrix_eq_diag_mul`.
* Thresholded market graph and PSP-MIS equivalence (Section II, lines 255–266; Appendix B,
  lines 891 and 933): `marketGraph`, `covMarketGraph`, `isIndepSet_marketGraph_iff`,
  `isMaximumIndepSet_marketGraph_iff`, `marketGraph_anti`, `indepNum_marketGraph_mono`,
  `isMaximumIndepSet_marketGraph_one_univ`.
* Theorem 1 (`theo:bound_risk`, Appendix B, lines 898–930): `uniformAllocation`,
  `inverseVarianceAllocation`, `uniformAllocation_risk_bound`, `theorem_bound_risk_uniform`,
  `inverseVarianceAllocation_risk_bound`, `theorem_bound_risk_invVar`, and the concrete
  three-asset non-vacuity witness `exists_theorem_bound_risk_witness`.
-/

public section

namespace Papers.arxiv_2607_01037

open Matrix SimpleGraph

/-! ### Sample Covariance Matrix -/

/-- Sample covariance matrix `(1 / |T|) • (X * Xᵀ)` formed from asset return matrix `X`. -/
noncomputable def sampleCovariance {V T : Type*} [Fintype T] (X : Matrix V T ℝ) : Matrix V V ℝ :=
  ((Fintype.card T : ℝ)⁻¹) • (X * Xᵀ)

/-- Definitional expansion of `sampleCovariance`. -/
theorem sampleCovariance_def {V T : Type*} [Fintype T] (X : Matrix V T ℝ) :
    sampleCovariance X = ((Fintype.card T : ℝ)⁻¹) • (X * Xᵀ) := by rfl

/-- Entrywise formula for the sample covariance matrix. -/
@[simp]
theorem sampleCovariance_apply {V T : Type*} [Fintype T] (X : Matrix V T ℝ) (i j : V) :
    sampleCovariance X i j = (Fintype.card T : ℝ)⁻¹ * ∑ t : T, X i t * X j t := by
  simp [sampleCovariance, Matrix.mul_apply]

/-- The sample covariance matrix is symmetric. -/
theorem sampleCovariance_isSymm {V T : Type*} [Fintype T] (X : Matrix V T ℝ) :
    (sampleCovariance X).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The sample covariance matrix is Hermitian. -/
theorem sampleCovariance_isHermitian {V T : Type*} [Fintype T] (X : Matrix V T ℝ) :
    (sampleCovariance X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (sampleCovariance_isSymm X)

/-- The sample covariance matrix is positive semidefinite. -/
theorem sampleCovariance_posSemidef {V T : Type*} [Fintype T] (X : Matrix V T ℝ) :
    (sampleCovariance X).PosSemidef := by
  refine ⟨sampleCovariance_isHermitian X, fun v ↦ ?_⟩
  have hsum :
      (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * sampleCovariance X i j * vj) =
        (Fintype.card T : ℝ)⁻¹ * ∑ t : T, (∑ i ∈ v.support, v i * X i t) ^ 2 := by
    change ∑ i ∈ v.support, ∑ j ∈ v.support,
        v i * sampleCovariance X i j * v j = _
    simp_rw [sampleCovariance_apply]
    have hinner : ∀ i ∈ v.support, ∀ j ∈ v.support,
        v i * ((Fintype.card T : ℝ)⁻¹ * ∑ t : T, X i t * X j t) * v j =
          (Fintype.card T : ℝ)⁻¹ * ∑ t : T, (v i * X i t) * (v j * X j t) := by
      intro i _ j _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    calc ∑ i ∈ v.support, ∑ j ∈ v.support,
            v i * ((Fintype.card T : ℝ)⁻¹ * ∑ t : T, X i t * X j t) * v j
        = ∑ i ∈ v.support, ∑ j ∈ v.support,
            (Fintype.card T : ℝ)⁻¹ * ∑ t : T, (v i * X i t) * (v j * X j t) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hinner i hi j hj
      _ = (Fintype.card T : ℝ)⁻¹ *
            ∑ i ∈ v.support, ∑ j ∈ v.support, ∑ t : T, (v i * X i t) * (v j * X j t) := by
          simp_rw [← Finset.mul_sum]
      _ = (Fintype.card T : ℝ)⁻¹ *
            ∑ i ∈ v.support, ∑ t : T, ∑ j ∈ v.support, (v i * X i t) * (v j * X j t) := by
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (Fintype.card T : ℝ)⁻¹ *
            ∑ t : T, ∑ i ∈ v.support, ∑ j ∈ v.support, (v i * X i t) * (v j * X j t) := by
          congr 1
          exact Finset.sum_comm
      _ = (Fintype.card T : ℝ)⁻¹ * ∑ t : T, (∑ i ∈ v.support, v i * X i t) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Diagonal entries of a real positive semidefinite matrix are nonnegative. -/
theorem posSemidef_diag_nonneg {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.PosSemidef) (i : V) :
    0 ≤ cov i i :=
  hcov.diag_nonneg

/-- Cauchy–Schwarz inequality for entries of a real positive semidefinite matrix:
`(cov i j) ^ 2 ≤ cov i i * cov j j`. -/
theorem posSemidef_sq_le_diag_mul {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.PosSemidef)
    (i j : V) :
    (cov i j) ^ 2 ≤ cov i i * cov j j := by
  have hsub : (cov.submatrix ![i, j] ![i, j]).PosSemidef := hcov.submatrix ![i, j]
  have hsymm : cov j i = cov i j := hcov.isHermitian.isSymm.apply i j
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * cov i i + 2 * a * b * cov i j + b ^ 2 * cov j j := by
    intro a b
    have h0 := hsub.dotProduct_mulVec_nonneg ![a, b]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsymm] at h0
    linarith
  have hjj : 0 ≤ cov j j := hcov.diag_nonneg
  rcases hjj.eq_or_lt with h0 | hpos
  · have hij : cov i j = 0 := by
      by_contra hne
      have h1 := hquad 1 (-(cov i i + 1) / (2 * cov i j))
      rw [← h0] at h1
      have h2 : 1 ^ 2 * cov i i + 2 * 1 * (-(cov i i + 1) / (2 * cov i j)) * cov i j +
          (-(cov i i + 1) / (2 * cov i j)) ^ 2 * 0 = -1 := by
        field_simp
        ring
      linarith
    rw [hij, ← h0]
    norm_num
  · have h1 := hquad (cov j j) (-cov i j)
    nlinarith

/-! ### Normalized Correlation Matrix -/

/-- Normalized correlation coefficient `cov i j / √(cov i i * cov j j)` between assets `i` and
`j`. -/
noncomputable def correlationCoeff {V : Type*} (cov : Matrix V V ℝ) (i j : V) : ℝ :=
  cov i j / Real.sqrt (cov i i * cov j j)

/-- Definitional expansion of `correlationCoeff`. -/
theorem correlationCoeff_def {V : Type*} (cov : Matrix V V ℝ) (i j : V) :
    correlationCoeff cov i j = cov i j / Real.sqrt (cov i i * cov j j) := by rfl

/-- Normalized correlation matrix associated with a covariance matrix `cov`. -/
noncomputable def correlationMatrix {V : Type*} (cov : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of (correlationCoeff cov)

/-- Definitional expansion of `correlationMatrix`. -/
theorem correlationMatrix_def {V : Type*} (cov : Matrix V V ℝ) :
    correlationMatrix cov = Matrix.of (correlationCoeff cov) := by rfl

/-- Entrywise evaluation of `correlationMatrix`. -/
@[simp]
theorem correlationMatrix_apply {V : Type*} (cov : Matrix V V ℝ) (i j : V) :
    correlationMatrix cov i j = correlationCoeff cov i j := by rfl

/-- Symmetry of normalized correlation coefficients for a symmetric covariance matrix. -/
theorem correlationCoeff_symm {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.IsSymm) (i j : V) :
    correlationCoeff cov i j = correlationCoeff cov j i := by
  rw [correlationCoeff_def, correlationCoeff_def, hcov.apply j i, mul_comm (cov i i) (cov j j)]

/-- The correlation matrix of a symmetric covariance matrix is symmetric. -/
theorem correlationMatrix_isSymm {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.IsSymm) :
    (correlationMatrix cov).IsSymm := by
  ext i j
  exact correlationCoeff_symm hcov j i

/-- Normalized correlations of a positive semidefinite covariance matrix with positive diagonal
entries satisfy `|c_{i,j}| ≤ 1`. -/
theorem abs_correlationCoeff_le_one {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.PosSemidef)
    {i j : V} (hi : 0 < cov i i) (hj : 0 < cov j j) :
    |correlationCoeff cov i j| ≤ 1 := by
  have hsqrt : 0 < Real.sqrt (cov i i * cov j j) := Real.sqrt_pos.mpr (mul_pos hi hj)
  rw [correlationCoeff_def, abs_div, abs_of_pos hsqrt, div_le_one hsqrt]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact posSemidef_sq_le_diag_mul hcov i j)

/-- Normalized correlations lie in the closed interval `[-1, 1]`. -/
theorem correlationCoeff_mem_Icc {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.PosSemidef)
    {i j : V} (hi : 0 < cov i i) (hj : 0 < cov j j) :
    -1 ≤ correlationCoeff cov i j ∧ correlationCoeff cov i j ≤ 1 :=
  abs_le.mp (abs_correlationCoeff_le_one hcov hi hj)

/-- The self-correlation of an asset with strictly positive variance equals `1`. -/
theorem correlationCoeff_self {V : Type*} {cov : Matrix V V ℝ} {i : V} (hi : 0 < cov i i) :
    correlationCoeff cov i i = 1 := by
  rw [correlationCoeff_def, Real.sqrt_mul_self hi.le, div_self hi.ne']

/-- Matrix factorization `C = D^{-1/2} Σ D^{-1/2}` of the normalized correlation matrix when all
diagonal variances are strictly positive. -/
theorem correlationMatrix_eq_diag_mul {V : Type*} [Fintype V] [DecidableEq V]
    {cov : Matrix V V ℝ} (hdiag : ∀ i, 0 < cov i i) :
    correlationMatrix cov =
      Matrix.diagonal (fun i ↦ (Real.sqrt (cov i i))⁻¹) * cov *
        Matrix.diagonal (fun i ↦ (Real.sqrt (cov i i))⁻¹) := by
  ext i j
  simp only [correlationMatrix_apply, correlationCoeff_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rw [Real.sqrt_mul (hdiag i).le (cov j j), div_eq_mul_inv, mul_inv]
  ring

/-! ### Thresholded Market Graph and PSP-MIS Formulation -/

/-- Thresholded market graph on assets `V`: distinct assets `i` and `j` are adjacent iff
`lam < |C i j|`. -/
def marketGraph {V : Type*} (C : Matrix V V ℝ) (hC : C.IsSymm) (lam : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ lam < |C i j|
  symm := ⟨fun i j ⟨hne, hlt⟩ ↦ ⟨hne.symm, by rw [hC.apply i j]; exact hlt⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `marketGraph`. -/
@[simp]
theorem marketGraph_adj {V : Type*} (C : Matrix V V ℝ) (hC : C.IsSymm) (lam : ℝ) (i j : V) :
    (marketGraph C hC lam).Adj i j ↔ i ≠ j ∧ lam < |C i j| := by rfl

/-- Thresholded market graph constructed directly from a symmetric covariance matrix `cov` via
its normalized correlation matrix. -/
noncomputable def covMarketGraph {V : Type*} (cov : Matrix V V ℝ) (hcov : cov.IsSymm) (lam : ℝ) :
    SimpleGraph V :=
  marketGraph (correlationMatrix cov) (correlationMatrix_isSymm hcov) lam

/-- Definitional expansion of `covMarketGraph`. -/
theorem covMarketGraph_def {V : Type*} (cov : Matrix V V ℝ) (hcov : cov.IsSymm) (lam : ℝ) :
    covMarketGraph cov hcov lam =
      marketGraph (correlationMatrix cov) (correlationMatrix_isSymm hcov) lam := by rfl

/-- Adjacency characterization for `covMarketGraph`. -/
@[simp]
theorem covMarketGraph_adj {V : Type*} (cov : Matrix V V ℝ) (hcov : cov.IsSymm) (lam : ℝ)
    (i j : V) :
    (covMarketGraph cov hcov lam).Adj i j ↔ i ≠ j ∧ lam < |correlationCoeff cov i j| := by rfl

/-- Independent sets of `marketGraph C hC lam` are precisely asset baskets whose distinct pairs
have absolute correlation at most `lam`. -/
theorem isIndepSet_marketGraph_iff {V : Type*} {C : Matrix V V ℝ} (hC : C.IsSymm) {lam : ℝ}
    {S : Set V} :
    (marketGraph C hC lam).IsIndepSet S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |C i j| ≤ lam := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h i hi j hj hne
    have hnot : ¬(marketGraph C hC lam).Adj i j := h hi hj hne
    rw [marketGraph_adj] at hnot
    push Not at hnot
    exact hnot hne
  · intro h i hi j hj hne hadj
    rw [marketGraph_adj] at hadj
    exact (not_lt_of_ge (h i hi j hj hne)) hadj.2

/-- Independent-set characterization for `covMarketGraph`. -/
theorem isIndepSet_covMarketGraph_iff {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.IsSymm)
    {lam : ℝ} {S : Set V} :
    (covMarketGraph cov hcov lam).IsIndepSet S ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |correlationCoeff cov i j| ≤ lam :=
  isIndepSet_marketGraph_iff (correlationMatrix_isSymm hcov)

/-- Equivalence between solving the Portfolio Selection Problem (PSP) and finding a Maximum
Independent Set (MIS) of the thresholded market graph. -/
theorem isMaximumIndepSet_marketGraph_iff {V : Type*} [Finite V] {C : Matrix V V ℝ}
    (hC : C.IsSymm) {lam : ℝ} {S : Finset V} :
    (marketGraph C hC lam).IsMaximumIndepSet S ↔
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → |C i j| ≤ lam) ∧
        ∀ T : Finset V, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → |C i j| ≤ lam) → T.card ≤ S.card := by
  constructor
  · intro hS
    exact ⟨(isIndepSet_marketGraph_iff hC).mp hS.isIndepSet,
      fun T hT ↦ hS.maximum T ((isIndepSet_marketGraph_iff hC).mpr hT)⟩
  · rintro ⟨hS, hmax⟩
    exact ⟨(isIndepSet_marketGraph_iff hC).mpr hS,
      fun T hT ↦ hmax T ((isIndepSet_marketGraph_iff hC).mp hT)⟩

/-- Increasing the correlation threshold removes edges from the market graph. -/
theorem marketGraph_anti {V : Type*} {C : Matrix V V ℝ} (hC : C.IsSymm) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) :
    marketGraph C hC lam₂ ≤ marketGraph C hC lam₁ :=
  fun _ _ ⟨hne, hlt⟩ ↦ ⟨hne, lt_of_le_of_lt h hlt⟩

/-- The independence number of the market graph is monotone nondecreasing in the threshold
`lam`. -/
theorem indepNum_marketGraph_mono {V : Type*} [Finite V] {C : Matrix V V ℝ} (hC : C.IsSymm)
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    (marketGraph C hC lam₁).indepNum ≤ (marketGraph C hC lam₂).indepNum := by
  obtain ⟨S, hS⟩ := (marketGraph C hC lam₁).maximumIndepSet_exists
  rw [← (marketGraph C hC lam₁).maximumIndepSet_card_eq_indepNum S hS]
  have hS₂ : (marketGraph C hC lam₂).IsIndepSet (S : Set V) := by
    rw [isIndepSet_marketGraph_iff]
    intro i hi j hj hne
    exact ((isIndepSet_marketGraph_iff hC).mp hS.isIndepSet i hi j hj hne).trans h
  exact hS₂.card_le_indepNum

/-- When all entries satisfy `|C i j| ≤ 1` and `1 ≤ lam`, the market graph has no edges. -/
theorem marketGraph_eq_bot_of_le_one {V : Type*} {C : Matrix V V ℝ} (hC : C.IsSymm) {lam : ℝ}
    (hC1 : ∀ i j, |C i j| ≤ 1) (hlam : 1 ≤ lam) :
    marketGraph C hC lam = ⊥ := by
  ext i j
  simp only [marketGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_lt]
  intro _
  exact (hC1 i j).trans hlam

/-- When all correlations satisfy `|C i j| ≤ 1` and `1 ≤ lam`, the full asset universe
`Finset.univ` is the unique Maximum Independent Set of the market graph. -/
theorem isMaximumIndepSet_marketGraph_one_univ {V : Type*} [Fintype V] {C : Matrix V V ℝ}
    (hC : C.IsSymm) {lam : ℝ} (hC1 : ∀ i j, |C i j| ≤ 1) (hlam : 1 ≤ lam) :
    (marketGraph C hC lam).IsMaximumIndepSet Finset.univ ∧
      ∀ S : Finset V, (marketGraph C hC lam).IsMaximumIndepSet S → S = Finset.univ := by
  have hbot : marketGraph C hC lam = ⊥ := marketGraph_eq_bot_of_le_one hC hC1 hlam
  have huniv_ind : (marketGraph C hC lam).IsIndepSet ((Finset.univ : Finset V) : Set V) := by
    rw [hbot, SimpleGraph.isIndepSet_iff]
    intro _ _ _ _ _
    simp
  have huniv_mis : (marketGraph C hC lam).IsMaximumIndepSet Finset.univ :=
    ⟨huniv_ind, fun T _ ↦ Finset.card_le_univ T⟩
  refine ⟨huniv_mis, fun S hS ↦ ?_⟩
  have hcard : Fintype.card V ≤ S.card := by
    simpa [Finset.card_univ] using hS.maximum Finset.univ huniv_ind
  exact Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hcard)

/-- When all entries satisfy `|C i j| ≤ 1` and `1 ≤ lam`, the independence number equals the total
number of assets `Fintype.card V`. -/
theorem indepNum_marketGraph_of_le_one {V : Type*} [Fintype V] {C : Matrix V V ℝ}
    (hC : C.IsSymm) {lam : ℝ} (hC1 : ∀ i j, |C i j| ≤ 1) (hlam : 1 ≤ lam) :
    (marketGraph C hC lam).indepNum = Fintype.card V := by
  have hmis := (isMaximumIndepSet_marketGraph_one_univ hC hC1 hlam).1
  rw [← (marketGraph C hC lam).maximumIndepSet_card_eq_indepNum Finset.univ hmis,
    Finset.card_univ]

/-! ### Portfolio Allocations and Risk Bounds -/

/-- Uniform portfolio allocation supported on an asset basket `S`: weight `1 / |S|` on `i ∈ S`
and `0` outside `S`. -/
noncomputable def uniformAllocation {V : Type*} [DecidableEq V] (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then (S.card : ℝ)⁻¹ else 0

/-- Definitional expansion of `uniformAllocation`. -/
theorem uniformAllocation_def {V : Type*} [DecidableEq V] (S : Finset V) :
    uniformAllocation S = fun i ↦ if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `uniformAllocation`. -/
@[simp]
theorem uniformAllocation_apply {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    uniformAllocation S i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by rfl

/-- Uniform allocation weights are nonnegative. -/
theorem uniformAllocation_nonneg {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    0 ≤ uniformAllocation S i := by
  simp only [uniformAllocation_apply]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Uniform allocation weights over a nonempty basket sum to `1`. -/
theorem sum_uniformAllocation {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) :
    ∑ i : V, uniformAllocation S i = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  calc ∑ i : V, uniformAllocation S i
      = ∑ i ∈ S, (S.card : ℝ)⁻¹ := by simp [uniformAllocation_apply, Finset.sum_ite_mem]
    _ = (S.card : ℝ) * (S.card : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ hcard

/-- Inverse-variance portfolio allocation supported on an asset basket `S`: weight
`(cov i i)⁻¹ / ∑ k ∈ S, (cov k k)⁻¹` on `i ∈ S` and `0` outside `S`. -/
noncomputable def inverseVarianceAllocation {V : Type*} [DecidableEq V] (cov : Matrix V V ℝ)
    (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then (cov i i)⁻¹ / ∑ k ∈ S, (cov k k)⁻¹ else 0

/-- Definitional expansion of `inverseVarianceAllocation`. -/
theorem inverseVarianceAllocation_def {V : Type*} [DecidableEq V] (cov : Matrix V V ℝ)
    (S : Finset V) :
    inverseVarianceAllocation cov S =
      fun i ↦ if i ∈ S then (cov i i)⁻¹ / ∑ k ∈ S, (cov k k)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `inverseVarianceAllocation`. -/
@[simp]
theorem inverseVarianceAllocation_apply {V : Type*} [DecidableEq V] (cov : Matrix V V ℝ)
    (S : Finset V) (i : V) :
    inverseVarianceAllocation cov S i =
      if i ∈ S then (cov i i)⁻¹ / ∑ k ∈ S, (cov k k)⁻¹ else 0 := by rfl

/-- Inverse-variance allocation weights are nonnegative when all basket variances are
nonnegative. -/
theorem inverseVarianceAllocation_nonneg {V : Type*} [DecidableEq V] {cov : Matrix V V ℝ}
    {S : Finset V} (hdiag : ∀ i ∈ S, 0 ≤ cov i i) (i : V) :
    0 ≤ inverseVarianceAllocation cov S i := by
  simp only [inverseVarianceAllocation_apply]
  split_ifs with hi
  · exact div_nonneg (inv_nonneg.mpr (hdiag i hi))
      (Finset.sum_nonneg fun k hk ↦ inv_nonneg.mpr (hdiag k hk))
  · exact le_rfl

/-- Inverse-variance allocation weights over a nonempty basket with positive variances sum to
`1`. -/
theorem sum_inverseVarianceAllocation {V : Type*} [Fintype V] [DecidableEq V]
    {cov : Matrix V V ℝ} {S : Finset V} (hS : S.Nonempty) (hdiag : ∀ i ∈ S, 0 < cov i i) :
    ∑ i : V, inverseVarianceAllocation cov S i = 1 := by
  have hZpos : 0 < ∑ k ∈ S, (cov k k)⁻¹ :=
    Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hdiag k hk)) hS
  calc ∑ i : V, inverseVarianceAllocation cov S i
      = ∑ i ∈ S, (cov i i)⁻¹ / ∑ k ∈ S, (cov k k)⁻¹ := by
        simp [inverseVarianceAllocation_apply, Finset.sum_ite_mem]
    _ = (∑ i ∈ S, (cov i i)⁻¹) / ∑ k ∈ S, (cov k k)⁻¹ := by rw [← Finset.sum_div]
    _ = 1 := div_self hZpos.ne'

private lemma sqrt_mul_le_avg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_mul ha b]
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have ha' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith

private lemma sum_offdiag_avg {V : Type*} [DecidableEq V] (S : Finset V) (f : V → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, (f i + f j) / 2 = ((S.card : ℝ) - 1) * ∑ i ∈ S, f i := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S.erase i, f i = ((S.card : ℝ) - 1) * ∑ i ∈ S, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
      Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hi⟩), Nat.cast_one]
  have h2 : ∑ i ∈ S, ∑ j ∈ S.erase i, f j = ((S.card : ℝ) - 1) * ∑ i ∈ S, f i := by
    calc ∑ i ∈ S, ∑ j ∈ S.erase i, f j
        = ∑ i ∈ S, ((∑ j ∈ S, f j) - f i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [eq_sub_iff_add_eq, add_comm, Finset.add_sum_erase S f hi]
      _ = (S.card : ℝ) * (∑ j ∈ S, f j) - ∑ i ∈ S, f i := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = ((S.card : ℝ) - 1) * ∑ i ∈ S, f i := by ring
  calc ∑ i ∈ S, ∑ j ∈ S.erase i, (f i + f j) / 2
      = (∑ i ∈ S, ∑ j ∈ S.erase i, f i + ∑ i ∈ S, ∑ j ∈ S.erase i, f j) / 2 := by
        simp_rw [← Finset.sum_div, ← Finset.sum_add_distrib]
    _ = ((S.card : ℝ) - 1) * ∑ i ∈ S, f i := by rw [h1, h2]; ring

private lemma dotProduct_mulVec_of_support {V : Type*} [Fintype V] [DecidableEq V]
    (cov : Matrix V V ℝ) (S : Finset V) (w : V → ℝ) (hsupp : ∀ i, i ∉ S → w i = 0) :
    dotProduct w (cov.mulVec w) =
      ∑ i ∈ S, w i ^ 2 * cov i i + ∑ i ∈ S, ∑ j ∈ S.erase i, w i * w j * cov i j := by
  have hfull : dotProduct w (cov.mulVec w) = ∑ i ∈ S, ∑ j ∈ S, w i * w j * cov i j := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hsupp i hi])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hsupp j hj]),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfull, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase S (fun j ↦ w i * w j * cov i j) hi, sq]

private lemma cov_le_of_indepSet {V : Type*} {cov : Matrix V V ℝ} (hcov : cov.IsSymm) {lam : ℝ}
    {S : Finset V} (hdiag : ∀ i ∈ S, 0 < cov i i)
    (hind : (covMarketGraph cov hcov lam).IsIndepSet (S : Set V))
    {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    cov i j ≤ lam * Real.sqrt (cov i i * cov j j) := by
  have hle : correlationCoeff cov i j ≤ lam :=
    (le_abs_self _).trans ((isIndepSet_covMarketGraph_iff hcov).mp hind i hi j hj hne)
  have hsqrt : 0 < Real.sqrt (cov i i * cov j j) :=
    Real.sqrt_pos.mpr (mul_pos (hdiag i hi) (hdiag j hj))
  rwa [correlationCoeff_def, div_le_iff₀ hsqrt] at hle

/-- Portfolio risk upper bound for the uniform allocation on any independent set `S` of the
thresholded market graph `covMarketGraph cov hcov lam`. -/
theorem uniformAllocation_risk_bound {V : Type*} [Fintype V] [DecidableEq V]
    {cov : Matrix V V ℝ} (hcov : cov.IsSymm) {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V}
    (hS_ne : S.Nonempty) (hdiag : ∀ i ∈ S, 0 < cov i i)
    (hind : (covMarketGraph cov hcov lam).IsIndepSet (S : Set V)) :
    dotProduct (uniformAllocation S) (cov.mulVec (uniformAllocation S)) ≤
      ((1 - lam + lam * (S.card : ℝ)) / (S.card : ℝ) ^ 2) * ∑ i ∈ S, cov i i := by
  have hsupp : ∀ i, i ∉ S → uniformAllocation S i = 0 := fun i hi ↦ by
    simp [uniformAllocation_apply, hi]
  rw [dotProduct_mulVec_of_support cov S (uniformAllocation S) hsupp]
  have hdiag_sum :
      ∑ i ∈ S, uniformAllocation S i ^ 2 * cov i i = ((S.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ S, cov i i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [uniformAllocation_apply, hi, inv_pow]
  have hoff_eq :
      ∑ i ∈ S, ∑ j ∈ S.erase i, uniformAllocation S i * uniformAllocation S j * cov i j =
        ((S.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    simp only [uniformAllocation_apply, hi, hjS, ↓reduceIte]
    ring
  have hoff_le :
      ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j ≤ lam * ((S.card : ℝ) - 1) * ∑ i ∈ S, cov i i := by
    calc ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j
        ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, lam * ((cov i i + cov j j) / 2) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hjS : j ∈ S := Finset.mem_of_mem_erase hj
          exact (cov_le_of_indepSet hcov hdiag hind hi hjS (Finset.ne_of_mem_erase hj).symm).trans
            (mul_le_mul_of_nonneg_left
              (sqrt_mul_le_avg (hdiag i hi).le (hdiag j hjS).le) hlam)
      _ = lam * ∑ i ∈ S, ∑ j ∈ S.erase i, (cov i i + cov j j) / 2 := by simp_rw [← Finset.mul_sum]
      _ = lam * ((S.card : ℝ) - 1) * ∑ i ∈ S, cov i i := by
          rw [sum_offdiag_avg S (fun i ↦ cov i i), mul_assoc]
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  rw [hdiag_sum, hoff_eq, ← mul_add]
  calc ((S.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S, cov i i + ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j)
      ≤ ((S.card : ℝ) ^ 2)⁻¹ *
          (∑ i ∈ S, cov i i + lam * ((S.card : ℝ) - 1) * ∑ i ∈ S, cov i i) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hoff_le _) (by positivity)
    _ = ((1 - lam + lam * (S.card : ℝ)) / (S.card : ℝ) ^ 2) * ∑ i ∈ S, cov i i := by
        field_simp
        ring

/-- Portfolio risk upper bound for the uniform allocation on a Maximum Independent Set `S` of the
thresholded market graph associated with a positive semidefinite covariance matrix `cov`. -/
theorem theorem_bound_risk_uniform {V : Type*} [Fintype V] [DecidableEq V]
    {cov : Matrix V V ℝ} (hcov : cov.PosSemidef) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {S : Finset V} (hS_ne : S.Nonempty) (hdiag : ∀ i, 0 < cov i i)
    (hS : (covMarketGraph cov hcov.isHermitian.isSymm lam).IsMaximumIndepSet S) :
    dotProduct (uniformAllocation S) (cov.mulVec (uniformAllocation S)) ≤
      ((1 - lam + lam * (S.card : ℝ)) / (S.card : ℝ) ^ 2) * ∑ i ∈ S, cov i i :=
  uniformAllocation_risk_bound hcov.isHermitian.isSymm hlam.1 hS_ne (fun i _ ↦ hdiag i)
    hS.isIndepSet

/-- Portfolio risk upper bound for the inverse-variance allocation on any independent set `S` of
the thresholded market graph `covMarketGraph cov hcov lam`. -/
theorem inverseVarianceAllocation_risk_bound {V : Type*} [Fintype V] [DecidableEq V]
    {cov : Matrix V V ℝ} (hcov : cov.IsSymm) {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V}
    (hS_ne : S.Nonempty) (hdiag : ∀ i ∈ S, 0 < cov i i)
    (hind : (covMarketGraph cov hcov lam).IsIndepSet (S : Set V)) :
    dotProduct (inverseVarianceAllocation cov S) (cov.mulVec (inverseVarianceAllocation cov S)) ≤
      (1 - lam + lam * (S.card : ℝ)) / ∑ i ∈ S, (cov i i)⁻¹ := by
  set Z : ℝ := ∑ k ∈ S, (cov k k)⁻¹ with hZ_def
  have hZpos : 0 < Z := Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hdiag k hk)) hS_ne
  have hZ_ne : Z ≠ 0 := hZpos.ne'
  have hsupp : ∀ i, i ∉ S → inverseVarianceAllocation cov S i = 0 := fun i hi ↦ by
    simp [inverseVarianceAllocation_apply, hi]
  rw [dotProduct_mulVec_of_support cov S (inverseVarianceAllocation cov S) hsupp]
  have hdiag_sum :
      ∑ i ∈ S, inverseVarianceAllocation cov S i ^ 2 * cov i i = (Z ^ 2)⁻¹ * Z := by
    rw [hZ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [inverseVarianceAllocation_apply, hi, ↓reduceIte, ← hZ_def]
    have hi_ne : cov i i ≠ 0 := (hdiag i hi).ne'
    field_simp
  have hoff_eq :
      ∑ i ∈ S, ∑ j ∈ S.erase i,
          inverseVarianceAllocation cov S i * inverseVarianceAllocation cov S j * cov i j =
        (Z ^ 2)⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j / (cov i i * cov j j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    simp only [inverseVarianceAllocation_apply, hi, hjS, ↓reduceIte, ← hZ_def]
    have hi_ne : cov i i ≠ 0 := (hdiag i hi).ne'
    have hj_ne : cov j j ≠ 0 := (hdiag j hjS).ne'
    field_simp
  have hoff_le :
      ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j / (cov i i * cov j j) ≤
        lam * ((S.card : ℝ) - 1) * Z := by
    calc ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j / (cov i i * cov j j)
        ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, lam * (((cov i i)⁻¹ + (cov j j)⁻¹) / 2) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hjS : j ∈ S := Finset.mem_of_mem_erase hj
          have hprod : 0 < cov i i * cov j j := mul_pos (hdiag i hi) (hdiag j hjS)
          have hcov_le := cov_le_of_indepSet hcov hdiag hind hi hjS
            (Finset.ne_of_mem_erase hj).symm
          have hstep1 :
              cov i j / (cov i i * cov j j) ≤ lam * Real.sqrt ((cov i i)⁻¹ * (cov j j)⁻¹) := by
            have hdiv := div_le_div_of_nonneg_right hcov_le hprod.le
            have hsq_eq :
                lam * Real.sqrt (cov i i * cov j j) / (cov i i * cov j j) =
                  lam * Real.sqrt ((cov i i)⁻¹ * (cov j j)⁻¹) := by
              rw [← mul_inv, Real.sqrt_inv, mul_div_assoc]
              congr 1
              have hsp : 0 < Real.sqrt (cov i i * cov j j) := Real.sqrt_pos.mpr hprod
              rw [div_eq_iff hprod.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hsp.ne',
                Real.mul_self_sqrt hprod.le]
            rwa [hsq_eq] at hdiv
          exact hstep1.trans
            (mul_le_mul_of_nonneg_left
              (sqrt_mul_le_avg (inv_nonneg.mpr (hdiag i hi).le)
                (inv_nonneg.mpr (hdiag j hjS).le)) hlam)
      _ = lam * ∑ i ∈ S, ∑ j ∈ S.erase i, ((cov i i)⁻¹ + (cov j j)⁻¹) / 2 := by
          simp_rw [← Finset.mul_sum]
      _ = lam * ((S.card : ℝ) - 1) * Z := by
          rw [sum_offdiag_avg S (fun i ↦ (cov i i)⁻¹), ← hZ_def, mul_assoc]
  rw [hdiag_sum, hoff_eq, ← mul_add]
  calc (Z ^ 2)⁻¹ * (Z + ∑ i ∈ S, ∑ j ∈ S.erase i, cov i j / (cov i i * cov j j))
      ≤ (Z ^ 2)⁻¹ * (Z + lam * ((S.card : ℝ) - 1) * Z) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hoff_le _) (by positivity)
    _ = (1 - lam + lam * (S.card : ℝ)) / Z := by
        field_simp
        ring

/-- Portfolio risk upper bound for the inverse-variance allocation on a Maximum Independent Set
`S` of the thresholded market graph associated with a positive semidefinite covariance matrix
`cov`. -/
theorem theorem_bound_risk_invVar {V : Type*} [Fintype V] [DecidableEq V]
    {cov : Matrix V V ℝ} (hcov : cov.PosSemidef) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {S : Finset V} (hS_ne : S.Nonempty) (hdiag : ∀ i, 0 < cov i i)
    (hS : (covMarketGraph cov hcov.isHermitian.isSymm lam).IsMaximumIndepSet S) :
    dotProduct (inverseVarianceAllocation cov S) (cov.mulVec (inverseVarianceAllocation cov S)) ≤
      (1 - lam + lam * (S.card : ℝ)) / ∑ i ∈ S, (cov i i)⁻¹ :=
  inverseVarianceAllocation_risk_bound hcov.isHermitian.isSymm hlam.1 hS_ne (fun i _ ↦ hdiag i)
    hS.isIndepSet

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness on three assets: there exist a non-diagonal positive semidefinite
covariance matrix `cov` with strictly positive distinct variances, a threshold `lam ∈ [0, 1]`,
and a nonempty Maximum Independent Set `S` of size `2` in a nontrivial market graph (having both
an edge and a non-edge between distinct assets) satisfying all hypotheses of both risk-bound
theorems simultaneously. -/
theorem exists_theorem_bound_risk_witness :
    ∃ (cov : Matrix (Fin 3) (Fin 3) ℝ) (hcov : cov.PosSemidef) (lam : ℝ) (S : Finset (Fin 3)),
      0 ≤ lam ∧ lam ≤ 1 ∧ S.Nonempty ∧ (∀ i, 0 < cov i i) ∧
        (covMarketGraph cov hcov.isHermitian.isSymm lam).IsMaximumIndepSet S ∧
        S.card = 2 ∧
        (covMarketGraph cov hcov.isHermitian.isSymm lam).Adj 0 2 ∧
        ¬(covMarketGraph cov hcov.isHermitian.isSymm lam).Adj 0 1 ∧
        uniformAllocation S ≠ inverseVarianceAllocation cov S := by
  let cov : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![1, 1, 0], ![3, 0, 4]]
  have hsymm : cov.IsSymm := by
    rw [Matrix.IsSymm.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [cov]
  have hpsd : cov.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
    have hq : star x ⬝ᵥ (cov *ᵥ x) =
        (x 0 + x 1) ^ 2 + 3 * (x 0 + x 2) ^ 2 + (x 2) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, cov]
      ring
    rw [hq]
    positivity
  have hdiag : ∀ i : Fin 3, 0 < cov i i := fun i ↦ by fin_cases i <;> simp [cov]
  have hc01 : correlationCoeff cov 0 1 = 1 / 2 := by
    rw [correlationCoeff_def]
    have hsq : Real.sqrt (4 : ℝ) = 2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simp [cov, hsq]
  have hc02 : correlationCoeff cov 0 2 = 3 / 4 := by
    rw [correlationCoeff_def]
    have hsq : Real.sqrt (4 * 4 : ℝ) = 4 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    simp [cov, hsq]
  have hadj02 : (covMarketGraph cov hpsd.isHermitian.isSymm (1 / 2)).Adj 0 2 := by
    rw [covMarketGraph_adj, hc02]
    exact ⟨by decide, by norm_num⟩
  have hnadj01 : ¬(covMarketGraph cov hpsd.isHermitian.isSymm (1 / 2)).Adj 0 1 := by
    rw [covMarketGraph_adj, hc01]
    norm_num
  let S : Finset (Fin 3) := {0, 1}
  have hS_ind :
      (covMarketGraph cov hpsd.isHermitian.isSymm (1 / 2)).IsIndepSet (S : Set (Fin 3)) := by
    rw [isIndepSet_covMarketGraph_iff]
    intro i hi j hj hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, S] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · rw [hc01]; norm_num
    · rw [correlationCoeff_symm hpsd.isHermitian.isSymm, hc01]; norm_num
    · exact (hne rfl).elim
  have hS_mis : (covMarketGraph cov hpsd.isHermitian.isSymm (1 / 2)).IsMaximumIndepSet S := by
    refine ⟨hS_ind, fun T hT ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hcard : T.card = 3 := by
      have hle : T.card ≤ 3 := by simpa using Finset.card_le_univ T
      have hScard : S.card = 2 := by decide
      omega
    have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hcard)
    have h0 : (0 : Fin 3) ∈ T := by rw [hTuniv]; exact Finset.mem_univ 0
    have h2 : (2 : Fin 3) ∈ T := by rw [hTuniv]; exact Finset.mem_univ 2
    exact hT h0 h2 (by decide) hadj02
  have hne_alloc : uniformAllocation S ≠ inverseVarianceAllocation cov S := by
    intro heq
    have hval := congrFun heq 0
    simp only [uniformAllocation_apply, inverseVarianceAllocation_apply, S, Finset.mem_insert,
      Finset.mem_singleton, true_or, ↓reduceIte] at hval
    have hScard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hZ : ∑ k ∈ ({0, 1} : Finset (Fin 3)), (cov k k)⁻¹ = 5 / 4 := by
      rw [Finset.sum_pair (by decide)]
      simp [cov]
      norm_num
    rw [hScard, hZ] at hval
    simp [cov] at hval
    norm_num at hval
  refine ⟨cov, hpsd, 1 / 2, S, by norm_num, by norm_num, ⟨0, by simp [S]⟩, hdiag, hS_mis,
    by decide, hadj02, hnadj01, hne_alloc⟩

end Papers.arxiv_2607_01037

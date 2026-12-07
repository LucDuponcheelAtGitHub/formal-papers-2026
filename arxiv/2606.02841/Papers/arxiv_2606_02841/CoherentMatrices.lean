module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigurd Gaukstad, Melvin Vaupel, Valdemar
   Kargård Olsen, Erik Hermansen, Benjamin Dunn, "Learning Coherent Representations: A
   Topological Approach to Interpretability", arXiv:2606.02841 (v1),
   https://arxiv.org/abs/2606.02841v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02841.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Monoid.FunOnFinite

/-!
# Coherent Matrices, Barycentric Maps, Snapping Bounds, and Derived Lipschitz Constants

This module formalizes the core theory of Section 3, Appendix D, and
Appendix E of `arXiv:2606.02841v1` under standard Lean axioms:

1. **Concrete Normalization Kernels** (Example 3.2):
   $L^1$ normalization, softmax, and squared-$L^1$ normalization.
2. **Fréchet Mean Barycenters and Genuine Affine Extensions** (Definition 3.4, Remark 3.5):
   bias-variance identity, unique convex-hull minimizer, variance simplification (Appendix A),
   equivalence `isBarycentricLipschitz_iff_exists_affine_lipschitzOn` connecting
   `IsBarycentricLipschitz` with genuine `LipschitzOnWith` affine extensions on `rowConvexHull`
   and `colConvexHull`, and an explicit admissible $3 \times 2$ counterexample showing that an
   affine extension to `conv(R)` does not exist unconditionally for affinely dependent rows.
3. **Snapping Barycentric Maps and Distance Bounds** (Definition 3.8, Proposition 3.9): hard
   snapping maps and the $\epsilon^{1/2}$ snapping distance bound under $\epsilon$-locality.
4. **Euclidean Quadratic Jensen Inequality and Round-Trip Covering Bounds** (Proposition 3.10):
   $\epsilon^{1/2}$ round-trip bounds for both `rowRoundtrip` / `colRoundtrip` and any genuine
   affine extensions `ψ`, `φ`.
5. **Derived Lipschitz Constants** (Appendix E Proposition E.1):
   barycentric Lipschitz constants $K_\phi = L_{\sigma_R} \max_j \|c_j\|_2$ and
   $K_\psi = L_{\sigma_C} \max_i \|r_i\|_2$, canonical `PiLp 1` distance identification, and an
   explicit non-vacuity proof that `softmaxNormalizationKernel 2` is globally
   $(\ell_2, \ell_1)$-Lipschitz with constant $\sqrt{2}/2$.

## Main declarations

* `Papers.arxiv_2606_02841.l1NormalizationKernel`,
  `Papers.arxiv_2606_02841.softmaxNormalizationKernel`,
  `Papers.arxiv_2606_02841.sqL1NormalizationKernel`
* `Papers.arxiv_2606_02841.isMinOn_rowFrechetObjective_colConvexHull`,
  `Papers.arxiv_2606_02841.isMinOn_colFrechetObjective_rowConvexHull`,
  `Papers.arxiv_2606_02841.isBarycentricLipschitz_iff_exists_affine_lipschitzOn`,
  `Papers.arxiv_2606_02841.exists_admissibleMatrix_no_affineRowBarycenterExt`
* `Papers.arxiv_2606_02841.rowSnappingMap`, `Papers.arxiv_2606_02841.colSnappingMap`,
  `Papers.arxiv_2606_02841.IsRowSnappingMap`, `Papers.arxiv_2606_02841.IsColSnappingMap`,
  `Papers.arxiv_2606_02841.norm_rowBarycenter_sub_colVec_snapping_le`,
  `Papers.arxiv_2606_02841.norm_colBarycenter_sub_rowVec_snapping_le`,
  `Papers.arxiv_2606_02841.norm_rowVec_sub_rowRoundtrip_le`,
  `Papers.arxiv_2606_02841.norm_colVec_sub_colRoundtrip_le`,
  `Papers.arxiv_2606_02841.norm_rowVec_sub_affineExt_rowBarycenter_le`,
  `Papers.arxiv_2606_02841.norm_colVec_sub_affineExt_colBarycenter_le`
* `Papers.arxiv_2606_02841.IsKernelL2ToL1Lipschitz`,
  `Papers.arxiv_2606_02841.norm_rowBarycenter_sub_le_of_kernelLipschitz`,
  `Papers.arxiv_2606_02841.norm_colBarycenter_sub_le_of_kernelLipschitz`,
  `Papers.arxiv_2606_02841.isKernelL2ToL1Lipschitz_softmax_two`

## Source correspondence

* `main.tex`:
  - Example 3.2 (lines 214–216)
  - Definition 3.4 & Remark 3.5 (lines 227–243)
  - Definition 3.8 & Proposition 3.9 (lines 279–299, proof lines 1269–1282)
  - Proposition 3.10 (lines 303–311, proof lines 1286–1294)
  - Appendix E Proposition E.1 (lines 1337–1361)
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02841

open scoped BigOperators Matrix InnerProductSpace NNReal

variable {m n d k : ℕ}

/-! ### 1. Positivity Helpers and Concrete Normalization Kernels (Example 3.2) -/

theorem exists_pos_of_mem_nonnegNonzeroVec {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ NonnegNonzeroVec d) : ∃ j, 0 < x j := by
  have hne : ∃ j, x j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx.2 (by ext j; simpa using hall j)
  rcases hne with ⟨j, hj⟩
  exact ⟨j, lt_of_le_of_ne (hx.1 j) (Ne.symm hj)⟩

theorem sum_pos_of_mem_nonnegNonzeroVec {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ NonnegNonzeroVec d) : 0 < ∑ j : Fin d, x j := by
  rcases exists_pos_of_mem_nonnegNonzeroVec hx with ⟨j, hj⟩
  exact Finset.sum_pos' (fun k _ ↦ hx.1 k) ⟨j, Finset.mem_univ j, hj⟩

theorem sum_sq_pos_of_mem_nonnegNonzeroVec {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ NonnegNonzeroVec d) : 0 < ∑ j : Fin d, (x j) ^ 2 := by
  rcases exists_pos_of_mem_nonnegNonzeroVec hx with ⟨j, hj⟩
  exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (x k)) ⟨j, Finset.mem_univ j, sq_pos_of_pos hj⟩

private theorem continuous_coord (j : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
  PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j

/-- The $L^1$ normalization kernel $\sigma(x)_j = x_j / \sum_{k=1}^d x_k$. -/
def l1NormalizationKernel (d : ℕ) : NormalizationKernel d where
  toFun x j := x j / ∑ k : Fin d, x k
  isProbVec' x hx := by
    have hpos := sum_pos_of_mem_nonnegNonzeroVec hx
    exact ⟨fun j ↦ div_nonneg (hx.1 j) (le_of_lt hpos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hpos)]⟩
  continuousOn' := by
    rw [continuousOn_pi]
    exact fun j ↦ ContinuousOn.div (continuous_coord j).continuousOn
      (continuous_finsetSum Finset.univ (fun k _ ↦ continuous_coord k)).continuousOn
      (fun _ hx ↦ ne_of_gt (sum_pos_of_mem_nonnegNonzeroVec hx))

@[simp, grind =] theorem l1NormalizationKernel_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    l1NormalizationKernel d x j = x j / ∑ k : Fin d, x k := by rfl

/-- The softmax normalization kernel $\sigma(x)_j = e^{x_j} / \sum_{k=1}^d e^{x_k}$ ($d \ge 1$). -/
def softmaxNormalizationKernel (d : ℕ) [NeZero d] : NormalizationKernel d where
  toFun x j := Real.exp (x j) / ∑ k : Fin d, Real.exp (x k)
  isProbVec' x _ := by
    have hpos : 0 < ∑ k : Fin d, Real.exp (x k) :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) Finset.univ_nonempty
    exact ⟨fun j ↦ div_nonneg (le_of_lt (Real.exp_pos (x j))) (le_of_lt hpos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hpos)]⟩
  continuousOn' := by
    rw [continuousOn_pi]
    exact fun j ↦ ContinuousOn.div (Real.continuous_exp.comp (continuous_coord j)).continuousOn
      (continuous_finsetSum Finset.univ
        (fun k _ ↦ Real.continuous_exp.comp (continuous_coord k))).continuousOn
      (fun x _ ↦ ne_of_gt (Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) Finset.univ_nonempty))

@[simp, grind =] theorem softmaxNormalizationKernel_apply [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    softmaxNormalizationKernel d x j = Real.exp (x j) / ∑ k : Fin d, Real.exp (x k) := by rfl

/-- The squared $L^1$ normalization kernel $\sigma(x)_j = x_j^2 / \sum_{k=1}^d x_k^2$. -/
def sqL1NormalizationKernel (d : ℕ) : NormalizationKernel d where
  toFun x j := (x j) ^ 2 / ∑ k : Fin d, (x k) ^ 2
  isProbVec' x hx := by
    have hpos := sum_sq_pos_of_mem_nonnegNonzeroVec hx
    exact ⟨fun j ↦ div_nonneg (sq_nonneg (x j)) (le_of_lt hpos),
      by rw [← Finset.sum_div, div_self (ne_of_gt hpos)]⟩
  continuousOn' := by
    rw [continuousOn_pi]
    exact fun j ↦ ContinuousOn.div ((continuous_coord j).pow 2).continuousOn
      (continuous_finsetSum Finset.univ (fun k _ ↦ (continuous_coord k).pow 2)).continuousOn
      (fun _ hx ↦ ne_of_gt (sum_sq_pos_of_mem_nonnegNonzeroVec hx))

@[simp, grind =] theorem sqL1NormalizationKernel_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    sqL1NormalizationKernel d x j = (x j) ^ 2 / ∑ k : Fin d, (x k) ^ 2 := by rfl

/-! ### 2. Fréchet Mean Barycenters, Bias-Variance, and Variance Identities -/

/-- The row barycenter $\phi(r_i)$ lies in $\mathrm{conv}(\mathcal{C})$. -/
theorem rowBarycenter_mem_colConvexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) :
    rowBarycenter M σR i ∈ colConvexHull M := by
  rw [rowBarycenter_def, colConvexHull_def]
  exact (convex_convexHull ℝ (colSet M)).sum_mem (fun j _ ↦ rowWeightMatrix_nonneg hM σR i j)
    (sum_rowWeightMatrix_eq_one hM σR i)
    (fun j _ ↦ subset_convexHull ℝ (colSet M) (colVec_mem_colSet M j))

/-- The column barycenter $\psi(c_j)$ lies in $\mathrm{conv}(\mathcal{R})$. -/
theorem colBarycenter_mem_rowConvexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) :
    colBarycenter M σC j ∈ rowConvexHull M := by
  rw [colBarycenter_def, rowConvexHull_def]
  exact (convex_convexHull ℝ (rowSet M)).sum_mem (fun i _ ↦ colWeightMatrix_nonneg hM σC j i)
    (sum_colWeightMatrix_eq_one hM σC j)
    (fun i _ ↦ subset_convexHull ℝ (rowSet M) (rowVec_mem_rowSet M i))

private theorem frechet_bias_variance_decomp {w : Fin k → ℝ} (hw : IsProbVec w)
    (z : Fin k → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    let b := ∑ j : Fin k, w j • z j
    (∑ j : Fin k, w j * ‖μ - z j‖ ^ 2) =
      (∑ j : Fin k, w j * ‖b - z j‖ ^ 2) + ‖μ - b‖ ^ 2 := by
  intro b
  have hdecomp : ∀ j : Fin k, w j * ‖μ - z j‖ ^ 2 =
      (w j * ‖b - z j‖ ^ 2 + w j * ‖μ - b‖ ^ 2) + 2 * ⟪μ - b, w j • (b - z j)⟫_ℝ := fun j ↦ by
    have hsub : μ - z j = (μ - b) + (b - z j) := by abel
    rw [hsub, norm_add_sq_real, real_inner_smul_right]; ring
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul,
    ← Finset.mul_sum, ← inner_sum]
  have hzero : (∑ j : Fin k, w j • (b - z j)) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw.2, one_smul, sub_self]
  rw [hzero, inner_zero_right, mul_zero, add_zero]

/-- Fréchet bias-variance identity for rows. -/
theorem rowFrechetObjective_eq_add_sq_norm {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m)
    (μ : EuclideanSpace ℝ (Fin m)) :
    rowFrechetObjective M σR i μ =
      rowFrechetObjective M σR i (rowBarycenter M σR i) + ‖μ - rowBarycenter M σR i‖ ^ 2 := by
  rw [rowFrechetObjective_def, rowFrechetObjective_def, rowBarycenter_def]
  exact frechet_bias_variance_decomp (rowWeightMatrix_isProbVec hM σR i) (colVec M) μ

/-- Fréchet bias-variance identity for columns. -/
theorem colFrechetObjective_eq_add_sq_norm {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n)
    (μ : EuclideanSpace ℝ (Fin n)) :
    colFrechetObjective M σC j μ =
      colFrechetObjective M σC j (colBarycenter M σC j) + ‖μ - colBarycenter M σC j‖ ^ 2 := by
  rw [colFrechetObjective_def, colFrechetObjective_def, colBarycenter_def]
  exact frechet_bias_variance_decomp (colWeightMatrix_isProbVec hM σC j) (rowVec M) μ

/-- The closed-form row barycenter $\phi(r_i)$ minimizes the row Fréchet objective over
$\mathrm{conv}(\mathcal{C})$. -/
theorem isMinOn_rowFrechetObjective_colConvexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) :
    IsMinOn (rowFrechetObjective M σR i) (colConvexHull M) (rowBarycenter M σR i) := fun μ _ ↦ by
  change rowFrechetObjective M σR i (rowBarycenter M σR i) ≤ rowFrechetObjective M σR i μ
  rw [rowFrechetObjective_eq_add_sq_norm hM σR i μ]
  linarith [sq_nonneg ‖μ - rowBarycenter M σR i‖]

/-- The closed-form column barycenter $\psi(c_j)$ minimizes the column Fréchet objective over
$\mathrm{conv}(\mathcal{R})$. -/
theorem isMinOn_colFrechetObjective_rowConvexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) :
    IsMinOn (colFrechetObjective M σC j) (rowConvexHull M) (colBarycenter M σC j) := fun μ _ ↦ by
  change colFrechetObjective M σC j (colBarycenter M σC j) ≤ colFrechetObjective M σC j μ
  rw [colFrechetObjective_eq_add_sq_norm hM σC j μ]
  linarith [sq_nonneg ‖μ - colBarycenter M σC j‖]

/-- Uniqueness of the row Fréchet mean minimizer. -/
@[simp] theorem rowFrechetObjective_le_iff_eq {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m)
    (μ : EuclideanSpace ℝ (Fin m)) :
    rowFrechetObjective M σR i μ ≤ rowFrechetObjective M σR i (rowBarycenter M σR i) ↔
      μ = rowBarycenter M σR i := by
  rw [rowFrechetObjective_eq_add_sq_norm hM σR i μ]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hsq : ‖μ - rowBarycenter M σR i‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Uniqueness of the column Fréchet mean minimizer. -/
@[simp] theorem colFrechetObjective_le_iff_eq {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n)
    (μ : EuclideanSpace ℝ (Fin n)) :
    colFrechetObjective M σC j μ ≤ colFrechetObjective M σC j (colBarycenter M σC j) ↔
      μ = colBarycenter M σC j := by
  rw [colFrechetObjective_eq_add_sq_norm hM σC j μ]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hsq : ‖μ - colBarycenter M σC j‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

theorem phiLinearExt_mem_colConvexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n)
    {α : Fin m → ℝ} (hα : IsProbVec α) :
    phiLinearExt M σR α ∈ colConvexHull M := by
  rw [phiLinearExt_def, colConvexHull_def]
  exact (convex_convexHull ℝ (colSet M)).sum_mem (fun i _ ↦ hα.1 i) hα.2
    (fun i _ ↦ by rw [← colConvexHull_def]; exact rowBarycenter_mem_colConvexHull hM σR i)

theorem psiLinearExt_mem_rowConvexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m)
    {β : Fin n → ℝ} (hβ : IsProbVec β) :
    psiLinearExt M σC β ∈ rowConvexHull M := by
  rw [psiLinearExt_def, rowConvexHull_def]
  exact (convex_convexHull ℝ (rowSet M)).sum_mem (fun j _ ↦ hβ.1 j) hβ.2
    (fun j _ ↦ by rw [← rowConvexHull_def]; exact colBarycenter_mem_rowConvexHull hM σC j)

theorem rowFrechetVar_eq_rowFrechetObjective (M : Matrix (Fin m) (Fin n) ℝ)
    (σR : NormalizationKernel n) (i : Fin m) :
    rowFrechetVar M σR i = rowFrechetObjective M σR i (rowBarycenter M σR i) := by
  rw [rowFrechetVar_def, rowFrechetObjective_def]

theorem colFrechetVar_eq_colFrechetObjective (M : Matrix (Fin m) (Fin n) ℝ)
    (σC : NormalizationKernel m) (j : Fin n) :
    colFrechetVar M σC j = colFrechetObjective M σC j (colBarycenter M σC j) := by
  rw [colFrechetVar_def, colFrechetObjective_def]

/-- Variance simplification $\mathrm{Var}_{\mathcal{R}}(r_i) =
\sum_{j=1}^n W_{ij} \|c_j\|_2^2 - \|\phi(r_i)\|_2^2$. -/
theorem rowFrechetVar_eq_sum_sub_sq_norm {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) :
    rowFrechetVar M σR i =
      (∑ j : Fin n, rowWeightMatrix M σR i j * ‖colVec M j‖ ^ 2) -
        ‖rowBarycenter M σR i‖ ^ 2 := by
  have h0 := rowFrechetObjective_eq_add_sq_norm hM σR i 0
  rw [rowFrechetVar_eq_rowFrechetObjective]
  rw [rowFrechetObjective_def] at h0
  simp only [zero_sub, norm_neg] at h0
  linarith

/-- Variance simplification $\mathrm{Var}_{\mathcal{C}}(c_j) =
\sum_{i=1}^m V_{ji} \|r_i\|_2^2 - \|\psi(c_j)\|_2^2$. -/
theorem colFrechetVar_eq_sum_sub_sq_norm {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) :
    colFrechetVar M σC j =
      (∑ i : Fin m, colWeightMatrix M σC j i * ‖rowVec M i‖ ^ 2) -
        ‖colBarycenter M σC j‖ ^ 2 := by
  have h0 := colFrechetObjective_eq_add_sq_norm hM σC j 0
  rw [colFrechetVar_eq_colFrechetObjective]
  rw [colFrechetObjective_def] at h0
  simp only [zero_sub, norm_neg] at h0
  linarith

theorem rowFrechetVar_nonneg {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) :
    0 ≤ rowFrechetVar M σR i := by
  rw [rowFrechetVar_def]
  exact Finset.sum_nonneg (fun j _ ↦ mul_nonneg (rowWeightMatrix_nonneg hM σR i j) (sq_nonneg _))

theorem colFrechetVar_nonneg {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) :
    0 ≤ colFrechetVar M σC j := by
  rw [colFrechetVar_def]
  exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (colWeightMatrix_nonneg hM σC j i) (sq_nonneg _))

theorem rowCovering_nonneg {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (i : Fin m) : 0 ≤ rowCovering M σR σC i := by
  rw [rowCovering_def]
  exact Finset.sum_nonneg (fun j _ ↦ mul_nonneg (rowWeightMatrix_nonneg hM σR i j) (sq_nonneg _))

theorem colCovering_nonneg {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (j : Fin n) : 0 ≤ colCovering M σR σC j := by
  rw [colCovering_def]
  exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (colWeightMatrix_nonneg hM σC j i) (sq_nonneg _))

theorem eps_nonneg_of_isEpsLocal [NeZero m] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hloc : IsEpsLocal M σR σC ε) : 0 ≤ ε :=
  le_trans (rowFrechetVar_nonneg hM σR 0) (hloc.1 0)

theorem eps_nonneg_of_isEpsCovered [NeZero m] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hcov : IsEpsCovered M σR σC ε) : 0 ≤ ε :=
  le_trans (rowCovering_nonneg hM σR σC 0) (hcov.1 0)

theorem eps_nonneg_of_isEpsCoherent [NeZero m] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) : 0 ≤ ε :=
  eps_nonneg_of_isEpsLocal hM hcoh.1

/-! ### 3. Genuine Affine Extensions on Convex Hulls and Counterexample to Remark 3.5 -/

private theorem mem_convexHull_range_iff_exists_probVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : Fin k → E) (x : E) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∃ α : Fin k → ℝ, IsProbVec α ∧ ∑ i : Fin k, α i • v i = x := by
  classical
  constructor
  · intro hx
    have hrange : Set.range v = (Finset.univ.image v : Set E) := by simp
    rw [hrange] at hx
    obtain ⟨w, hw₀, hw₁, rfl⟩ := Finset.mem_convexHull'.mp hx
    let pick : E → Fin k := fun y ↦
      if hy : ∃ i : Fin k, v i = y then hy.choose else
        ⟨0, by
          by_contra hk
          have h0 : k = 0 := by omega
          subst h0
          simp at hw₁⟩
    refine ⟨fun i ↦ ∑ y ∈ Finset.univ.image v, if pick y = i then w y else 0, ?_, ?_⟩
    · refine ⟨fun i ↦ Finset.sum_nonneg fun y hy ↦ ?_, ?_⟩
      · split_ifs
        · exact hw₀ y hy
        · exact le_rfl
      · rw [Finset.sum_comm]
        calc
          ∑ y ∈ Finset.univ.image v, ∑ i : Fin k, (if pick y = i then w y else 0)
            = ∑ y ∈ Finset.univ.image v, w y := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp
          _ = 1 := hw₁
    · simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hex : ∃ i : Fin k, v i = y := by simpa using hy
      have hpick : v (pick y) = y := by simp only [pick, hex, ↓reduceDIte]; exact hex.choose_spec
      simp [ite_smul, hpick]
  · rintro ⟨α, hα, rfl⟩
    exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ ↦ hα.1 i) hα.2
      (fun i _ ↦ subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩)

/-- A vector lies in `rowConvexHull M` iff it is a probability-weighted sum of the rows of `M`. -/
theorem mem_rowConvexHull_iff_exists_probVec {M : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rowConvexHull M ↔ ∃ α : Fin m → ℝ, IsProbVec α ∧ ∑ i : Fin m, α i • rowVec M i = x := by
  rw [rowConvexHull_def, rowSet_def]
  exact mem_convexHull_range_iff_exists_probVec (rowVec M) x

/-- A vector lies in `colConvexHull M` iff it is a probability-weighted sum of the columns of
`M`. -/
theorem mem_colConvexHull_iff_exists_probVec {M : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ colConvexHull M ↔ ∃ β : Fin n → ℝ, IsProbVec β ∧ ∑ j : Fin n, β j • colVec M j = y := by
  rw [colConvexHull_def, colSet_def]
  exact mem_convexHull_range_iff_exists_probVec (colVec M) y

theorem IsAffineRowBarycenterExt.apply_rowVec {M : Matrix (Fin m) (Fin n) ℝ}
    {σR : NormalizationKernel n} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsAffineRowBarycenterExt M σR φ) (i : Fin m) :
    φ (rowVec M i) = rowBarycenter M σR i := by
  classical
  have h := hφ (Pi.single i 1) (isProbVec_single i)
  simpa [Pi.single_apply] using h

theorem IsAffineColBarycenterExt.apply_colVec {M : Matrix (Fin m) (Fin n) ℝ}
    {σC : NormalizationKernel m} {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsAffineColBarycenterExt M σC ψ) (j : Fin n) :
    ψ (colVec M j) = colBarycenter M σC j := by
  classical
  have h := hψ (Pi.single j 1) (isProbVec_single j)
  simpa [Pi.single_apply] using h

theorem IsAffineColBarycenterExt.apply_rowBarycenter_eq_rowRoundtrip {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsAffineColBarycenterExt M σC ψ) (i : Fin m) :
    ψ (rowBarycenter M σR i) = rowRoundtrip M σR σC i := by
  rw [rowBarycenter_def, rowRoundtrip_def, ← psiLinearExt_def]
  exact hψ (rowWeightMatrix M σR i) (rowWeightMatrix_isProbVec hM σR i)

theorem IsAffineRowBarycenterExt.apply_colBarycenter_eq_colRoundtrip {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsAffineRowBarycenterExt M σR φ) (j : Fin n) :
    φ (colBarycenter M σC j) = colRoundtrip M σR σC j := by
  rw [colBarycenter_def, colRoundtrip_def, ← phiLinearExt_def]
  exact hφ (colWeightMatrix M σC j) (colWeightMatrix_isProbVec hM σC j)

/-- Any affine row barycenter extension maps $\mathrm{conv}(\mathcal{R})$ into
$\mathrm{conv}(\mathcal{C})$. -/
theorem IsAffineRowBarycenterExt.mapsTo_convexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsAffineRowBarycenterExt M σR φ) :
    Set.MapsTo φ (rowConvexHull M) (colConvexHull M) := by
  intro x hx
  obtain ⟨α, hα, rfl⟩ := mem_rowConvexHull_iff_exists_probVec.mp hx
  rw [hφ α hα]
  exact phiLinearExt_mem_colConvexHull hM σR hα

/-- Any affine column barycenter extension maps $\mathrm{conv}(\mathcal{C})$ into
$\mathrm{conv}(\mathcal{R})$. -/
theorem IsAffineColBarycenterExt.mapsTo_convexHull {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σC : NormalizationKernel m}
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsAffineColBarycenterExt M σC ψ) :
    Set.MapsTo ψ (colConvexHull M) (rowConvexHull M) := by
  intro y hy
  obtain ⟨β, hβ, rfl⟩ := mem_colConvexHull_iff_exists_probVec.mp hy
  rw [hψ β hβ]
  exact psiLinearExt_mem_rowConvexHull hM σC hβ

private theorem exists_affine_lipschitzOn_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Fin k → E) (w : Fin k → F) (K : ℝ≥0) :
    (∀ α₁ : Fin k → ℝ, IsProbVec α₁ → ∀ α₂ : Fin k → ℝ, IsProbVec α₂ →
      ‖(∑ i : Fin k, α₁ i • w i) - ∑ i : Fin k, α₂ i • w i‖ ≤
        (K : ℝ) * ‖(∑ i : Fin k, α₁ i • v i) - ∑ i : Fin k, α₂ i • v i‖) ↔
    ∃ f : E → F,
      (∀ α : Fin k → ℝ, IsProbVec α → f (∑ i : Fin k, α i • v i) = ∑ i : Fin k, α i • w i) ∧
      LipschitzOnWith K f (convexHull ℝ (Set.range v)) := by
  classical
  constructor
  · intro hLip
    let f : E → F := fun x ↦
      if hx : x ∈ convexHull ℝ (Set.range v) then
        ∑ i : Fin k, ((mem_convexHull_range_iff_exists_probVec v x).mp hx).choose i • w i
      else 0
    have hf_aff : ∀ α : Fin k → ℝ, IsProbVec α →
        f (∑ i : Fin k, α i • v i) = ∑ i : Fin k, α i • w i := by
      intro α hα
      have hx : (∑ i : Fin k, α i • v i) ∈ convexHull ℝ (Set.range v) :=
        (mem_convexHull_range_iff_exists_probVec v _).mpr ⟨α, hα, rfl⟩
      simp only [f, hx, ↓reduceDIte]
      set α' := ((mem_convexHull_range_iff_exists_probVec v _).mp hx).choose
      have hα' := ((mem_convexHull_range_iff_exists_probVec v _).mp hx).choose_spec
      have h0 := hLip α' hα'.1 α hα
      rw [hα'.2, sub_self, norm_zero, mul_zero] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    refine ⟨f, hf_aff, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    obtain ⟨α₁, hα₁, rfl⟩ := (mem_convexHull_range_iff_exists_probVec v x).mp hx
    obtain ⟨α₂, hα₂, rfl⟩ := (mem_convexHull_range_iff_exists_probVec v y).mp hy
    rw [hf_aff α₁ hα₁, hf_aff α₂ hα₂, dist_eq_norm, dist_eq_norm]
    exact hLip α₁ hα₁ α₂ hα₂
  · rintro ⟨f, hf_aff, hf_lip⟩ α₁ hα₁ α₂ hα₂
    rw [lipschitzOnWith_iff_dist_le_mul] at hf_lip
    have hx₁ := (mem_convexHull_range_iff_exists_probVec v _).mpr ⟨α₁, hα₁, rfl⟩
    have hx₂ := (mem_convexHull_range_iff_exists_probVec v _).mpr ⟨α₂, hα₂, rfl⟩
    have hd := hf_lip _ hx₁ _ hx₂
    rw [hf_aff α₁ hα₁, hf_aff α₂ hα₂, dist_eq_norm, dist_eq_norm] at hd
    exact hd

/-- Exact equivalence between `IsBarycentricLipschitz M σR σC K` (for `K : ℝ≥0`) and the existence
of genuine `K`-Lipschitz affine extensions `φ : conv(R) → conv(C)` and `ψ : conv(C) → conv(R)`
extending the row and column barycenter maps. -/
theorem isBarycentricLipschitz_iff_exists_affine_lipschitzOn {M : Matrix (Fin m) (Fin n) ℝ}
    {σR : NormalizationKernel n} {σC : NormalizationKernel m} (K : ℝ≥0) :
    IsBarycentricLipschitz M σR σC K ↔
      (∃ φ, IsAffineRowBarycenterExt M σR φ ∧ LipschitzOnWith K φ (rowConvexHull M)) ∧
      (∃ ψ, IsAffineColBarycenterExt M σC ψ ∧ LipschitzOnWith K ψ (colConvexHull M)) := by
  rw [isBarycentricLipschitz_def]
  simp_rw [isAffineRowBarycenterExt_def, isAffineColBarycenterExt_def,
    phiLinearExt_def, psiLinearExt_def,
    rowConvexHull_def, colConvexHull_def, rowSet_def, colSet_def]
  rw [exists_affine_lipschitzOn_iff (rowVec M) (rowBarycenter M σR) K,
    exists_affine_lipschitzOn_iff (colVec M) (colBarycenter M σC) K]

/-- Concrete $3 \times 2$ admissible matrix
$\begin{pmatrix} 1 & 0 \\ 0 & 2 \\ 1/2 & 1 \end{pmatrix}$ whose third row is the midpoint of the
first two rows, yet whose $L^1$-normalized row barycenters fail to satisfy the corresponding
midpoint relation (refuting the unconditional existence of a linear/affine extension
$\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$ in Definition 3.4 / Remark
3.5). -/
def noAffineExtCounterexampleMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  ![![1, 0], ![0, 2], ![1 / 2, 1]]

/-- `noAffineExtCounterexampleMatrix` satisfies all standing admissibility assumptions. -/
theorem isAdmissibleMatrix_noAffineExtCounterexampleMatrix :
    IsAdmissibleMatrix noAffineExtCounterexampleMatrix := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [noAffineExtCounterexampleMatrix]
  · rw [hasNoZeroRows_iff]
    intro i
    fin_cases i
    · exact ⟨0, by norm_num [noAffineExtCounterexampleMatrix]⟩
    · exact ⟨1, by norm_num [noAffineExtCounterexampleMatrix]⟩
    · exact ⟨0, by norm_num [noAffineExtCounterexampleMatrix]⟩
  · rw [hasNoZeroCols_iff]
    intro j
    fin_cases j
    · exact ⟨0, by norm_num [noAffineExtCounterexampleMatrix]⟩
    · exact ⟨1, by norm_num [noAffineExtCounterexampleMatrix]⟩

/-- No affine extension `φ : conv(R) → conv(C)` exists for `noAffineExtCounterexampleMatrix` under
$L^1$ normalization. -/
theorem not_exists_isAffineRowBarycenterExt_noAffineExtCounterexampleMatrix :
    ¬ ∃ φ, IsAffineRowBarycenterExt
      noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) φ := by
  rintro ⟨φ, hφ⟩
  let α₁ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let α₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hα₁ : IsProbVec α₁ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [α₁]
    · simp [Fin.sum_univ_three, α₁]; norm_num
  have hα₂ : IsProbVec α₂ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [α₂]
    · simp [Fin.sum_univ_three, α₂]
  have hsame : (∑ i : Fin 3, α₁ i • rowVec noAffineExtCounterexampleMatrix i) =
      ∑ i : Fin 3, α₂ i • rowVec noAffineExtCounterexampleMatrix i := by
    ext j
    simp only [Fin.sum_univ_three, α₁, α₂]
    change (1 / 2 : ℝ) * rowVec noAffineExtCounterexampleMatrix 0 j +
        (1 / 2 : ℝ) * rowVec noAffineExtCounterexampleMatrix 1 j +
        0 * rowVec noAffineExtCounterexampleMatrix 2 j =
      0 * rowVec noAffineExtCounterexampleMatrix 0 j +
        0 * rowVec noAffineExtCounterexampleMatrix 1 j +
        1 * rowVec noAffineExtCounterexampleMatrix 2 j
    simp only [rowVec_apply]
    fin_cases j <;> norm_num [noAffineExtCounterexampleMatrix]
  have heq : phiLinearExt noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) α₁ =
      phiLinearExt noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) α₂ := by
    rw [← hφ α₁ hα₁, ← hφ α₂ hα₂, hsame]
  have hcoord :
      phiLinearExt noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) α₁ 0 =
      phiLinearExt noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) α₂ 0 := by
    rw [heq]
  have hrow0 : rowBarycenter noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) 0 0 = 1 := by
    rw [rowBarycenter_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rowWeightMatrix_apply, rowWeightMatrix_apply,
      l1NormalizationKernel_apply, l1NormalizationKernel_apply, Fin.sum_univ_two]
    simp only [rowVec_apply, Matrix.transpose_apply]
    simp [noAffineExtCounterexampleMatrix]
  have hrow1 : rowBarycenter noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) 1 0 = 0 := by
    rw [rowBarycenter_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rowWeightMatrix_apply, rowWeightMatrix_apply,
      l1NormalizationKernel_apply, l1NormalizationKernel_apply, Fin.sum_univ_two]
    simp only [rowVec_apply, Matrix.transpose_apply]
    simp [noAffineExtCounterexampleMatrix]
  have hrow2 :
      rowBarycenter noAffineExtCounterexampleMatrix (l1NormalizationKernel 2) 2 0 = 1 / 3 := by
    rw [rowBarycenter_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rowWeightMatrix_apply, rowWeightMatrix_apply,
      l1NormalizationKernel_apply, l1NormalizationKernel_apply, Fin.sum_univ_two]
    simp only [rowVec_apply, Matrix.transpose_apply]
    norm_num [noAffineExtCounterexampleMatrix]
  have hval : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 0 + 0 * (1 / 3 : ℝ) =
      0 * 1 + 0 * 0 + 1 * (1 / 3 : ℝ) := by
    rw [phiLinearExt_def, phiLinearExt_def] at hcoord
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α₁, α₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hrow0, hrow1, hrow2] at hcoord
    exact hcoord
  norm_num at hval

/-- Counterexample to the unconditional affine/linear extension claim in Definition 3.4 / Remark
3.5 (`main.tex:227-243`): there exists an admissible $3 \times 2$ matrix with $L^1$ normalization
for which no affine extension $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$
of the row barycenter map exists. -/
theorem exists_admissibleMatrix_no_affineRowBarycenterExt :
    ∃ M : Matrix (Fin 3) (Fin 2) ℝ, IsAdmissibleMatrix M ∧
      ¬ ∃ φ, IsAffineRowBarycenterExt M (l1NormalizationKernel 2) φ :=
  ⟨noAffineExtCounterexampleMatrix, isAdmissibleMatrix_noAffineExtCounterexampleMatrix,
    not_exists_isAffineRowBarycenterExt_noAffineExtCounterexampleMatrix⟩

/-! ### 4. Snapping Barycentric Maps and Distance Bounds (Definition 3.8, Proposition 3.9) -/

/-- If two row indices $i_1, i_2$ have the same row vector $r_{i_1} = r_{i_2}$, their row weight
vectors coincide. -/
theorem rowWeightMatrix_eq_of_rowVec_eq {M : Matrix (Fin m) (Fin n) ℝ}
    (σR : NormalizationKernel n) {i₁ i₂ : Fin m} (h : rowVec M i₁ = rowVec M i₂) :
    rowWeightMatrix M σR i₁ = rowWeightMatrix M σR i₂ := by
  ext j; rw [rowWeightMatrix_apply, rowWeightMatrix_apply, h]

/-- If two column indices $j_1, j_2$ have the same column vector $c_{j_1} = c_{j_2}$, their column
weight vectors coincide. -/
theorem colWeightMatrix_eq_of_colVec_eq {M : Matrix (Fin m) (Fin n) ℝ}
    (σC : NormalizationKernel m) {j₁ j₂ : Fin n} (h : colVec M j₁ = colVec M j₂) :
    colWeightMatrix M σC j₁ = colWeightMatrix M σC j₂ := by
  ext i; rw [colWeightMatrix_apply, colWeightMatrix_apply, h]

/-- If two row indices $i_1, i_2$ have the same row vector $r_{i_1} = r_{i_2}$, their row
barycenters $\phi(r_{i_1})$ and $\phi(r_{i_2})$ coincide. -/
theorem rowBarycenter_eq_of_rowVec_eq {M : Matrix (Fin m) (Fin n) ℝ}
    (σR : NormalizationKernel n) {i₁ i₂ : Fin m} (h : rowVec M i₁ = rowVec M i₂) :
    rowBarycenter M σR i₁ = rowBarycenter M σR i₂ := by
  rw [rowBarycenter_def, rowBarycenter_def, rowWeightMatrix_eq_of_rowVec_eq σR h]

/-- If two column indices $j_1, j_2$ have the same column vector $c_{j_1} = c_{j_2}$, their column
barycenters $\psi(c_{j_1})$ and $\psi(c_{j_2})$ coincide. -/
theorem colBarycenter_eq_of_colVec_eq {M : Matrix (Fin m) (Fin n) ℝ}
    (σC : NormalizationKernel m) {j₁ j₂ : Fin n} (h : colVec M j₁ = colVec M j₂) :
    colBarycenter M σC j₁ = colBarycenter M σC j₂ := by
  rw [colBarycenter_def, colBarycenter_def, colWeightMatrix_eq_of_colVec_eq σC h]

/-- A map $\Phi : \{1, \dots, m\} \to \{1, \dots, n\}$ is a row snapping index selection if
$c_{\Phi(i)}$ minimizes $\|\phi(r_i) - c_j\|_2$ over all columns $c_j \in \mathcal{C}$. -/
def IsRowSnappingIndex (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (Φ : Fin m → Fin n) : Prop :=
  ∀ i j, ‖rowBarycenter M σR i - colVec M (Φ i)‖ ≤ ‖rowBarycenter M σR i - colVec M j‖

/-- A map $\Psi : \{1, \dots, n\} \to \{1, \dots, m\}$ is a column snapping index selection if
$r_{\Psi(j)}$ minimizes $\|\psi(c_j) - r_i\|_2$ over all rows $r_i \in \mathcal{R}$. -/
def IsColSnappingIndex (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (Ψ : Fin n → Fin m) : Prop :=
  ∀ j i, ‖colBarycenter M σC j - rowVec M (Ψ j)‖ ≤ ‖colBarycenter M σC j - rowVec M i‖

theorem isRowSnappingIndex_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (Φ : Fin m → Fin n) :
    IsRowSnappingIndex M σR Φ ↔
      ∀ i j, ‖rowBarycenter M σR i - colVec M (Φ i)‖ ≤
        ‖rowBarycenter M σR i - colVec M j‖ := by rfl

theorem isColSnappingIndex_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (Ψ : Fin n → Fin m) :
    IsColSnappingIndex M σC Ψ ↔
      ∀ j i, ‖colBarycenter M σC j - rowVec M (Ψ j)‖ ≤
        ‖colBarycenter M σC j - rowVec M i‖ := by rfl

/-- Canonical row snapping index map $\Phi : \{1, \dots, m\} \to \{1, \dots, n\}$. -/
def rowSnappingIndex [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) : Fin n :=
  (Finset.exists_min_image Finset.univ
    (fun j : Fin n ↦ ‖rowBarycenter M σR i - colVec M j‖) Finset.univ_nonempty).choose

/-- Canonical column snapping index map $\Psi : \{1, \dots, n\} \to \{1, \dots, m\}$. -/
def colSnappingIndex [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) : Fin m :=
  (Finset.exists_min_image Finset.univ
    (fun i : Fin m ↦ ‖colBarycenter M σC j - rowVec M i‖) Finset.univ_nonempty).choose

theorem isRowSnappingIndex_rowSnappingIndex [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ)
    (σR : NormalizationKernel n) : IsRowSnappingIndex M σR (rowSnappingIndex M σR) :=
  fun i j ↦ (Finset.exists_min_image Finset.univ
    (fun k : Fin n ↦ ‖rowBarycenter M σR i - colVec M k‖)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

theorem isColSnappingIndex_colSnappingIndex [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ)
    (σC : NormalizationKernel m) : IsColSnappingIndex M σC (colSnappingIndex M σC) :=
  fun j i ↦ (Finset.exists_min_image Finset.univ
    (fun k : Fin m ↦ ‖colBarycenter M σC j - rowVec M k‖)
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Canonical snapped column vector $\Phi(r_i) = c_{\Phi(i)} \in \mathbb{R}^m$ for row $i$. -/
def rowSnappingVec [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) : EuclideanSpace ℝ (Fin m) := colVec M (rowSnappingIndex M σR i)

/-- Canonical snapped row vector $\Psi(c_j) = r_{\Psi(j)} \in \mathbb{R}^n$ for column $j$. -/
def colSnappingVec [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) : EuclideanSpace ℝ (Fin n) := rowVec M (colSnappingIndex M σC j)

/-- Representative row index $i$ realizing $r_i = r$ for $r \in \mathcal{R}$. -/
def rowReprIndex (M : Matrix (Fin m) (Fin n) ℝ) (r : rowFinset M) : Fin m :=
  ((mem_rowFinset_iff M r.1).mp r.2).choose

theorem rowVec_rowReprIndex (M : Matrix (Fin m) (Fin n) ℝ) (r : rowFinset M) :
    rowVec M (rowReprIndex M r) = r.1 := ((mem_rowFinset_iff M r.1).mp r.2).choose_spec

/-- Representative column index $j$ realizing $c_j = c$ for $c \in \mathcal{C}$. -/
def colReprIndex (M : Matrix (Fin m) (Fin n) ℝ) (c : colFinset M) : Fin n :=
  ((mem_colFinset_iff M c.1).mp c.2).choose

theorem colVec_colReprIndex (M : Matrix (Fin m) (Fin n) ℝ) (c : colFinset M) :
    colVec M (colReprIndex M c) = c.1 := ((mem_colFinset_iff M c.1).mp c.2).choose_spec

/-- Canonical snapping barycentric map $\Phi : \mathcal{R} \to \mathcal{C}$. -/
def rowSnappingMap [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (r : rowFinset M) : colFinset M :=
  ⟨colVec M (rowSnappingIndex M σR (rowReprIndex M r)), colVec_mem_colFinset M _⟩

/-- Canonical snapping barycentric map $\Psi : \mathcal{C} \to \mathcal{R}$. -/
def colSnappingMap [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (c : colFinset M) : rowFinset M :=
  ⟨rowVec M (colSnappingIndex M σC (colReprIndex M c)), rowVec_mem_rowFinset M _⟩

@[simp] theorem coe_rowSnappingMap [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ)
    (σR : NormalizationKernel n) (r : rowFinset M) :
    (rowSnappingMap M σR r).1 = colVec M (rowSnappingIndex M σR (rowReprIndex M r)) := by rfl

@[simp] theorem coe_colSnappingMap [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ)
    (σC : NormalizationKernel m) (c : colFinset M) :
    (colSnappingMap M σC c).1 = rowVec M (colSnappingIndex M σC (colReprIndex M c)) := by rfl

/-- A map $\Phi : \mathcal{R} \to \mathcal{C}$ between the row and column sets of $M$ is a row
snapping barycentric map if every row $r \in \mathcal{R}$ is mapped to a column
$\Phi(r) \in \mathcal{C}$ minimizing $\|\phi(r) - c_j\|_2$ over all columns $c_j \in \mathcal{C}$.
-/
def IsRowSnappingMap (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (Φ : rowFinset M → colFinset M) : Prop :=
  ∀ r : rowFinset M, ∃ i : Fin m, rowVec M i = r.1 ∧
    ∃ k : Fin n, colVec M k = (Φ r).1 ∧
      ∀ j : Fin n, ‖rowBarycenter M σR i - colVec M k‖ ≤ ‖rowBarycenter M σR i - colVec M j‖

/-- A map $\Psi : \mathcal{C} \to \mathcal{R}$ between the column and row sets of $M$ is a column
snapping barycentric map if every column $c \in \mathcal{C}$ is mapped to a row
$\Psi(c) \in \mathcal{R}$ minimizing $\|\psi(c) - r_i\|_2$ over all rows $r_i \in \mathcal{R}$. -/
def IsColSnappingMap (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (Ψ : colFinset M → rowFinset M) : Prop :=
  ∀ c : colFinset M, ∃ j : Fin n, colVec M j = c.1 ∧
    ∃ l : Fin m, rowVec M l = (Ψ c).1 ∧
      ∀ i : Fin m, ‖colBarycenter M σC j - rowVec M l‖ ≤ ‖colBarycenter M σC j - rowVec M i‖

theorem isRowSnappingMap_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (Φ : rowFinset M → colFinset M) :
    IsRowSnappingMap M σR Φ ↔
      ∀ r : rowFinset M, ∃ i : Fin m, rowVec M i = r.1 ∧
        ∃ k : Fin n, colVec M k = (Φ r).1 ∧
          ∀ j : Fin n,
            ‖rowBarycenter M σR i - colVec M k‖ ≤ ‖rowBarycenter M σR i - colVec M j‖ := by rfl

theorem isColSnappingMap_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (Ψ : colFinset M → rowFinset M) :
    IsColSnappingMap M σC Ψ ↔
      ∀ c : colFinset M, ∃ j : Fin n, colVec M j = c.1 ∧
        ∃ l : Fin m, rowVec M l = (Ψ c).1 ∧
          ∀ i : Fin m,
            ‖colBarycenter M σC j - rowVec M l‖ ≤ ‖colBarycenter M σC j - rowVec M i‖ := by rfl

theorem isRowSnappingMap_rowSnappingMap [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ)
    (σR : NormalizationKernel n) :
    IsRowSnappingMap M σR (rowSnappingMap M σR) := fun r ↦
  ⟨rowReprIndex M r, rowVec_rowReprIndex M r,
    rowSnappingIndex M σR (rowReprIndex M r), rfl,
    isRowSnappingIndex_rowSnappingIndex M σR (rowReprIndex M r)⟩

theorem isColSnappingMap_colSnappingMap [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ)
    (σC : NormalizationKernel m) :
    IsColSnappingMap M σC (colSnappingMap M σC) := fun c ↦
  ⟨colReprIndex M c, colVec_colReprIndex M c,
    colSnappingIndex M σC (colReprIndex M c), rfl,
    isColSnappingIndex_colSnappingIndex M σC (colReprIndex M c)⟩

/-- Proposition 3.9 (rows): if $M$ is $\epsilon$-local, then
$\|\phi(r_i) - c_{\Phi(i)}\|_2 \le \epsilon^{1/2}$ for any row snapping index selection $\Phi$. -/
theorem norm_rowBarycenter_sub_colVec_snapping_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hloc : IsEpsLocal M σR σC ε)
    {Φ : Fin m → Fin n} (hΦ : IsRowSnappingIndex M σR Φ) (i : Fin m) :
    ‖rowBarycenter M σR i - colVec M (Φ i)‖ ≤ Real.sqrt ε := by
  have hsq : ‖rowBarycenter M σR i - colVec M (Φ i)‖ ^ 2 ≤ ε := by
    calc
      ‖rowBarycenter M σR i - colVec M (Φ i)‖ ^ 2
        = ∑ j : Fin n, rowWeightMatrix M σR i j *
            ‖rowBarycenter M σR i - colVec M (Φ i)‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_rowWeightMatrix_eq_one hM σR i, one_mul]
      _ ≤ ∑ j : Fin n, rowWeightMatrix M σR i j * ‖rowBarycenter M σR i - colVec M j‖ ^ 2 := by
          refine Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (rowWeightMatrix_nonneg hM σR i j))
          rw [sq, sq]; exact mul_le_mul (hΦ i j) (hΦ i j) (norm_nonneg _) (norm_nonneg _)
      _ = rowFrechetVar M σR i := (rowFrechetVar_def M σR i).symm
      _ ≤ ε := hloc.1 i
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Proposition 3.9 (columns): if $M$ is $\epsilon$-local, then
$\|\psi(c_j) - r_{\Psi(j)}\|_2 \le \epsilon^{1/2}$ for any column snapping index selection
$\Psi$. -/
theorem norm_colBarycenter_sub_rowVec_snapping_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hloc : IsEpsLocal M σR σC ε)
    {Ψ : Fin n → Fin m} (hΨ : IsColSnappingIndex M σC Ψ) (j : Fin n) :
    ‖colBarycenter M σC j - rowVec M (Ψ j)‖ ≤ Real.sqrt ε := by
  have hsq : ‖colBarycenter M σC j - rowVec M (Ψ j)‖ ^ 2 ≤ ε := by
    calc
      ‖colBarycenter M σC j - rowVec M (Ψ j)‖ ^ 2
        = ∑ i : Fin m, colWeightMatrix M σC j i *
            ‖colBarycenter M σC j - rowVec M (Ψ j)‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_colWeightMatrix_eq_one hM σC j, one_mul]
      _ ≤ ∑ i : Fin m, colWeightMatrix M σC j i * ‖colBarycenter M σC j - rowVec M i‖ ^ 2 := by
          refine Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left ?_
            (colWeightMatrix_nonneg hM σC j i))
          rw [sq, sq]; exact mul_le_mul (hΨ j i) (hΨ j i) (norm_nonneg _) (norm_nonneg _)
      _ = colFrechetVar M σC j := (colFrechetVar_def M σC j).symm
      _ ≤ ε := hloc.2 j
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Snapping distance bound for an arbitrary row snapping barycentric map $\Phi : \mathcal{R} \to
\mathcal{C}$. -/
theorem norm_rowBarycenter_sub_snappingMap_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hloc : IsEpsLocal M σR σC ε) {Φ : rowFinset M → colFinset M}
    (hΦ : IsRowSnappingMap M σR Φ) (r : rowFinset M) {i : Fin m} (hi : rowVec M i = r.1) :
    ‖rowBarycenter M σR i - (Φ r).1‖ ≤ Real.sqrt ε := by
  obtain ⟨i₀, hi₀, k, hk, hmin⟩ := hΦ r
  rw [rowBarycenter_eq_of_rowVec_eq σR (hi.trans hi₀.symm), ← hk]
  have hsq : ‖rowBarycenter M σR i₀ - colVec M k‖ ^ 2 ≤ ε := by
    calc
      ‖rowBarycenter M σR i₀ - colVec M k‖ ^ 2
        = ∑ j : Fin n, rowWeightMatrix M σR i₀ j * ‖rowBarycenter M σR i₀ - colVec M k‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_rowWeightMatrix_eq_one hM σR i₀, one_mul]
      _ ≤ ∑ j : Fin n, rowWeightMatrix M σR i₀ j * ‖rowBarycenter M σR i₀ - colVec M j‖ ^ 2 := by
          refine Finset.sum_le_sum (fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (rowWeightMatrix_nonneg hM σR i₀ j))
          rw [sq, sq]; exact mul_le_mul (hmin j) (hmin j) (norm_nonneg _) (norm_nonneg _)
      _ = rowFrechetVar M σR i₀ := (rowFrechetVar_def M σR i₀).symm
      _ ≤ ε := hloc.1 i₀
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Snapping distance bound for an arbitrary column snapping barycentric map $\Psi : \mathcal{C}
\to \mathcal{R}$. -/
theorem norm_colBarycenter_sub_snappingMap_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hloc : IsEpsLocal M σR σC ε) {Ψ : colFinset M → rowFinset M}
    (hΨ : IsColSnappingMap M σC Ψ) (c : colFinset M) {j : Fin n} (hj : colVec M j = c.1) :
    ‖colBarycenter M σC j - (Ψ c).1‖ ≤ Real.sqrt ε := by
  obtain ⟨j₀, hj₀, l, hl, hmin⟩ := hΨ c
  rw [colBarycenter_eq_of_colVec_eq σC (hj.trans hj₀.symm), ← hl]
  have hsq : ‖colBarycenter M σC j₀ - rowVec M l‖ ^ 2 ≤ ε := by
    calc
      ‖colBarycenter M σC j₀ - rowVec M l‖ ^ 2
        = ∑ i : Fin m, colWeightMatrix M σC j₀ i * ‖colBarycenter M σC j₀ - rowVec M l‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_colWeightMatrix_eq_one hM σC j₀, one_mul]
      _ ≤ ∑ i : Fin m, colWeightMatrix M σC j₀ i * ‖colBarycenter M σC j₀ - rowVec M i‖ ^ 2 := by
          refine Finset.sum_le_sum (fun i _ ↦
            mul_le_mul_of_nonneg_left ?_ (colWeightMatrix_nonneg hM σC j₀ i))
          rw [sq, sq]; exact mul_le_mul (hmin i) (hmin i) (norm_nonneg _) (norm_nonneg _)
      _ = colFrechetVar M σC j₀ := (colFrechetVar_def M σC j₀).symm
      _ ≤ ε := hloc.2 j₀
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Snapping distance bound for the canonical snapped column vector `rowSnappingVec`. -/
theorem norm_rowBarycenter_sub_rowSnappingVec_le [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hloc : IsEpsLocal M σR σC ε) (i : Fin m) :
    ‖rowBarycenter M σR i - rowSnappingVec M σR i‖ ≤ Real.sqrt ε :=
  norm_rowBarycenter_sub_colVec_snapping_le hM hloc (isRowSnappingIndex_rowSnappingIndex M σR) i

/-- Snapping distance bound for the canonical snapped row vector `colSnappingVec`. -/
theorem norm_colBarycenter_sub_colSnappingVec_le [NeZero m] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hloc : IsEpsLocal M σR σC ε) (j : Fin n) :
    ‖colBarycenter M σC j - colSnappingVec M σC j‖ ≤ Real.sqrt ε :=
  norm_colBarycenter_sub_rowVec_snapping_le hM hloc (isColSnappingIndex_colSnappingIndex M σC) j

/-! ### 5. Euclidean Quadratic Jensen Inequality and Round-Trip Bounds (Proposition 3.10) -/

/-- Euclidean squared-norm Jensen inequality: for any probability vector $w \in \Delta^{k-1}$ and
vectors $z_1, \dots, z_k \in \mathbb{R}^d$,
$\|\sum_{j=1}^k w_j z_j\|_2^2 \le \sum_{j=1}^k w_j \|z_j\|_2^2$. -/
theorem sq_norm_sum_smul_le {w : Fin k → ℝ} (hw : IsProbVec w)
    (z : Fin k → EuclideanSpace ℝ (Fin d)) :
    ‖∑ j : Fin k, w j • z j‖ ^ 2 ≤ ∑ j : Fin k, w j * ‖z j‖ ^ 2 := by
  have h0 := frechet_bias_variance_decomp hw z 0
  simp only [zero_sub, norm_neg] at h0; rw [h0]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    (fun j _ ↦ mul_nonneg (hw.1 j) (sq_nonneg ‖(∑ l : Fin k, w l • z l) - z j‖))]

/-- Proposition 3.10 (rows): if $M$ is $\epsilon$-covered, then
$\|r_i - \psi \circ \phi(r_i)\|_2 \le \epsilon^{1/2}$. -/
theorem norm_rowVec_sub_rowRoundtrip_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hcov : IsEpsCovered M σR σC ε) (i : Fin m) :
    ‖rowVec M i - rowRoundtrip M σR σC i‖ ≤ Real.sqrt ε := by
  have hdiff : rowVec M i - rowRoundtrip M σR σC i =
      ∑ j : Fin n, rowWeightMatrix M σR i j • (rowVec M i - colBarycenter M σC j) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_rowWeightMatrix_eq_one hM σR i,
      one_smul, rowRoundtrip_def]
  have hsq : ‖rowVec M i - rowRoundtrip M σR σC i‖ ^ 2 ≤ ε := by
    calc
      ‖rowVec M i - rowRoundtrip M σR σC i‖ ^ 2
        ≤ ∑ j : Fin n, rowWeightMatrix M σR i j * ‖rowVec M i - colBarycenter M σC j‖ ^ 2 := by
          rw [hdiff]; exact sq_norm_sum_smul_le (rowWeightMatrix_isProbVec hM σR i) _
      _ = rowCovering M σR σC i := (rowCovering_def M σR σC i).symm
      _ ≤ ε := hcov.1 i
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Proposition 3.10 (columns): if $M$ is $\epsilon$-covered, then
$\|c_j - \phi \circ \psi(c_j)\|_2 \le \epsilon^{1/2}$. -/
theorem norm_colVec_sub_colRoundtrip_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {ε : ℝ} (hcov : IsEpsCovered M σR σC ε) (j : Fin n) :
    ‖colVec M j - colRoundtrip M σR σC j‖ ≤ Real.sqrt ε := by
  have hdiff : colVec M j - colRoundtrip M σR σC j =
      ∑ i : Fin m, colWeightMatrix M σC j i • (colVec M j - rowBarycenter M σR i) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_colWeightMatrix_eq_one hM σC j,
      one_smul, colRoundtrip_def]
  have hsq : ‖colVec M j - colRoundtrip M σR σC j‖ ^ 2 ≤ ε := by
    calc
      ‖colVec M j - colRoundtrip M σR σC j‖ ^ 2
        ≤ ∑ i : Fin m, colWeightMatrix M σC j i * ‖colVec M j - rowBarycenter M σR i‖ ^ 2 := by
          rw [hdiff]; exact sq_norm_sum_smul_le (colWeightMatrix_isProbVec hM σC j) _
      _ = colCovering M σR σC j := (colCovering_def M σR σC j).symm
      _ ≤ ε := hcov.2 j
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Proposition 3.10 (rows) stated directly for any genuine affine
extension $\psi : \mathrm{conv}(\mathcal{C}) \to \mathrm{conv}(\mathcal{R})$. -/
theorem norm_rowVec_sub_affineExt_rowBarycenter_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcov : IsEpsCovered M σR σC ε)
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsAffineColBarycenterExt M σC ψ) (i : Fin m) :
    ‖rowVec M i - ψ (rowBarycenter M σR i)‖ ≤ Real.sqrt ε := by
  rw [hψ.apply_rowBarycenter_eq_rowRoundtrip hM i]
  exact norm_rowVec_sub_rowRoundtrip_le hM hcov i

/-- Proposition 3.10 (columns) stated directly for any genuine affine
extension $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$. -/
theorem norm_colVec_sub_affineExt_colBarycenter_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcov : IsEpsCovered M σR σC ε)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsAffineRowBarycenterExt M σR φ) (j : Fin n) :
    ‖colVec M j - φ (colBarycenter M σC j)‖ ≤ Real.sqrt ε := by
  rw [hφ.apply_colBarycenter_eq_colRoundtrip hM j]
  exact norm_colVec_sub_colRoundtrip_le hM hcov j

/-! ### 6. Derived Lipschitz Constants (Appendix E, Proposition E.1) and Softmax Witness -/

/-- The $\ell_1$ distance $\|w_1 - w_2\|_1 = \sum_{k=1}^d |w_{1,k} - w_{2,k}|$. -/
def l1Dist (w₁ w₂ : Fin d → ℝ) : ℝ := ∑ k : Fin d, |w₁ k - w₂ k|

theorem l1Dist_def (w₁ w₂ : Fin d → ℝ) : l1Dist w₁ w₂ = ∑ k : Fin d, |w₁ k - w₂ k| := by rfl

theorem l1Dist_nonneg (w₁ w₂ : Fin d → ℝ) : 0 ≤ l1Dist w₁ w₂ :=
  Finset.sum_nonneg (fun k _ ↦ abs_nonneg (w₁ k - w₂ k))

/-- Identification of `l1Dist` with Mathlib's canonical `PiLp 1` distance. -/
theorem l1Dist_eq_dist_toLp_one (w₁ w₂ : Fin d → ℝ) :
    l1Dist w₁ w₂ = dist (WithLp.toLp 1 w₁) (WithLp.toLp 1 w₂) := by
  rw [PiLp.dist_eq_of_L1, l1Dist_def]
  simp [Real.dist_eq]

/-- A normalization kernel $\sigma$ has Lipschitz constant $L_\sigma$ from
$(\mathbb{R}_+^d \setminus \{0\}, \|\cdot\|_2)$ to $(\Delta^{d-1}, \|\cdot\|_1)$ if
$\|\sigma(x) - \sigma(y)\|_1 \le L_\sigma \|x - y\|_2$ for all
$x, y \in \mathbb{R}_+^d \setminus \{0\}$. -/
def IsKernelL2ToL1Lipschitz (σ : NormalizationKernel d) (Lσ : ℝ) : Prop :=
  ∀ x ∈ NonnegNonzeroVec d, ∀ y ∈ NonnegNonzeroVec d, l1Dist (σ x) (σ y) ≤ Lσ * ‖x - y‖

theorem isKernelL2ToL1Lipschitz_def (σ : NormalizationKernel d) (Lσ : ℝ) :
    IsKernelL2ToL1Lipschitz σ Lσ ↔
      ∀ x ∈ NonnegNonzeroVec d, ∀ y ∈ NonnegNonzeroVec d,
        l1Dist (σ x) (σ y) ≤ Lσ * ‖x - y‖ := by rfl

/-- The maximum Euclidean norm $\max_{j} \|c_j\|_2$ of the columns of $M$. -/
def maxColNorm [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖colVec M j‖)

/-- The maximum Euclidean norm $\max_{i} \|r_i\|_2$ of the rows of $M$. -/
def maxRowNorm [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖rowVec M i‖)

theorem norm_colVec_le_maxColNorm [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖colVec M j‖ ≤ maxColNorm M :=
  Finset.le_sup' (fun k : Fin n ↦ ‖colVec M k‖) (Finset.mem_univ j)

theorem norm_rowVec_le_maxRowNorm [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖rowVec M i‖ ≤ maxRowNorm M :=
  Finset.le_sup' (fun k : Fin m ↦ ‖rowVec M k‖) (Finset.mem_univ i)

theorem maxColNorm_nonneg [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxColNorm M :=
  le_trans (norm_nonneg (colVec M 0)) (norm_colVec_le_maxColNorm M 0)

theorem maxRowNorm_nonneg [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ maxRowNorm M :=
  le_trans (norm_nonneg (rowVec M 0)) (norm_rowVec_le_maxRowNorm M 0)

/-- Proposition E.1 (rows): derived Lipschitz bound for $\phi$ from an
$(\ell_2, \ell_1)$-Lipschitz row normalization kernel $\sigma_R$. -/
theorem norm_rowBarycenter_sub_le_of_kernelLipschitz [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {LσR : ℝ}
    (hLipR : IsKernelL2ToL1Lipschitz σR LσR) (i₁ i₂ : Fin m) :
    ‖rowBarycenter M σR i₁ - rowBarycenter M σR i₂‖ ≤
      (LσR * maxColNorm M) * ‖rowVec M i₁ - rowVec M i₂‖ := by
  have hdiff : rowBarycenter M σR i₁ - rowBarycenter M σR i₂ =
      ∑ j : Fin n, (rowWeightMatrix M σR i₁ j - rowWeightMatrix M σR i₂ j) • colVec M j := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, rowBarycenter_def, rowBarycenter_def]
  calc
    ‖rowBarycenter M σR i₁ - rowBarycenter M σR i₂‖
      ≤ ∑ j : Fin n, ‖(rowWeightMatrix M σR i₁ j - rowWeightMatrix M σR i₂ j) • colVec M j‖ := by
        rw [hdiff]; exact norm_sum_le _ _
    _ = ∑ j : Fin n, |rowWeightMatrix M σR i₁ j - rowWeightMatrix M σR i₂ j| * ‖colVec M j‖ := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_); rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |rowWeightMatrix M σR i₁ j - rowWeightMatrix M σR i₂ j| * maxColNorm M :=
        Finset.sum_le_sum (fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_colVec_le_maxColNorm M j) (abs_nonneg _))
    _ = l1Dist (σR (rowVec M i₁)) (σR (rowVec M i₂)) * maxColNorm M := by
        rw [← Finset.sum_mul, l1Dist_def]; simp [rowWeightMatrix_apply]
    _ ≤ (LσR * ‖rowVec M i₁ - rowVec M i₂‖) * maxColNorm M :=
        mul_le_mul_of_nonneg_right
          (hLipR (rowVec M i₁) (rowVec_mem_nonnegNonzeroVec hM i₁)
            (rowVec M i₂) (rowVec_mem_nonnegNonzeroVec hM i₂)) (maxColNorm_nonneg M)
    _ = (LσR * maxColNorm M) * ‖rowVec M i₁ - rowVec M i₂‖ := by ring

/-- Proposition E.1 (columns): derived Lipschitz bound for $\psi$ from
an $(\ell_2, \ell_1)$-Lipschitz column normalization kernel $\sigma_C$. -/
theorem norm_colBarycenter_sub_le_of_kernelLipschitz [NeZero m] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σC : NormalizationKernel m} {LσC : ℝ}
    (hLipC : IsKernelL2ToL1Lipschitz σC LσC) (j₁ j₂ : Fin n) :
    ‖colBarycenter M σC j₁ - colBarycenter M σC j₂‖ ≤
      (LσC * maxRowNorm M) * ‖colVec M j₁ - colVec M j₂‖ := by
  have hdiff : colBarycenter M σC j₁ - colBarycenter M σC j₂ =
      ∑ i : Fin m, (colWeightMatrix M σC j₁ i - colWeightMatrix M σC j₂ i) • rowVec M i := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, colBarycenter_def, colBarycenter_def]
  calc
    ‖colBarycenter M σC j₁ - colBarycenter M σC j₂‖
      ≤ ∑ i : Fin m, ‖(colWeightMatrix M σC j₁ i - colWeightMatrix M σC j₂ i) • rowVec M i‖ := by
        rw [hdiff]; exact norm_sum_le _ _
    _ = ∑ i : Fin m, |colWeightMatrix M σC j₁ i - colWeightMatrix M σC j₂ i| * ‖rowVec M i‖ := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_); rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin m, |colWeightMatrix M σC j₁ i - colWeightMatrix M σC j₂ i| * maxRowNorm M :=
        Finset.sum_le_sum (fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_rowVec_le_maxRowNorm M i) (abs_nonneg _))
    _ = l1Dist (σC (colVec M j₁)) (σC (colVec M j₂)) * maxRowNorm M := by
        rw [← Finset.sum_mul, l1Dist_def]; simp [colWeightMatrix_apply]
    _ ≤ (LσC * ‖colVec M j₁ - colVec M j₂‖) * maxRowNorm M :=
        mul_le_mul_of_nonneg_right
          (hLipC (colVec M j₁) (colVec_mem_nonnegNonzeroVec hM j₁)
            (colVec M j₂) (colVec_mem_nonnegNonzeroVec hM j₂)) (maxRowNorm_nonneg M)
    _ = (LσC * maxRowNorm M) * ‖colVec M j₁ - colVec M j₂‖ := by ring

private theorem abs_inv_one_add_exp_sub_le (a b : ℝ) :
    |(1 + Real.exp a)⁻¹ - (1 + Real.exp b)⁻¹| ≤ (1 / 4 : ℝ) * |a - b| := by
  let g : ℝ → ℝ := fun t ↦ (1 + Real.exp t)⁻¹
  have hg : ∀ t : ℝ, HasDerivAt g (-(Real.exp t) / (1 + Real.exp t) ^ 2) t := fun t ↦ by
    have hpos : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
    exact ((Real.hasDerivAt_exp t).const_add (1 : ℝ)).inv hpos
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖-(Real.exp t) / (1 + Real.exp t) ^ 2‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hden : 0 < (1 + Real.exp t) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hexp, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [sq_nonneg (1 - Real.exp t)]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg t).hasDerivWithinAt) hbound convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [g, Real.norm_eq_abs] using hmv

/-- Non-vacuity witness for Proposition E.1: the 2D softmax
normalization kernel from Example 3.2 is globally $(\ell_2, \ell_1)$-Lipschitz on
$\mathbb{R}_+^2 \setminus \{0\}$ with Lipschitz constant $\sqrt{2}/2$. -/
theorem isKernelL2ToL1Lipschitz_softmax_two :
    IsKernelL2ToL1Lipschitz (softmaxNormalizationKernel 2) (Real.sqrt 2 / 2) := by
  intro x _ y _
  have hsoft0 : ∀ z : EuclideanSpace ℝ (Fin 2),
      softmaxNormalizationKernel 2 z 0 = (1 + Real.exp (z 1 - z 0))⁻¹ := fun z ↦ by
    rw [softmaxNormalizationKernel_apply, Fin.sum_univ_two]
    have h0 : Real.exp (z 0) ≠ 0 := ne_of_gt (Real.exp_pos (z 0))
    have h1 : 1 + Real.exp (z 1 - z 0) ≠ 0 := by linarith [Real.exp_pos (z 1 - z 0)]
    have hsum : Real.exp (z 0) + Real.exp (z 1) ≠ 0 := by
      linarith [Real.exp_pos (z 0), Real.exp_pos (z 1)]
    rw [div_eq_iff hsum, inv_mul_eq_div, eq_div_iff h1, Real.exp_sub]
    field_simp
  have hsoft1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      softmaxNormalizationKernel 2 z 1 = 1 - softmaxNormalizationKernel 2 z 0 := fun z ↦ by
    have hsum : softmaxNormalizationKernel 2 z 0 + softmaxNormalizationKernel 2 z 1 = 1 := by
      rw [softmaxNormalizationKernel_apply, softmaxNormalizationKernel_apply, ← add_div,
        Fin.sum_univ_two, div_self (by linarith [Real.exp_pos (z 0), Real.exp_pos (z 1)])]
    linarith
  have hl1 : l1Dist (softmaxNormalizationKernel 2 x) (softmaxNormalizationKernel 2 y) =
      2 * |(1 + Real.exp (x 1 - x 0))⁻¹ - (1 + Real.exp (y 1 - y 0))⁻¹| := by
    rw [l1Dist_def, Fin.sum_univ_two, hsoft1 x, hsoft1 y, hsoft0 x, hsoft0 y]
    have hsub : (1 - (1 + Real.exp (x 1 - x 0))⁻¹) - (1 - (1 + Real.exp (y 1 - y 0))⁻¹) =
        -((1 + Real.exp (x 1 - x 0))⁻¹ - (1 + Real.exp (y 1 - y 0))⁻¹) := by ring
    rw [hsub, abs_neg]; ring
  have hcs : |(x 1 - x 0) - (y 1 - y 0)| ≤ Real.sqrt 2 * ‖x - y‖ := by
    have hsq_norm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hsq : ((x 1 - x 0) - (y 1 - y 0)) ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq_norm]
      nlinarith [sq_nonneg ((x 1 - y 1) + (x 0 - y 0))]
    rw [← Real.sqrt_sq_eq_abs]
    calc
      Real.sqrt (((x 1 - x 0) - (y 1 - y 0)) ^ 2)
        ≤ Real.sqrt ((Real.sqrt 2 * ‖x - y‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * ‖x - y‖ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))
  calc
    l1Dist (softmaxNormalizationKernel 2 x) (softmaxNormalizationKernel 2 y)
      = 2 * |(1 + Real.exp (x 1 - x 0))⁻¹ - (1 + Real.exp (y 1 - y 0))⁻¹| := hl1
    _ ≤ 2 * ((1 / 4 : ℝ) * |(x 1 - x 0) - (y 1 - y 0)|) :=
        mul_le_mul_of_nonneg_left (abs_inv_one_add_exp_sub_le _ _) (by norm_num)
    _ ≤ 2 * ((1 / 4 : ℝ) * (Real.sqrt 2 * ‖x - y‖)) := by linarith
    _ = (Real.sqrt 2 / 2) * ‖x - y‖ := by ring

end Papers.arxiv_2606_02841

end

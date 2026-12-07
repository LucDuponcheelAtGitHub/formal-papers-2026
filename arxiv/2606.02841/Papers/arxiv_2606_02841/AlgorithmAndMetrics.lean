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

public import Papers.arxiv_2606_02841.CoherentMatrices
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Coherence Regularization Algorithm (`Coh`) and Interpretability Metrics

This module formalizes under standard Lean axioms Algorithm 1, the Appendix A
implementation identities, and the Section 5.1 quantitative interpretability
metrics of `arXiv:2606.02841v1`:

1. **Coherence Regularization Algorithm (`Coh`) and Implementation Identities** (Section 4 &
   Appendix A): mean pairwise row and column scale factors $\bar{d}_R$ and $\bar{d}_C$,
   scale-normalized variances and coverings, inner-product expansion identities for row and column
   coverings, the target threshold hinge operator $[x - \tau]_+ = \max(0, x - \tau)$, genuine
   worst-$k$ aggregation `topKMean` (supremum of subset means over all $k$-element subsets), the
   variance, covering, and total coherence losses `cohVarLoss`, `cohCovLoss`, `cohLoss`, the
   exact Algorithm 1 specialization `algCoh` (squared-$L^1$ kernels with mean pairwise scale
   normalization), and the full-range equivalence `cohLoss_unitScale_eq_zero_iff_isEpsCoherent`
   for every $1 \le k_R \le m$ and $1 \le k_C \le n$.
2. **Metrics for Interpretability** (Section 5.1): the discrete component score (`compScore`) with
   its partition identity, $[0, 1]$ range, unit-score characterization by single-component
   concentration, and vanishing characterization by uniform component activation; the angular Mean
   Resultant Length (`mrl`) and doubled-angle Mean Resultant Length (`mrl180`) with their $[0, 1]$
   bounds, single-angle unit-score theorem, and antipodal cancellation versus unit selectivity on
   $\{\theta_0, \theta_0 + \pi\}$; and the $1\%$-of-maximum active-feature sparsity predicate
   (`isFeatureActive`).

## Main declarations

* `Papers.arxiv_2606_02841.meanPairwiseRowDist`, `Papers.arxiv_2606_02841.meanPairwiseColDist`,
  `Papers.arxiv_2606_02841.normalizedRowVar`, `Papers.arxiv_2606_02841.normalizedRowCov`,
  `Papers.arxiv_2606_02841.normalizedColVar`, `Papers.arxiv_2606_02841.normalizedColCov`,
  `Papers.arxiv_2606_02841.rowCovering_eq_sq_norm_sub_two_inner_add_sum`,
  `Papers.arxiv_2606_02841.colCovering_eq_sq_norm_sub_two_inner_add_sum`,
  `Papers.arxiv_2606_02841.thresholdExcess`, `Papers.arxiv_2606_02841.topKMean`,
  `Papers.arxiv_2606_02841.topKMean_one_eq_max`,
  `Papers.arxiv_2606_02841.topKMean_full_eq_mean`,
  `Papers.arxiv_2606_02841.topKMean_eq_zero_iff`,
  `Papers.arxiv_2606_02841.cohVarLoss`, `Papers.arxiv_2606_02841.cohCovLoss`,
  `Papers.arxiv_2606_02841.cohLoss`, `Papers.arxiv_2606_02841.algCoh`,
  `Papers.arxiv_2606_02841.cohLoss_unitScale_eq_zero_iff_isEpsCoherent`
* `Papers.arxiv_2606_02841.componentActivation`,
  `Papers.arxiv_2606_02841.maxComponentActivation`, `Papers.arxiv_2606_02841.compScore`,
  `Papers.arxiv_2606_02841.compScore_nonneg`, `Papers.arxiv_2606_02841.compScore_le_one`,
  `Papers.arxiv_2606_02841.compScore_eq_one_iff`,
  `Papers.arxiv_2606_02841.compScore_eq_zero_iff`,
  `Papers.arxiv_2606_02841.mrl`, `Papers.arxiv_2606_02841.mrl180`,
  `Papers.arxiv_2606_02841.mrl_nonneg`, `Papers.arxiv_2606_02841.mrl_le_one`,
  `Papers.arxiv_2606_02841.mrl_eq_one_of_single_angle`,
  `Papers.arxiv_2606_02841.mrl_antipodal_pair_eq_zero`,
  `Papers.arxiv_2606_02841.mrl180_antipodal_pair_eq_one`,
  `Papers.arxiv_2606_02841.isFeatureActive`

## Source correspondence

* `main.tex`, Section 4 (Algorithm 1, lines 335--377) & Appendix A (lines 624--675).
* `main.tex`, Section 5.1 (lines 406--439).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02841

open scoped BigOperators Matrix InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {m n d K : ℕ}

/-! ### 1. Coherence Regularization Algorithm (`Coh`) and Implementation Identities -/

/-- The mean pairwise Euclidean distance
$\bar{d}_R = \binom{m}{2}^{-1} \sum_{i < k} \|r_i - r_k\|_2$ among the rows of $M$. -/
def meanPairwiseRowDist (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
    ‖rowVec M p.1 - rowVec M p.2‖) / (Nat.choose m 2 : ℝ)

/-- The mean pairwise Euclidean distance
$\bar{d}_C = \binom{n}{2}^{-1} \sum_{j < k} \|c_j - c_k\|_2$ among the columns of $M$. -/
def meanPairwiseColDist (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    ‖colVec M p.1 - colVec M p.2‖) / (Nat.choose n 2 : ℝ)

theorem meanPairwiseRowDist_def (M : Matrix (Fin m) (Fin n) ℝ) :
    meanPairwiseRowDist M =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        ‖rowVec M p.1 - rowVec M p.2‖) / (Nat.choose m 2 : ℝ) := by rfl

theorem meanPairwiseColDist_def (M : Matrix (Fin m) (Fin n) ℝ) :
    meanPairwiseColDist M =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ‖colVec M p.1 - colVec M p.2‖) / (Nat.choose n 2 : ℝ) := by rfl

/-- The mean pairwise row distance $\bar{d}_R$ is non-negative. -/
theorem meanPairwiseRowDist_nonneg (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ meanPairwiseRowDist M :=
  div_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) (Nat.cast_nonneg _)

/-- The mean pairwise column distance $\bar{d}_C$ is non-negative. -/
theorem meanPairwiseColDist_nonneg (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ meanPairwiseColDist M :=
  div_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) (Nat.cast_nonneg _)

/-- If $M$ has at least one pair of distinct rows $r_{i_1} \neq r_{i_2}$ with $i_1 < i_2$, then
$\bar{d}_R > 0$. -/
theorem meanPairwiseRowDist_pos {M : Matrix (Fin m) (Fin n) ℝ} {i₁ i₂ : Fin m}
    (hlt : i₁ < i₂) (hne : rowVec M i₁ ≠ rowVec M i₂) :
    0 < meanPairwiseRowDist M := by
  have hm : 2 ≤ m := by omega
  have hchoose : 0 < (Nat.choose m 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hsum : 0 < ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
      ‖rowVec M p.1 - rowVec M p.2‖ :=
    Finset.sum_pos' (fun _ _ ↦ norm_nonneg _)
      ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, norm_sub_pos_iff.mpr hne⟩
  exact div_pos hsum hchoose

/-- If $M$ has at least one pair of distinct columns $c_{j_1} \neq c_{j_2}$ with $j_1 < j_2$, then
$\bar{d}_C > 0$. -/
theorem meanPairwiseColDist_pos {M : Matrix (Fin m) (Fin n) ℝ} {j₁ j₂ : Fin n}
    (hlt : j₁ < j₂) (hne : colVec M j₁ ≠ colVec M j₂) :
    0 < meanPairwiseColDist M := by
  have hn : 2 ≤ n := by omega
  have hchoose : 0 < (Nat.choose n 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hsum : 0 < ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      ‖colVec M p.1 - colVec M p.2‖ :=
    Finset.sum_pos' (fun _ _ ↦ norm_nonneg _)
      ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, norm_sub_pos_iff.mpr hne⟩
  exact div_pos hsum hchoose

/-- Scale-normalized Fréchet variance $\mathrm{Var}_R(r_i) / \bar{d}_C^2$ of row $i$. -/
def normalizedRowVar (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (dBarC : ℝ) (i : Fin m) : ℝ := rowFrechetVar M σR i / dBarC ^ 2

/-- Scale-normalized covering $\mathrm{Cov}_R(r_i) / \bar{d}_R^2$ of row $i$. -/
def normalizedRowCov (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR : ℝ) (i : Fin m) : ℝ :=
  rowCovering M σR σC i / dBarR ^ 2

/-- Scale-normalized Fréchet variance $\mathrm{Var}_C(c_j) / \bar{d}_R^2$ of column $j$. -/
def normalizedColVar (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (dBarR : ℝ) (j : Fin n) : ℝ := colFrechetVar M σC j / dBarR ^ 2

/-- Scale-normalized covering $\mathrm{Cov}_C(c_j) / \bar{d}_C^2$ of column $j$. -/
def normalizedColCov (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarC : ℝ) (j : Fin n) : ℝ :=
  colCovering M σR σC j / dBarC ^ 2

theorem normalizedRowVar_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (dBarC : ℝ) (i : Fin m) :
    normalizedRowVar M σR dBarC i = rowFrechetVar M σR i / dBarC ^ 2 := by rfl

theorem normalizedRowCov_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR : ℝ) (i : Fin m) :
    normalizedRowCov M σR σC dBarR i = rowCovering M σR σC i / dBarR ^ 2 := by rfl

theorem normalizedColVar_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (dBarR : ℝ) (j : Fin n) :
    normalizedColVar M σC dBarR j = colFrechetVar M σC j / dBarR ^ 2 := by rfl

theorem normalizedColCov_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarC : ℝ) (j : Fin n) :
    normalizedColCov M σR σC dBarC j = colCovering M σR σC j / dBarC ^ 2 := by rfl

@[simp] theorem normalizedRowVar_one (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) : normalizedRowVar M σR 1 i = rowFrechetVar M σR i := by simp [normalizedRowVar]

@[simp] theorem normalizedRowCov_one (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (i : Fin m) :
    normalizedRowCov M σR σC 1 i = rowCovering M σR σC i := by simp [normalizedRowCov]

@[simp] theorem normalizedColVar_one (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) : normalizedColVar M σC 1 j = colFrechetVar M σC j := by simp [normalizedColVar]

@[simp] theorem normalizedColCov_one (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (j : Fin n) :
    normalizedColCov M σR σC 1 j = colCovering M σR σC j := by simp [normalizedColCov]

theorem normalizedRowVar_nonneg {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    (σR : NormalizationKernel n) (dBarC : ℝ) (i : Fin m) :
    0 ≤ normalizedRowVar M σR dBarC i :=
  div_nonneg (rowFrechetVar_nonneg hM σR i) (sq_nonneg dBarC)

theorem normalizedRowCov_nonneg {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    (σR : NormalizationKernel n) (σC : NormalizationKernel m) (dBarR : ℝ) (i : Fin m) :
    0 ≤ normalizedRowCov M σR σC dBarR i :=
  div_nonneg (rowCovering_nonneg hM σR σC i) (sq_nonneg dBarR)

theorem normalizedColVar_nonneg {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    (σC : NormalizationKernel m) (dBarR : ℝ) (j : Fin n) :
    0 ≤ normalizedColVar M σC dBarR j :=
  div_nonneg (colFrechetVar_nonneg hM σC j) (sq_nonneg dBarR)

theorem normalizedColCov_nonneg {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    (σR : NormalizationKernel n) (σC : NormalizationKernel m) (dBarC : ℝ) (j : Fin n) :
    0 ≤ normalizedColCov M σR σC dBarC j :=
  div_nonneg (colCovering_nonneg hM σR σC j) (sq_nonneg dBarC)

/-- Inner-product expansion identity for the row covering $\mathrm{Cov}_R(r_i)$:
$\mathrm{Cov}_R(r_i) = \|r_i\|_2^2 - 2\langle r_i, \psi(\phi(r_i))\rangle +
\sum_{j=1}^n W_{ij} \|\psi(c_j)\|_2^2$. -/
theorem rowCovering_eq_sq_norm_sub_two_inner_add_sum {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (σC : NormalizationKernel m)
    (i : Fin m) :
    rowCovering M σR σC i =
      ‖rowVec M i‖ ^ 2 - 2 * ⟪rowVec M i, rowRoundtrip M σR σC i⟫_ℝ +
        ∑ j : Fin n, rowWeightMatrix M σR i j * ‖colBarycenter M σC j‖ ^ 2 := by
  have hterm : ∀ j : Fin n,
      rowWeightMatrix M σR i j * ‖rowVec M i - colBarycenter M σC j‖ ^ 2 =
        (rowWeightMatrix M σR i j * ‖rowVec M i‖ ^ 2 -
          2 * ⟪rowVec M i, rowWeightMatrix M σR i j • colBarycenter M σC j⟫_ℝ) +
          rowWeightMatrix M σR i j * ‖colBarycenter M σC j‖ ^ 2 := fun j ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right]; ring
  simp_rw [rowCovering_def, hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_rowWeightMatrix_eq_one hM σR i, one_mul, ← Finset.mul_sum, ← inner_sum,
    rowRoundtrip_def]

/-- Inner-product expansion identity for the column covering $\mathrm{Cov}_C(c_j)$:
$\mathrm{Cov}_C(c_j) = \|c_j\|_2^2 - 2\langle c_j, \phi(\psi(c_j))\rangle +
\sum_{i=1}^m V_{ji} \|\phi(r_i)\|_2^2$. -/
theorem colCovering_eq_sq_norm_sub_two_inner_add_sum {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (σC : NormalizationKernel m)
    (j : Fin n) :
    colCovering M σR σC j =
      ‖colVec M j‖ ^ 2 - 2 * ⟪colVec M j, colRoundtrip M σR σC j⟫_ℝ +
        ∑ i : Fin m, colWeightMatrix M σC j i * ‖rowBarycenter M σR i‖ ^ 2 := by
  have hterm : ∀ i : Fin m,
      colWeightMatrix M σC j i * ‖colVec M j - rowBarycenter M σR i‖ ^ 2 =
        (colWeightMatrix M σC j i * ‖colVec M j‖ ^ 2 -
          2 * ⟪colVec M j, colWeightMatrix M σC j i • rowBarycenter M σR i⟫_ℝ) +
          colWeightMatrix M σC j i * ‖rowBarycenter M σR i‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right]; ring
  simp_rw [colCovering_def, hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_colWeightMatrix_eq_one hM σC j, one_mul, ← Finset.mul_sum, ← inner_sum,
    colRoundtrip_def]

/-- Target threshold hinge operator $[x - \tau]_+ = \max(0, x - \tau)$ penalizing values exceeding
a target threshold $\tau \in \mathbb{R}$. -/
def thresholdExcess (τ x : ℝ) : ℝ := max 0 (x - τ)

theorem thresholdExcess_def (τ x : ℝ) : thresholdExcess τ x = max 0 (x - τ) := by rfl

theorem thresholdExcess_nonneg (τ x : ℝ) : 0 ≤ thresholdExcess τ x := le_max_left 0 (x - τ)

theorem sub_le_thresholdExcess (τ x : ℝ) : x - τ ≤ thresholdExcess τ x := le_max_right 0 (x - τ)

@[simp, grind =] theorem thresholdExcess_eq_zero_iff {τ x : ℝ} :
    thresholdExcess τ x = 0 ↔ x ≤ τ := by
  rw [thresholdExcess, max_eq_left_iff, sub_nonpos]

/-- Genuine worst-$k$ aggregation operator
$\mathrm{TopK}(f, k) = \max_{|S| = k} \frac{1}{k} \sum_{i \in S} f(i)$,
computing the mean of the $k$ largest values of $f : \mathrm{Fin}\, d \to \mathbb{R}$ when
$1 \le k \le d$ (and $0$ outside that range). -/
def topKMean (k : ℕ) (f : Fin d → ℝ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ d then
    (Finset.powersetCard k (Finset.univ : Finset (Fin d))).sup'
      (Finset.powersetCard_nonempty.mpr (by simpa using h.2))
      (fun S ↦ (∑ i ∈ S, f i) / (k : ℝ))
  else 0

theorem topKMean_def (k : ℕ) (f : Fin d → ℝ) :
    topKMean k f =
      if h : 1 ≤ k ∧ k ≤ d then
        (Finset.powersetCard k (Finset.univ : Finset (Fin d))).sup'
          (Finset.powersetCard_nonempty.mpr (by simpa using h.2))
          (fun S ↦ (∑ i ∈ S, f i) / (k : ℝ))
      else 0 := by rfl

/-- For any $k$-element subset $S \subseteq \mathrm{Fin}\, d$ with $1 \le k \le d$, its mean
$\frac{1}{k} \sum_{i \in S} f(i)$ is bounded above by `topKMean k f`. -/
theorem subset_mean_le_topKMean {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (f : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.card = k) :
    (∑ i ∈ S, f i) / (k : ℝ) ≤ topKMean k f := by
  have h : 1 ≤ k ∧ k ≤ d := ⟨hk1, hkd⟩
  simp only [topKMean_def, h]
  exact Finset.le_sup' (fun T : Finset (Fin d) ↦ (∑ i ∈ T, f i) / (k : ℝ))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)

/-- For $1 \le k \le d$, `topKMean k f` is attained by some $k$-element subset $S$ maximizing the
subset mean over all $k$-element subsets. -/
theorem exists_card_eq_topKMean {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (f : Fin d → ℝ) :
    ∃ S : Finset (Fin d), S.card = k ∧ topKMean k f = (∑ i ∈ S, f i) / (k : ℝ) ∧
      ∀ T : Finset (Fin d), T.card = k → (∑ i ∈ T, f i) / (k : ℝ) ≤ (∑ i ∈ S, f i) / (k : ℝ) := by
  have h : 1 ≤ k ∧ k ≤ d := ⟨hk1, hkd⟩
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin d))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hkd)
  obtain ⟨S, hS_mem, hS_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun T : Finset (Fin d) ↦ (∑ i ∈ T, f i) / (k : ℝ))
  have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
  refine ⟨S, hS_card, by simp only [topKMean_def, h]; exact hS_eq, fun T hT ↦ ?_⟩
  rw [← hS_eq]
  exact Finset.le_sup' (fun U : Finset (Fin d) ↦ (∑ i ∈ U, f i) / (k : ℝ))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)

/-- If $f$ is non-negative everywhere, then `topKMean k f ≥ 0`. -/
theorem topKMean_nonneg (k : ℕ) {f : Fin d → ℝ} (hf : ∀ i : Fin d, 0 ≤ f i) :
    0 ≤ topKMean k f := by
  by_cases h : 1 ≤ k ∧ k ≤ d
  · obtain ⟨S, _, hSeq, _⟩ := exists_card_eq_topKMean h.1 h.2 f
    rw [hSeq]
    exact div_nonneg (Finset.sum_nonneg (fun i _ ↦ hf i)) (Nat.cast_nonneg k)
  · simp only [topKMean_def, h, ↓reduceDIte, le_rfl]

/-- For $1 \le k \le d$ and non-negative $f$, every entry $f(i)$ satisfies
$f(i) / k \le \mathrm{TopK}(f, k)$. -/
theorem div_le_topKMean_of_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {f : Fin d → ℝ} (hf : ∀ i : Fin d, 0 ≤ f i) (i : Fin d) :
    f i / (k : ℝ) ≤ topKMean k f := by
  have hcard_erase : k - 1 ≤ ((Finset.univ : Finset (Fin d)).erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_erase
  have hi_not_mem : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hT_sub hi)).1 rfl
  let S : Finset (Fin d) := insert i T
  have hS_card : S.card = k := by
    rw [Finset.card_insert_of_notMem hi_not_mem, hT_card]; omega
  have hle : f i ≤ ∑ j ∈ S, f j :=
    Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_insert_self i T)
  exact (div_le_div_of_nonneg_right hle (Nat.cast_nonneg k)).trans
    (subset_mean_le_topKMean hk1 hkd f hS_card)

/-- For any $1 \le k \le d$ and non-negative $f$, `topKMean k f = 0` iff $f(i) = 0$ for all $i$. -/
theorem topKMean_eq_zero_iff {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {f : Fin d → ℝ} (hf : ∀ i : Fin d, 0 ≤ f i) :
    topKMean k f = 0 ↔ ∀ i : Fin d, f i = 0 := by
  constructor
  · intro hzero i
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : f i / (k : ℝ) ≤ 0 := hzero ▸ div_le_topKMean_of_nonneg hk1 hkd hf i
    have hle : f i ≤ 0 := by simpa using (div_le_iff₀ hk_pos).mp hdiv
    exact le_antisymm hle (hf i)
  · intro hall
    obtain ⟨S, _, hSeq, _⟩ := exists_card_eq_topKMean hk1 hkd f
    rw [hSeq, Finset.sum_eq_zero (fun i _ ↦ hall i), zero_div]

/-- For $k = 1$ (and $d \ge 1$), `topKMean 1 f` is the exact worst-offender maximum
$\max_i f(i)$. -/
theorem topKMean_one_eq_max [NeZero d] (f : Fin d → ℝ) :
    topKMean 1 f = Finset.univ.sup' Finset.univ_nonempty f := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (NeZero.pos d)
  apply le_antisymm
  · obtain ⟨S, hScard, hSeq, _⟩ := exists_card_eq_topKMean le_rfl hd f
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard
    rw [hSeq, Finset.sum_singleton, Nat.cast_one, div_one]
    exact Finset.le_sup' f (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty f (fun i _ ↦ ?_)
    have h := subset_mean_le_topKMean le_rfl hd f (S := {i}) (Finset.card_singleton i)
    simpa using h

/-- For $k = d$ (and $d \ge 1$), `topKMean d f` is the full-batch mean $\frac{1}{d} \sum_i f(i)$. -/
theorem topKMean_full_eq_mean [NeZero d] (f : Fin d → ℝ) :
    topKMean d f = (∑ i : Fin d, f i) / (d : ℝ) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (NeZero.pos d)
  obtain ⟨S, hScard, hSeq, _⟩ := exists_card_eq_topKMean hd le_rfl f
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
  rw [hSeq, hS]

/-- The variance regularization loss
$\mathcal{L}_{\mathrm{var}} = \mathrm{TopK}([\mathrm{Var}_R / \bar{d}_C^2 - \tau]_+, k_R) +
\mathrm{TopK}([\mathrm{Var}_C / \bar{d}_R^2 - \tau]_+, k_C)$. -/
def cohVarLoss (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) : ℝ :=
  topKMean kR (fun i ↦ thresholdExcess τ (normalizedRowVar M σR dBarC i)) +
    topKMean kC (fun j ↦ thresholdExcess τ (normalizedColVar M σC dBarR j))

/-- The covering regularization loss
$\mathcal{L}_{\mathrm{cov}} = \mathrm{TopK}([\mathrm{Cov}_R / \bar{d}_R^2 - \tau]_+, k_R) +
\mathrm{TopK}([\mathrm{Cov}_C / \bar{d}_C^2 - \tau]_+, k_C)$. -/
def cohCovLoss (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) : ℝ :=
  topKMean kR (fun i ↦ thresholdExcess τ (normalizedRowCov M σR σC dBarR i)) +
    topKMean kC (fun j ↦ thresholdExcess τ (normalizedColCov M σR σC dBarC j))

/-- The total coherence regularization loss
$\mathcal{L}_{\mathrm{Coh}} = \mathcal{L}_{\mathrm{var}} + \mathcal{L}_{\mathrm{cov}}$. -/
def cohLoss (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) : ℝ :=
  cohVarLoss M σR σC dBarR dBarC τ kR kC + cohCovLoss M σR σC dBarR dBarC τ kR kC

/-- Exact Algorithm 1 (`\textsc{Coh}`) coherence loss, using squared-$L^1$
normalization kernels and mean pairwise Euclidean scale factors $\bar{d}_R, \bar{d}_C$. -/
def algCoh (M : Matrix (Fin m) (Fin n) ℝ) (kR kC : ℕ) (τ : ℝ) : ℝ :=
  cohLoss M (sqL1NormalizationKernel n) (sqL1NormalizationKernel m)
    (meanPairwiseRowDist M) (meanPairwiseColDist M) τ kR kC

theorem cohVarLoss_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) :
    cohVarLoss M σR σC dBarR dBarC τ kR kC =
      topKMean kR (fun i ↦ thresholdExcess τ (normalizedRowVar M σR dBarC i)) +
        topKMean kC (fun j ↦ thresholdExcess τ (normalizedColVar M σC dBarR j)) := by rfl

theorem cohCovLoss_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) :
    cohCovLoss M σR σC dBarR dBarC τ kR kC =
      topKMean kR (fun i ↦ thresholdExcess τ (normalizedRowCov M σR σC dBarR i)) +
        topKMean kC (fun j ↦ thresholdExcess τ (normalizedColCov M σR σC dBarC j)) := by rfl

theorem cohLoss_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) :
    cohLoss M σR σC dBarR dBarC τ kR kC =
      cohVarLoss M σR σC dBarR dBarC τ kR kC +
        cohCovLoss M σR σC dBarR dBarC τ kR kC := by rfl

theorem algCoh_def (M : Matrix (Fin m) (Fin n) ℝ) (kR kC : ℕ) (τ : ℝ) :
    algCoh M kR kC τ =
      cohLoss M (sqL1NormalizationKernel n) (sqL1NormalizationKernel m)
        (meanPairwiseRowDist M) (meanPairwiseColDist M) τ kR kC := by rfl

theorem cohVarLoss_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) :
    0 ≤ cohVarLoss M σR σC dBarR dBarC τ kR kC :=
  add_nonneg (topKMean_nonneg kR (fun _ ↦ thresholdExcess_nonneg _ _))
    (topKMean_nonneg kC (fun _ ↦ thresholdExcess_nonneg _ _))

theorem cohCovLoss_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) :
    0 ≤ cohCovLoss M σR σC dBarR dBarC τ kR kC :=
  add_nonneg (topKMean_nonneg kR (fun _ ↦ thresholdExcess_nonneg _ _))
    (topKMean_nonneg kC (fun _ ↦ thresholdExcess_nonneg _ _))

theorem cohLoss_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (dBarR dBarC τ : ℝ) (kR kC : ℕ) :
    0 ≤ cohLoss M σR σC dBarR dBarC τ kR kC :=
  add_nonneg (cohVarLoss_nonneg M σR σC dBarR dBarC τ kR kC)
    (cohCovLoss_nonneg M σR σC dBarR dBarC τ kR kC)

theorem algCoh_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (kR kC : ℕ) (τ : ℝ) :
    0 ≤ algCoh M kR kC τ :=
  cohLoss_nonneg M _ _ _ _ τ kR kC

/-- For any $1 \le k_R \le m$ and $1 \le k_C \le n$, the variance loss $\mathcal{L}_{\mathrm{var}}$
vanishes iff every row and column has normalized variance at most $\tau$. -/
theorem cohVarLoss_eq_zero_iff {M : Matrix (Fin m) (Fin n) ℝ} {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {dBarR dBarC τ : ℝ} {kR kC : ℕ}
    (hkR1 : 1 ≤ kR) (hkRm : kR ≤ m) (hkC1 : 1 ≤ kC) (hkCn : kC ≤ n) :
    cohVarLoss M σR σC dBarR dBarC τ kR kC = 0 ↔
      (∀ i : Fin m, normalizedRowVar M σR dBarC i ≤ τ) ∧
        (∀ j : Fin n, normalizedColVar M σC dBarR j ≤ τ) := by
  have h1 := topKMean_nonneg kR (fun i ↦ thresholdExcess_nonneg τ (normalizedRowVar M σR dBarC i))
  have h2 := topKMean_nonneg kC (fun j ↦ thresholdExcess_nonneg τ (normalizedColVar M σC dBarR j))
  rw [cohVarLoss, add_eq_zero_iff_of_nonneg h1 h2,
    topKMean_eq_zero_iff hkR1 hkRm (fun _ ↦ thresholdExcess_nonneg _ _),
    topKMean_eq_zero_iff hkC1 hkCn (fun _ ↦ thresholdExcess_nonneg _ _)]
  simp only [thresholdExcess_eq_zero_iff]

/-- For any $1 \le k_R \le m$ and $1 \le k_C \le n$, the covering loss $\mathcal{L}_{\mathrm{cov}}$
vanishes iff every row and column has normalized covering at most $\tau$. -/
theorem cohCovLoss_eq_zero_iff {M : Matrix (Fin m) (Fin n) ℝ} {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {dBarR dBarC τ : ℝ} {kR kC : ℕ}
    (hkR1 : 1 ≤ kR) (hkRm : kR ≤ m) (hkC1 : 1 ≤ kC) (hkCn : kC ≤ n) :
    cohCovLoss M σR σC dBarR dBarC τ kR kC = 0 ↔
      (∀ i : Fin m, normalizedRowCov M σR σC dBarR i ≤ τ) ∧
        (∀ j : Fin n, normalizedColCov M σR σC dBarC j ≤ τ) := by
  have h1 := topKMean_nonneg kR
    (fun i ↦ thresholdExcess_nonneg τ (normalizedRowCov M σR σC dBarR i))
  have h2 := topKMean_nonneg kC
    (fun j ↦ thresholdExcess_nonneg τ (normalizedColCov M σR σC dBarC j))
  rw [cohCovLoss, add_eq_zero_iff_of_nonneg h1 h2,
    topKMean_eq_zero_iff hkR1 hkRm (fun _ ↦ thresholdExcess_nonneg _ _),
    topKMean_eq_zero_iff hkC1 hkCn (fun _ ↦ thresholdExcess_nonneg _ _)]
  simp only [thresholdExcess_eq_zero_iff]

/-- For any $1 \le k_R \le m$ and $1 \le k_C \le n$, the total coherence loss
$\mathcal{L}_{\mathrm{Coh}}$ vanishes iff every row and column has normalized variance and
covering at most $\tau$. -/
theorem cohLoss_eq_zero_iff {M : Matrix (Fin m) (Fin n) ℝ} {σR : NormalizationKernel n}
    {σC : NormalizationKernel m} {dBarR dBarC τ : ℝ} {kR kC : ℕ}
    (hkR1 : 1 ≤ kR) (hkRm : kR ≤ m) (hkC1 : 1 ≤ kC) (hkCn : kC ≤ n) :
    cohLoss M σR σC dBarR dBarC τ kR kC = 0 ↔
      ((∀ i : Fin m, normalizedRowVar M σR dBarC i ≤ τ) ∧
        (∀ j : Fin n, normalizedColVar M σC dBarR j ≤ τ)) ∧
      ((∀ i : Fin m, normalizedRowCov M σR σC dBarR i ≤ τ) ∧
        (∀ j : Fin n, normalizedColCov M σR σC dBarC j ≤ τ)) := by
  rw [cohLoss, add_eq_zero_iff_of_nonneg (cohVarLoss_nonneg M σR σC dBarR dBarC τ kR kC)
    (cohCovLoss_nonneg M σR σC dBarR dBarC τ kR kC),
    cohVarLoss_eq_zero_iff hkR1 hkRm hkC1 hkCn, cohCovLoss_eq_zero_iff hkR1 hkRm hkC1 hkCn]

/-- At unit scale factors $\bar{d}_R = \bar{d}_C = 1$ and any $1 \le k_R \le m$, $1 \le k_C \le n$,
vanishing of the worst-$k$ coherence loss $\mathcal{L}_{\mathrm{Coh}}$ is equivalent to
$\tau$-coherence of $M$. -/
theorem cohLoss_unitScale_eq_zero_iff_isEpsCoherent {M : Matrix (Fin m) (Fin n) ℝ}
    {σR : NormalizationKernel n} {σC : NormalizationKernel m} {τ : ℝ} {kR kC : ℕ}
    (hkR1 : 1 ≤ kR) (hkRm : kR ≤ m) (hkC1 : 1 ≤ kC) (hkCn : kC ≤ n) :
    cohLoss M σR σC 1 1 τ kR kC = 0 ↔ IsEpsCoherent M σR σC τ := by
  rw [cohLoss_eq_zero_iff hkR1 hkRm hkC1 hkCn, isEpsCoherent_def, isEpsLocal_def, isEpsCovered_def]
  simp

/-- Vanishing characterization for Algorithm 1: for any $1 \le k_R \le m$ and
$1 \le k_C \le n$, `algCoh M kR kC τ = 0` iff all scale-normalized squared-$L^1$ variances and
coverings are at most $\tau$. -/
theorem algCoh_eq_zero_iff {M : Matrix (Fin m) (Fin n) ℝ} {kR kC : ℕ} {τ : ℝ}
    (hkR1 : 1 ≤ kR) (hkRm : kR ≤ m) (hkC1 : 1 ≤ kC) (hkCn : kC ≤ n) :
    algCoh M kR kC τ = 0 ↔
      ((∀ i : Fin m,
          normalizedRowVar M (sqL1NormalizationKernel n) (meanPairwiseColDist M) i ≤ τ) ∧
        (∀ j : Fin n,
          normalizedColVar M (sqL1NormalizationKernel m) (meanPairwiseRowDist M) j ≤ τ)) ∧
      ((∀ i : Fin m, normalizedRowCov M (sqL1NormalizationKernel n) (sqL1NormalizationKernel m)
          (meanPairwiseRowDist M) i ≤ τ) ∧
        (∀ j : Fin n, normalizedColCov M (sqL1NormalizationKernel n) (sqL1NormalizationKernel m)
          (meanPairwiseColDist M) j ≤ τ)) :=
  cohLoss_eq_zero_iff hkR1 hkRm hkC1 hkCn

/-! ### 2. Metrics for Interpretability -/

/-- Total activation $\sum_{i : \mathrm{label}(i) = k} c_i$ of a feature vector $c \in \mathbb{R}^m$
within discrete component $k \in \{1, \dots, K\}$. -/
def componentActivation (label : Fin m → Fin K) (c : Fin m → ℝ) (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ label i = k), c i

/-- Maximum component activation $\max_{k} \sum_{i : \mathrm{label}(i) = k} c_i$ across all $K$
components. -/
def maxComponentActivation [NeZero K] (label : Fin m → Fin K) (c : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (componentActivation label c)

/-- The discrete component score
$\mathrm{comp}(c) = \frac{K}{K - 1} \left(\frac{\max_k \sum_{i \in \text{component } k} c_i}
{\sum_i c_i} - \frac{1}{K}\right)$ measuring concentration of a feature vector $c$ on a single
component. -/
def compScore [NeZero K] (label : Fin m → Fin K) (c : Fin m → ℝ) : ℝ :=
  ((K : ℝ) / ((K : ℝ) - 1)) * (maxComponentActivation label c / (∑ i : Fin m, c i) - 1 / (K : ℝ))

theorem componentActivation_def (label : Fin m → Fin K) (c : Fin m → ℝ) (k : Fin K) :
    componentActivation label c k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ label i = k), c i := by rfl

theorem maxComponentActivation_def [NeZero K] (label : Fin m → Fin K) (c : Fin m → ℝ) :
    maxComponentActivation label c =
      Finset.univ.sup' Finset.univ_nonempty (componentActivation label c) := by rfl

theorem compScore_def [NeZero K] (label : Fin m → Fin K) (c : Fin m → ℝ) :
    compScore label c =
      ((K : ℝ) / ((K : ℝ) - 1)) *
        (maxComponentActivation label c / (∑ i : Fin m, c i) - 1 / (K : ℝ)) := by rfl

/-- The component activations across all $K$ components sum to the total feature activation
$\sum_{i=1}^m c_i$. -/
theorem sum_componentActivation_eq (label : Fin m → Fin K) (c : Fin m → ℝ) :
    ∑ k : Fin K, componentActivation label c k = ∑ i : Fin m, c i := by
  simpa [componentActivation] using
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := label) (fun _ _ ↦ Finset.mem_univ _) c)

theorem componentActivation_le_maxComponentActivation [NeZero K]
    (label : Fin m → Fin K) (c : Fin m → ℝ) (k : Fin K) :
    componentActivation label c k ≤ maxComponentActivation label c :=
  Finset.le_sup' (componentActivation label c) (Finset.mem_univ k)

theorem componentActivation_nonneg (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc : ∀ i : Fin m, 0 ≤ c i) (k : Fin K) : 0 ≤ componentActivation label c k :=
  Finset.sum_nonneg (fun i _ ↦ hc i)

theorem componentActivation_le_sum (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc : ∀ i : Fin m, 0 ≤ c i) (k : Fin K) : componentActivation label c k ≤ ∑ i : Fin m, c i :=
  Finset.sum_le_univ_sum_of_nonneg hc

theorem maxComponentActivation_le_sum [NeZero K] (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc : ∀ i : Fin m, 0 ≤ c i) : maxComponentActivation label c ≤ ∑ i : Fin m, c i :=
  Finset.sup'_le Finset.univ_nonempty (componentActivation label c)
    (fun k _ ↦ componentActivation_le_sum label hc k)

/-- The total activation $\sum_i c_i$ is at most $K$ times the maximum component activation. -/
theorem sum_le_card_mul_maxComponentActivation [NeZero K]
    (label : Fin m → Fin K) (c : Fin m → ℝ) :
    ∑ i : Fin m, c i ≤ (K : ℝ) * maxComponentActivation label c := by
  calc
    ∑ i : Fin m, c i = ∑ k : Fin K, componentActivation label c k :=
      (sum_componentActivation_eq label c).symm
    _ ≤ ∑ _k : Fin K, maxComponentActivation label c :=
      Finset.sum_le_sum (fun k _ ↦ componentActivation_le_maxComponentActivation label c k)
    _ = (K : ℝ) * maxComponentActivation label c := by simp

/-- The mean component activation $\frac{1}{K} \sum_i c_i$ is at most the maximum component
activation. -/
theorem div_le_maxComponentActivation [NeZero K] (label : Fin m → Fin K) (c : Fin m → ℝ) :
    (∑ i : Fin m, c i) / (K : ℝ) ≤ maxComponentActivation label c := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  rw [div_le_iff₀ hK, mul_comm]; exact sum_le_card_mul_maxComponentActivation label c

/-- For $K \ge 2$ and any feature vector $c$ with positive total activation $\sum_i c_i > 0$,
the component score satisfies $0 \le \mathrm{comp}(c)$. -/
theorem compScore_nonneg [NeZero K] (hK : 2 ≤ K) (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc_pos : 0 < ∑ i : Fin m, c i) : 0 ≤ compScore label c := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_sub_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hdiv : 1 / (K : ℝ) ≤ maxComponentActivation label c / (∑ i : Fin m, c i) := by
    rw [div_le_div_iff₀ hK_pos hc_pos, one_mul, mul_comm]
    exact sum_le_card_mul_maxComponentActivation label c
  exact mul_nonneg (div_nonneg (le_of_lt hK_pos) (le_of_lt hK_sub_pos)) (sub_nonneg.mpr hdiv)

/-- For $K \ge 2$ and any non-negative feature vector $c$ with positive total activation
$\sum_i c_i > 0$, the component score satisfies $\mathrm{comp}(c) \le 1$. -/
theorem compScore_le_one [NeZero K] (hK : 2 ≤ K) (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc_nonneg : ∀ i : Fin m, 0 ≤ c i) (hc_pos : 0 < ∑ i : Fin m, c i) :
    compScore label c ≤ 1 := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := by linarith
  have hK_sub_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hK_sub_ne : (K : ℝ) - 1 ≠ 0 := ne_of_gt hK_sub_pos
  have hmax : maxComponentActivation label c / (∑ i : Fin m, c i) ≤ 1 :=
    (div_le_one hc_pos).mpr (maxComponentActivation_le_sum label hc_nonneg)
  calc
    compScore label c
      ≤ ((K : ℝ) / ((K : ℝ) - 1)) * (1 - 1 / (K : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub_right hmax _) ?_
        exact div_nonneg (by linarith) (le_of_lt hK_sub_pos)
    _ = 1 := by field_simp

/-- For $K \ge 2$ and any non-negative feature vector $c$ with positive total activation
$\sum_i c_i > 0$, the component score equals $1$ iff all activation lies within a single
component. -/
theorem compScore_eq_one_iff [NeZero K] (hK : 2 ≤ K) (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc_nonneg : ∀ i : Fin m, 0 ≤ c i) (hc_pos : 0 < ∑ i : Fin m, c i) :
    compScore label c = 1 ↔ ∃ k : Fin K, componentActivation label c k = ∑ i : Fin m, c i := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := by linarith
  have hK_sub_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  have hsum_ne : (∑ i : Fin m, c i) ≠ 0 := ne_of_gt hc_pos
  have halg : compScore label c = 1 ↔ maxComponentActivation label c = ∑ i : Fin m, c i := by
    rw [compScore]
    constructor
    · intro h
      have h1 : maxComponentActivation label c / (∑ i : Fin m, c i) - 1 / (K : ℝ) =
          ((K : ℝ) - 1) / (K : ℝ) := by
        have hmul := congr_arg (fun x ↦ (((K : ℝ) - 1) / (K : ℝ)) * x) h
        have hcancel : (((K : ℝ) - 1) / (K : ℝ)) *
            (((K : ℝ) / ((K : ℝ) - 1)) *
              (maxComponentActivation label c / (∑ i : Fin m, c i) - 1 / (K : ℝ))) =
            maxComponentActivation label c / (∑ i : Fin m, c i) - 1 / (K : ℝ) := by field_simp
        linarith
      have h2 : maxComponentActivation label c / (∑ i : Fin m, c i) = 1 := by
        calc
          maxComponentActivation label c / (∑ i : Fin m, c i)
            = (((K : ℝ) - 1) / (K : ℝ)) + 1 / (K : ℝ) := by linarith
          _ = 1 := by field_simp; ring
      exact (div_eq_one_iff_eq hsum_ne).mp h2
    · intro h; rw [h, div_self hsum_ne]; field_simp
  rw [halg]
  constructor
  · intro hmax
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (componentActivation label c)
    exact ⟨k, hk.symm.trans hmax⟩
  · rintro ⟨k, hk⟩
    exact le_antisymm (maxComponentActivation_le_sum label hc_nonneg)
      (hk ▸ componentActivation_le_maxComponentActivation label c k)

/-- For $K \ge 2$, if every component has uniform activation $\frac{1}{K} \sum_i c_i$, then the
component score is $0$. -/
theorem compScore_eq_zero_of_uniform [NeZero K] (hK : 2 ≤ K) (label : Fin m → Fin K)
    {c : Fin m → ℝ} (hc_pos : 0 < ∑ i : Fin m, c i)
    (hunif : ∀ k : Fin K, componentActivation label c k = (∑ i : Fin m, c i) / (K : ℝ)) :
    compScore label c = 0 := by
  have hK_ne : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  have hmax : maxComponentActivation label c = (∑ i : Fin m, c i) / (K : ℝ) := by
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty (componentActivation label c)
        (fun k _ ↦ le_of_eq (hunif k)))
      (div_le_maxComponentActivation label c)
  rw [compScore, mul_eq_zero,
    or_iff_right (div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne K)) hK_ne),
    hmax, div_right_comm, div_self (ne_of_gt hc_pos), sub_self]

/-- For $K \ge 2$ and positive total activation $\sum_i c_i > 0$, the component score vanishes iff
every component has uniform activation $\frac{1}{K} \sum_i c_i$. -/
theorem compScore_eq_zero_iff [NeZero K] (hK : 2 ≤ K) (label : Fin m → Fin K) {c : Fin m → ℝ}
    (hc_pos : 0 < ∑ i : Fin m, c i) :
    compScore label c = 0 ↔
      ∀ k : Fin K, componentActivation label c k = (∑ i : Fin m, c i) / (K : ℝ) := by
  refine ⟨fun h ↦ ?_, compScore_eq_zero_of_uniform hK label hc_pos⟩
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := by linarith
  have hK_sub_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  have hsum_ne : (∑ i : Fin m, c i) ≠ 0 := ne_of_gt hc_pos
  have hfactor : ((K : ℝ) / ((K : ℝ) - 1)) ≠ 0 := div_ne_zero hK_ne hK_sub_ne
  rw [compScore, mul_eq_zero, or_iff_right hfactor, sub_eq_zero,
    div_eq_div_iff hsum_ne hK_ne, one_mul] at h
  have hmax : maxComponentActivation label c = (∑ i : Fin m, c i) / (K : ℝ) :=
    (eq_div_iff hK_ne).mpr h
  have hsum_eq : ∑ k ∈ (Finset.univ : Finset (Fin K)), componentActivation label c k =
      ∑ _k ∈ (Finset.univ : Finset (Fin K)), maxComponentActivation label c := by
    rw [sum_componentActivation_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hmax, mul_div_cancel₀ _ hK_ne]
  have hall := (Finset.sum_eq_sum_iff_of_le
    (fun k _ ↦ componentActivation_le_maxComponentActivation label c k)).mp hsum_eq
  exact fun k ↦ (hall k (Finset.mem_univ k)).trans hmax

/-- The Mean Resultant Length
$\mathrm{MRL}(c) = \frac{\|\sum_{i=1}^m c_i e^{i \theta_i}\|}{\sum_{i=1}^m c_i}$ of a feature
activation vector $c \in \mathbb{R}^m$ with sample angles $\theta \in \mathbb{R}^m$. -/
def mrl (θ : Fin m → ℝ) (c : Fin m → ℝ) : ℝ :=
  ‖∑ i : Fin m, (c i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)‖ / (∑ i : Fin m, c i)

/-- The doubled-angle Mean Resultant Length
$\mathrm{MRL}_{180}(c) = \frac{\|\sum_{i=1}^m c_i e^{2 i \theta_i}\|}{\sum_{i=1}^m c_i}$ measuring
angular selectivity up to antipodal ($180^\circ$) symmetry. -/
def mrl180 (θ : Fin m → ℝ) (c : Fin m → ℝ) : ℝ :=
  ‖∑ i : Fin m, (c i : ℂ) * Complex.exp (2 * (θ i : ℂ) * Complex.I)‖ / (∑ i : Fin m, c i)

theorem mrl_def (θ : Fin m → ℝ) (c : Fin m → ℝ) :
    mrl θ c =
      ‖∑ i : Fin m, (c i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)‖ /
        (∑ i : Fin m, c i) := by rfl

theorem mrl180_def (θ : Fin m → ℝ) (c : Fin m → ℝ) :
    mrl180 θ c =
      ‖∑ i : Fin m, (c i : ℂ) * Complex.exp (2 * (θ i : ℂ) * Complex.I)‖ /
        (∑ i : Fin m, c i) := by rfl

/-- The doubled-angle metric $\mathrm{MRL}_{180}$ equals $\mathrm{MRL}$ evaluated on the doubled
angle vector $i \mapsto 2\theta_i$. -/
@[simp, grind =] theorem mrl180_eq_mrl_two_mul (θ : Fin m → ℝ) (c : Fin m → ℝ) :
    mrl180 θ c = mrl (fun i ↦ 2 * θ i) c := by simp [mrl180, mrl]

/-- For non-negative feature activations $c_i \ge 0$, $\mathrm{MRL}(c) \ge 0$. -/
theorem mrl_nonneg (θ : Fin m → ℝ) {c : Fin m → ℝ} (hc : ∀ i : Fin m, 0 ≤ c i) :
    0 ≤ mrl θ c :=
  div_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ ↦ hc i))

/-- For non-negative feature activations $c_i \ge 0$, $\mathrm{MRL}(c) \le 1$. -/
theorem mrl_le_one (θ : Fin m → ℝ) {c : Fin m → ℝ} (hc : ∀ i : Fin m, 0 ≤ c i) :
    mrl θ c ≤ 1 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, c i := Finset.sum_nonneg (fun i _ ↦ hc i)
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · rw [mrl, ← hzero, div_zero]; exact zero_le_one
  · rw [mrl, div_le_one hpos]
    calc
      ‖∑ i : Fin m, (c i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)‖
        ≤ ∑ i : Fin m, ‖(c i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, c i := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i),
            Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For non-negative feature activations $c_i \ge 0$, $\mathrm{MRL}_{180}(c) \ge 0$. -/
theorem mrl180_nonneg (θ : Fin m → ℝ) {c : Fin m → ℝ} (hc : ∀ i : Fin m, 0 ≤ c i) :
    0 ≤ mrl180 θ c := by
  rw [mrl180_eq_mrl_two_mul]; exact mrl_nonneg (fun i ↦ 2 * θ i) hc

/-- For non-negative feature activations $c_i \ge 0$, $\mathrm{MRL}_{180}(c) \le 1$. -/
theorem mrl180_le_one (θ : Fin m → ℝ) {c : Fin m → ℝ} (hc : ∀ i : Fin m, 0 ≤ c i) :
    mrl180 θ c ≤ 1 := by
  rw [mrl180_eq_mrl_two_mul]; exact mrl_le_one (fun i ↦ 2 * θ i) hc

/-- Single-angle concentration: if all non-zero activations $c_i \neq 0$ occur at a single angle
$\theta_0$, then $\mathrm{MRL}(c) = 1$. -/
theorem mrl_eq_one_of_single_angle {θ : Fin m → ℝ} {c : Fin m → ℝ}
    (hc_nonneg : ∀ i : Fin m, 0 ≤ c i) (hc_pos : 0 < ∑ i : Fin m, c i)
    {θ₀ : ℝ} (hθ : ∀ i : Fin m, c i ≠ 0 → θ i = θ₀) : mrl θ c = 1 := by
  have hsum : (∑ i : Fin m, (c i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)) =
      ((∑ i : Fin m, c i : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases hci : c i = 0
    · simp [hci]
    · rw [hθ i hci]
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, c i := Finset.sum_nonneg (fun i _ ↦ hc_nonneg i)
  rw [mrl, hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg,
    Complex.norm_exp_ofReal_mul_I, mul_one, div_self (ne_of_gt hc_pos)]

/-- Single-angle concentration for $\mathrm{MRL}_{180}$: if all non-zero activations $c_i \neq 0$
occur at a single angle $\theta_0$, then $\mathrm{MRL}_{180}(c) = 1$. -/
theorem mrl180_eq_one_of_single_angle {θ : Fin m → ℝ} {c : Fin m → ℝ}
    (hc_nonneg : ∀ i : Fin m, 0 ≤ c i) (hc_pos : 0 < ∑ i : Fin m, c i)
    {θ₀ : ℝ} (hθ : ∀ i : Fin m, c i ≠ 0 → θ i = θ₀) : mrl180 θ c = 1 := by
  rw [mrl180_eq_mrl_two_mul]
  exact mrl_eq_one_of_single_angle hc_nonneg hc_pos (fun i hi ↦ by rw [hθ i hi])

/-- Antipodal cancellation in standard $\mathrm{MRL}$: a feature firing with equal positive weights
$a > 0$ at antipodal angles $\theta_0$ and $\theta_0 + \pi$ has $\mathrm{MRL} = 0$. -/
theorem mrl_antipodal_pair_eq_zero (θ₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    mrl ![θ₀, θ₀ + Real.pi] ![a, a] = 0 := by
  rw [mrl, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hexp : Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [hexp, mul_neg, add_neg_cancel, norm_zero, div_eq_iff (by linarith : a + a ≠ 0), zero_mul]

/-- Antipodal selectivity in $\mathrm{MRL}_{180}$: a feature firing with equal positive weights
$a > 0$ at antipodal angles $\theta_0$ and $\theta_0 + \pi$ achieves $\mathrm{MRL}_{180} = 1$. -/
theorem mrl180_antipodal_pair_eq_one (θ₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    mrl180 ![θ₀, θ₀ + Real.pi] ![a, a] = 1 := by
  rw [mrl180, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hexp : Complex.exp (2 * ((θ₀ + Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * (θ₀ : ℂ) * Complex.I) := by
    have hsplit : 2 * ((θ₀ + Real.pi : ℝ) : ℂ) * Complex.I =
        2 * (θ₀ : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsum : (a : ℂ) * Complex.exp (2 * (θ₀ : ℂ) * Complex.I) +
      (a : ℂ) * Complex.exp (2 * (θ₀ : ℂ) * Complex.I) =
      (((a + a : ℝ) : ℂ) * Complex.exp (((2 * θ₀ : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
  rw [hexp, hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Complex.norm_exp_ofReal_mul_I, mul_one, div_self (by linarith)]

/-- Sparsity active-feature criterion: sample index $i$ is active for feature vector $c$ if its
activation exceeds $1\%$ of the maximum activation $\max_k c_k$. -/
def isFeatureActive [NeZero m] (c : Fin m → ℝ) (i : Fin m) : Prop :=
  (1 / 100 : ℝ) * Finset.univ.sup' Finset.univ_nonempty c < c i

theorem isFeatureActive_def [NeZero m] (c : Fin m → ℝ) (i : Fin m) :
    isFeatureActive c i ↔
      (1 / 100 : ℝ) * Finset.univ.sup' Finset.univ_nonempty c < c i := by rfl

end Papers.arxiv_2606_02841

end

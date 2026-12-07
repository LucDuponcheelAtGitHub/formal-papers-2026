module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30933.Guessing
public import Papers.arxiv_2608_30933.Sweep

import Mathlib.Algebra.Order.Star.Real

/-!
# Long-Only Markowitz Portfolio Selection and Efficient Frontier Sweep

Formalization of the portfolio-optimization formulation and analytical properties in compiled
Section 10 (`sections/s12_portfolio.tex`) of Thomas Schmelzer and
Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing*
(`arXiv:2608.30933v1`): canonical simplex QP embedding, column norms and active-set
rank bounds, singularity of sample covariance matrices carrying a flat-quoted zero-variance asset
and well-posedness after dropping that column, parametric frontier sweep certification/repair,
return/variance monotonicity and single-asset corner concentration, and an end-to-end correlated
`Fin 2` witness connecting `runGI`, `sweepRepair`, `sweepHit_isKKTGI`, and `pdasRepairStep`.

## Main declarations

- **Long-only portfolio QP**: `Papers.arxiv_2608_30933.portfolioC`,
  `portfolioB`, `IsLongOnlyPortfolio`, `isFeasibleGI_portfolio_iff`, `feasibleSetGI_portfolio`,
  `portfolio_feasibleSet_nonempty`, `portfolio_existsUnique_optimal`, `portfolio_colNorm2_pos`,
  `portfolio_injective_submatrix_of_notMem_succ`, `not_injective_portfolioC`, `portfolio_kkt_iff`.
- **Flat-asset covariance singularity & column removal**: `sampleMean`, `centeredReturns`,
  `sampleCov`, `sampleCov_posSemidef`, `not_posDef_of_diag_eq_zero`,
  `centeredReturns_flat_eq_zero`, `sampleCov_flat_not_posDef`, `sampleCov_flat_det_eq_zero`,
  `not_isGIInvariant_of_flat_asset`, `dropAssetReturns`, `centeredReturns_dropAssetReturns`,
  `sampleCov_dropAssetReturns`, `posDef_sampleCov_iff_injective`, `insertZeroPortfolioWeight`,
  `isLongOnlyPortfolio_insertZero`, `sampleCov_insertZero_quad`,
  `sampleCov_flat_quad_eq_insertZero`.
- **Efficient frontier sweep, monotonicity & concentration**: `portfolio_sweepHit_optimal`,
  `portfolio_sweepRepair_resume_eq_cold`, `portfolio_frontier_return_mono`,
  `portfolio_frontier_variance_mono`, `portfolio_concentrates_single_asset`.
- **End-to-end correlated `Fin 2` portfolio witness**: `portfolio_correlated_fin2_witness`.

## Source correspondence

Anchored to Section 10 (`sections/s12_portfolio.tex`):
- Section 10 (Long-only Markowitz portfolio QP): `portfolioC`, `portfolioB`, `IsLongOnlyPortfolio`,
  `isFeasibleGI_portfolio_iff`, `portfolio_existsUnique_optimal`, `portfolio_colNorm2_pos`,
  `portfolio_injective_submatrix_of_notMem_succ`, `not_injective_portfolioC`, `portfolio_kkt_iff`.
- Flat-asset singularity & column removal (`sections/s12_portfolio.tex`): `sampleMean`,
  `centeredReturns`, `sampleCov`, `sampleCov_posSemidef`, `sampleCov_flat_not_posDef`,
  `not_isGIInvariant_of_flat_asset`, `dropAssetReturns`, `sampleCov_dropAssetReturns`,
  `posDef_sampleCov_iff_injective`, `insertZeroPortfolioWeight`,
  `sampleCov_flat_quad_eq_insertZero`.
- Section 10.2 (Efficient frontier sweep): `portfolio_sweepHit_optimal`,
  `portfolio_sweepRepair_resume_eq_cold`, `portfolio_frontier_return_mono`,
  `portfolio_frontier_variance_mono`, `portfolio_concentrates_single_asset`,
  `portfolio_correlated_fin2_witness`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_30933

section Helpers
private lemma isSymm_of_posDef_p {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
private lemma dotProduct_mulVec_transpose_p {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma mulVec_dotProduct_transpose_p {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec_transpose_p, dotProduct_comm]
private lemma dotProduct_self_eq_zero_iff_p {T : ℕ} (v : Fin T → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun t ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : v t * v t ≤ 0 := by
    have hsum : ∑ s : Fin T, v s * v s = 0 := h
    linarith [Finset.single_le_sum (f := fun s : Fin T ↦ v s * v s)
      (fun s _ ↦ mul_self_nonneg (v s)) (Finset.mem_univ t)]
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
end Helpers

/-! ### 1. Long-Only Markowitz Portfolio QP Embedding (`eq:portfolio`) -/

section PortfolioQP

/-- Constraint normal matrix $C \in \mathbb{R}^{n \times (n+1)}$ for the long-only simplex
$\mathbf{1}^\top w = 1, w \ge 0$: column `0` is the all-ones budget normal and columns `j.succ`
are the standard basis vectors `Pi.single j 1`. -/
def portfolioC (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun r i ↦ Fin.cases (1 : ℝ) (fun j ↦ if r = j then (1 : ℝ) else 0) i

lemma portfolioC_def (n : ℕ) : portfolioC n =
    Matrix.of fun r i ↦ Fin.cases (1 : ℝ) (fun j ↦ if r = j then (1 : ℝ) else 0) i := by rfl

@[simp, grind =] lemma portfolioC_apply_zero (n : ℕ) (r : Fin n) :
    portfolioC n r 0 = 1 := by rfl

@[simp, grind =] lemma portfolioC_apply_succ (n : ℕ) (r j : Fin n) :
    portfolioC n r j.succ = if r = j then 1 else 0 := by rfl

/-- Budget-column action of `(portfolioC n)ᵀ` is the portfolio weight sum $\mathbf{1}^\top w$. -/
@[simp] theorem transpose_portfolioC_mulVec_zero (n : ℕ) (w : Fin n → ℝ) :
    ((portfolioC n)ᵀ *ᵥ w) 0 = ∑ r : Fin n, w r := by
  simp [mulVec, dotProduct]

/-- Bound-column action of `(portfolioC n)ᵀ` selects individual asset weight `w j`. -/
@[simp] theorem transpose_portfolioC_mulVec_succ (n : ℕ) (w : Fin n → ℝ) (j : Fin n) :
    ((portfolioC n)ᵀ *ᵥ w) j.succ = w j := by
  simp [mulVec, dotProduct, Finset.sum_ite_eq']

/-- Right-hand side vector $b = (1, 0, \dots, 0)^\top \in \mathbb{R}^{n+1}$ of `eq:portfolio`. -/
def portfolioB (n : ℕ) : Fin (n + 1) → ℝ := Fin.cases 1 (fun _ ↦ 0)

lemma portfolioB_def (n : ℕ) : portfolioB n = Fin.cases (1 : ℝ) (fun _ ↦ 0) := by rfl

@[simp, grind =] lemma portfolioB_zero (n : ℕ) : portfolioB n 0 = 1 := by rfl

@[simp, grind =] lemma portfolioB_succ (n : ℕ) (j : Fin n) : portfolioB n j.succ = 0 := by rfl

/-- Standard long-only probability-simplex portfolio condition:
$\mathbf{1}^\top w = 1$ and $w_i \ge 0$ for all $i$. -/
def IsLongOnlyPortfolio {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, w i = 1) ∧ ∀ i : Fin n, 0 ≤ w i

lemma isLongOnlyPortfolio_def {n : ℕ} (w : Fin n → ℝ) :
    IsLongOnlyPortfolio w = ((∑ i : Fin n, w i = 1) ∧ ∀ i : Fin n, 0 ≤ w i) := by rfl

@[grind =] lemma isLongOnlyPortfolio_iff {n : ℕ} (w : Fin n → ℝ) :
    IsLongOnlyPortfolio w ↔ (∑ i : Fin n, w i = 1) ∧ ∀ i : Fin n, 0 ≤ w i := by exact Iff.rfl

/-- Exact feasibility equivalence between `IsFeasibleGI 1 (portfolioC n) (portfolioB n)` and the
long-only simplex `IsLongOnlyPortfolio`. -/
theorem isFeasibleGI_portfolio_iff {n : ℕ} (w : Fin n → ℝ) :
    IsFeasibleGI 1 (portfolioC n) (portfolioB n) w ↔ IsLongOnlyPortfolio w := by
  rw [isFeasibleGI_iff, isLongOnlyPortfolio_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨hsum, hnn⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · simpa using heq 0 Nat.zero_lt_one
  · simpa using hineq j.succ (Nat.succ_le_succ (Nat.zero_le _))
  · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hi0; simpa using hsum
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)
      |>.symm |> fun hne ↦ Fin.ne_of_val_ne hne)
    simpa using hnn j

/-- Set identity `feasibleSetGI 1 (portfolioC n) (portfolioB n) = {w | IsLongOnlyPortfolio w}`.
-/
theorem feasibleSetGI_portfolio (n : ℕ) :
    feasibleSetGI 1 (portfolioC n) (portfolioB n) = {w | IsLongOnlyPortfolio w} := by
  ext w; rw [mem_feasibleSetGI_iff, isFeasibleGI_portfolio_iff]; rfl

/-- Whenever there is at least one asset (`0 < n`), the long-only simplex is nonempty. -/
theorem portfolio_feasibleSet_nonempty {n : ℕ} (hn : 0 < n) :
    (feasibleSetGI 1 (portfolioC n) (portfolioB n)).Nonempty := by
  refine ⟨Pi.single ⟨0, hn⟩ 1, (mem_feasibleSetGI_iff).mpr
    ((isFeasibleGI_portfolio_iff _).mpr ⟨?_, fun i ↦ ?_⟩)⟩
  · simp [Pi.single_apply]
  · by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]

/-- **Existence and uniqueness for `eq:portfolio`**: for `Sigma.PosDef` and `0 < n`, the
long-only Markowitz QP admits a unique global minimizer for every `rho` and `mu`. -/
theorem portfolio_existsUnique_optimal {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (hn : 0 < n) (rho : ℝ) (mu : Fin n → ℝ) :
    ∃! w : Fin n → ℝ, IsOptimalGI Sigma (rho • mu) 1 (portfolioC n) (portfolioB n) w :=
  existsUnique_isOptimalGI_of_posDef hSigma (rho • mu) 1 (portfolioC n) (portfolioB n)
    (portfolio_feasibleSet_nonempty hn)

/-- Every column of `portfolioC n` has strictly positive Euclidean norm when `0 < n`. -/
theorem portfolio_colNorm2_pos {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    0 < colNorm2 (portfolioC n) i := by
  rw [colNorm2_pos_iff]
  refine Fin.cases ?_ (fun j h0 ↦ ?_) i
  · intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  · have := congrFun h0 j
    simp at this

/-- Any injective working-set selection `act : Fin k → Fin (n + 1)` omitting at least one
non-negativity bound `j₀.succ` yields a full-column-rank constraint matrix. -/
theorem portfolio_injective_submatrix_of_notMem_succ {n k : ℕ} {act : Fin k → Fin (n + 1)}
    (hact : Function.Injective act) (j₀ : Fin n) (hnot : j₀.succ ∉ Set.range act) :
    Function.Injective ((portfolioC n).submatrix id act).mulVec := by
  intro v w hvw
  have hdiff : (portfolioC n).submatrix id act *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  let u := v - w
  have hu : ∀ r : Fin n, ∑ p : Fin k, portfolioC n r (act p) * u p = 0 := fun r ↦ by
    simpa [u, mulVec, dotProduct] using congrFun hdiff r
  have hzero_coeff : ∀ p₀ : Fin k, act p₀ = 0 → u p₀ = 0 := fun p₀ hp₀ ↦ by
    have hsum := hu j₀
    rw [Finset.sum_eq_single p₀] at hsum
    · simpa [hp₀] using hsum
    · intro p _ hpne
      have hne0 : act p ≠ 0 := fun heq ↦ hpne (hact (heq.trans hp₀.symm))
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
      have hjne : j₀ ≠ j := fun heq ↦ hnot ⟨p, by rw [← hj, heq]⟩
      rw [← hj]
      simp [hjne]
    · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
  ext p
  rw [← sub_eq_zero]
  change u p = 0
  by_cases hp0 : act p = 0
  · exact hzero_coeff p hp0
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp0
    have hsum := hu j
    rw [Finset.sum_eq_single p] at hsum
    · rw [← hj] at hsum; simpa using hsum
    · intro q _ hqne
      by_cases hq0 : act q = 0
      · rw [hzero_coeff q hq0, mul_zero]
      · obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hq0
        have hjne : j ≠ j' := fun heq ↦ hqne (hact (hj'.symm.trans (heq ▸ hj)))
        rw [← hj']
        simp [hjne]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem

/-- The full `(n + 1)`-column matrix `portfolioC n` is always column-dependent (`0` equals the
sum of `1` on the budget column minus all `n` bound columns). -/
theorem not_injective_portfolioC (n : ℕ) : ¬ Function.Injective (portfolioC n).mulVec := by
  intro hinj
  let d : Fin (n + 1) → ℝ := Fin.cases 1 (fun _ ↦ -1)
  have hd : (portfolioC n) *ᵥ d = (portfolioC n) *ᵥ 0 := by
    ext r
    rw [mulVec_zero, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_succ]
    simp [d]
  have h0 := congrFun (hinj hd) 0
  simp [d] at h0

/-- Explicit KKT characterization for `eq:portfolio`. -/
theorem portfolio_kkt_iff {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (rho : ℝ)
    (mu w : Fin n → ℝ) (lam : Fin (n + 1) → ℝ) :
    IsKKTGI Sigma (rho • mu) 1 (portfolioC n) (portfolioB n) w lam ↔
      IsLongOnlyPortfolio w ∧
      (∀ r : Fin n, (Sigma *ᵥ w) r - rho * mu r = lam 0 + lam r.succ) ∧
      (∀ j : Fin n, 0 ≤ lam j.succ) ∧
      (∀ j : Fin n, lam j.succ * w j = 0) := by
  rw [isKKTGI_iff, isFeasibleGI_portfolio_iff, isStationaryGI_iff, isDualFeasibleGI_iff,
    isCompSlackGI_iff]
  have hC : ∀ r : Fin n, (portfolioC n *ᵥ lam) r = lam 0 + lam r.succ := fun r ↦ by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]; simp
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hstat, hdf, hcs⟩
    refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa [hC r] using congrFun hstat r
    · exact hdf j.succ (Nat.succ_le_succ (Nat.zero_le _))
    · have h0 := hcs j.succ (Nat.succ_le_succ (Nat.zero_le _))
      simpa using h0
  · rintro ⟨hstat, hdf, hcs⟩
    refine ⟨funext fun r ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [hC r] using hstat r
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun (h : i = 0) ↦ by simp [h] at hi)
      exact hdf j
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun (h : i = 0) ↦ by simp [h] at hi)
      simpa using hcs j

end PortfolioQP

/-! ### 2. Sample Covariance, Flat-Asset Singularity, and Column Dropping (`s12_portfolio.tex`) -/

section SampleCovariance

/-- Sample mean of asset column `j` across `T` return periods. -/
noncomputable def sampleMean {T n : ℕ} (R : Matrix (Fin T) (Fin n) ℝ) (j : Fin n) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, R t j

lemma sampleMean_def {T n : ℕ} (R : Matrix (Fin T) (Fin n) ℝ) (j : Fin n) :
    sampleMean R j = (T : ℝ)⁻¹ * ∑ t : Fin T, R t j := by rfl

/-- Mean-centered return matrix `R - 1 * sampleMeanᵀ`. -/
noncomputable def centeredReturns {T n : ℕ} (R : Matrix (Fin T) (Fin n) ℝ) :
    Matrix (Fin T) (Fin n) ℝ :=
  Matrix.of fun t j ↦ R t j - sampleMean R j

lemma centeredReturns_def {T n : ℕ} (R : Matrix (Fin T) (Fin n) ℝ) :
    centeredReturns R = Matrix.of fun t j ↦ R t j - sampleMean R j := by rfl

@[simp, grind =] lemma centeredReturns_apply {T n : ℕ} (R : Matrix (Fin T) (Fin n) ℝ)
    (t : Fin T) (j : Fin n) : centeredReturns R t j = R t j - sampleMean R j := by rfl

/-- Scaled sample covariance matrix $\Sigma = \mathrm{scale} \cdot X^\top X$ where
$X = \mathrm{centeredReturns}(R)$ (e.g. `scale = ann / T` or `ann / (T - 1)`). -/
noncomputable def sampleCov {T n : ℕ} (scale : ℝ) (R : Matrix (Fin T) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  scale • ((centeredReturns R)ᵀ * centeredReturns R)

lemma sampleCov_def {T n : ℕ} (scale : ℝ) (R : Matrix (Fin T) (Fin n) ℝ) :
    sampleCov scale R = scale • ((centeredReturns R)ᵀ * centeredReturns R) := by rfl

/-- Quadratic form identity $w^\top \Sigma w = \mathrm{scale} \cdot \lVert X w \rVert_2^2$. -/
theorem dotProduct_sampleCov_mulVec {T n : ℕ} (scale : ℝ) (R : Matrix (Fin T) (Fin n) ℝ)
    (w : Fin n → ℝ) :
    w ⬝ᵥ (sampleCov scale R *ᵥ w) =
      scale * ((centeredReturns R *ᵥ w) ⬝ᵥ (centeredReturns R *ᵥ w)) := by
  rw [sampleCov_def, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
    dotProduct_mulVec_transpose_p, transpose_transpose]

/-- For `0 ≤ scale`, `sampleCov scale R` is symmetric positive semidefinite. -/
theorem sampleCov_posSemidef {T n : ℕ} {scale : ℝ} (hscale : 0 ≤ scale)
    (R : Matrix (Fin T) (Fin n) ℝ) : (sampleCov scale R).PosSemidef := by
  have hsymm : (sampleCov scale R).IsSymm := by
    rw [sampleCov_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun w ↦ ?_
  change 0 ≤ w ⬝ᵥ (sampleCov scale R *ᵥ w)
  rw [dotProduct_sampleCov_mulVec]
  exact mul_nonneg hscale (dotProduct_self_star_nonneg _)

/-- Any matrix with a zero diagonal entry fails `PosDef` (`e_{j₀}ᵀ G e_{j₀} = 0`). -/
theorem not_posDef_of_diag_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {j₀ : Fin n}
    (h0 : G j₀ j₀ = 0) : ¬ G.PosDef := by
  intro hG
  have hne : (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
    simpa using congrFun h j₀
  have hpos := hG.dotProduct_mulVec_pos hne
  have hzero : star (Pi.single j₀ (1 : ℝ)) ⬝ᵥ (G *ᵥ Pi.single j₀ (1 : ℝ)) = 0 := by
    simp [mulVec, dotProduct, Pi.single_apply, h0]
  linarith

/-- If asset `j₀` is quoted flat across the window (`∀ t, R t j₀ = val`), every centered return
in column `j₀` vanishes. -/
theorem centeredReturns_flat_eq_zero {T n : ℕ} (R : Matrix (Fin T) (Fin n) ℝ) {j₀ : Fin n}
    {val : ℝ} (hflat : ∀ t : Fin T, R t j₀ = val) (t : Fin T) :
    centeredReturns R t j₀ = 0 := by
  have hT : T ≠ 0 := Nat.ne_zero_of_lt t.isLt
  have hT_real : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hmean : sampleMean R j₀ = val := by
    rw [sampleMean_def]
    simp [hflat, inv_mul_cancel_left₀ hT_real]
  rw [centeredReturns_apply, hflat t, hmean, sub_self]

/-- A flat asset column produces zero column, zero row, zero diagonal entry, non-invertibility,
and failure of positive definiteness in `sampleCov`. -/
theorem sampleCov_flat_not_posDef {T n : ℕ} (scale : ℝ) (R : Matrix (Fin T) (Fin n) ℝ)
    {j₀ : Fin n} {val : ℝ} (hflat : ∀ t : Fin T, R t j₀ = val) :
    (∀ i : Fin n, sampleCov scale R i j₀ = 0) ∧
      (∀ i : Fin n, sampleCov scale R j₀ i = 0) ∧
      sampleCov scale R j₀ j₀ = 0 ∧ ¬ (sampleCov scale R).PosDef := by
  have hzero := centeredReturns_flat_eq_zero R hflat
  have hcol : ∀ i : Fin n, sampleCov scale R i j₀ = 0 := fun i ↦ by
    simp only [sampleCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, hzero, mul_zero, Finset.sum_const_zero]
  have hrow : ∀ i : Fin n, sampleCov scale R j₀ i = 0 := fun i ↦ by
    simp only [sampleCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, hzero, zero_mul, Finset.sum_const_zero, mul_zero]
  exact ⟨hcol, hrow, hcol j₀, not_posDef_of_diag_eq_zero (hcol j₀)⟩

/-- Consequently, `sampleCov` with a flat asset is singular (`det = 0`). -/
theorem sampleCov_flat_det_eq_zero {T n : ℕ} (scale : ℝ) (R : Matrix (Fin T) (Fin n) ℝ)
    {j₀ : Fin n} {val : ℝ} (hflat : ∀ t : Fin T, R t j₀ = val) :
    (sampleCov scale R).det = 0 := by
  have hrow := (sampleCov_flat_not_posDef scale R hflat).2.1
  exact Matrix.det_eq_zero_of_row_eq_zero j₀ hrow

/-- No Goldfarb–Idnani factorisation invariant `IsGIInvariant` can exist when `Sigma = sampleCov`
carries a flat-quoted asset (reflecting the solver rejecting singular $\Sigma$). -/
theorem not_isGIInvariant_of_flat_asset {T n k : ℕ} (hkn : k ≤ n) (scale : ℝ)
    (R : Matrix (Fin T) (Fin n) ℝ) {j₀ : Fin n} {val : ℝ}
    (hflat : ∀ t : Fin T, R t j₀ = val) (A : Matrix (Fin n) (Fin k) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin k) (Fin k) ℝ) :
    ¬ IsGIInvariant hkn (sampleCov scale R) A J U := fun hinv ↦
  (sampleCov_flat_not_posDef scale R hflat).2.2.2 hinv.posDef

/-- Return matrix after dropping degenerate flat column `j₀`. -/
def dropAssetReturns {T n : ℕ} (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) :
    Matrix (Fin T) (Fin n) ℝ := R.submatrix id j₀.succAbove

lemma dropAssetReturns_def {T n : ℕ} (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) :
    dropAssetReturns R j₀ = R.submatrix id j₀.succAbove := by rfl

@[simp, grind =] lemma dropAssetReturns_apply {T n : ℕ}
    (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) (t : Fin T) (j : Fin n) :
    dropAssetReturns R j₀ t j = R t (j₀.succAbove j) := by rfl

/-- Sample means commute with dropping asset `j₀`. -/
@[simp] theorem sampleMean_dropAssetReturns {T n : ℕ}
    (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) (j : Fin n) :
    sampleMean (dropAssetReturns R j₀) j = sampleMean R (j₀.succAbove j) := by rfl

/-- Centered returns commute with dropping asset `j₀`. -/
theorem centeredReturns_dropAssetReturns {T n : ℕ}
    (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) :
    centeredReturns (dropAssetReturns R j₀) = (centeredReturns R).submatrix id j₀.succAbove := by
  ext t j; simp [centeredReturns_apply]

/-- Sample covariance of the reduced universe equals the corresponding principal submatrix of
the original sample covariance. -/
theorem sampleCov_dropAssetReturns {T n : ℕ} (scale : ℝ)
    (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) :
    sampleCov scale (dropAssetReturns R j₀) =
      (sampleCov scale R).submatrix j₀.succAbove j₀.succAbove := by
  ext i j
  simp [sampleCov_def, centeredReturns_dropAssetReturns, Matrix.mul_apply]

/-- When `0 < scale`, `sampleCov scale R` is positive definite if and only if the centered
return columns are linearly independent (`Function.Injective (centeredReturns R).mulVec`). -/
theorem posDef_sampleCov_iff_injective {T n : ℕ} {scale : ℝ} (hscale : 0 < scale)
    (R : Matrix (Fin T) (Fin n) ℝ) :
    (sampleCov scale R).PosDef ↔ Function.Injective (centeredReturns R).mulVec := by
  have hpsd := sampleCov_posSemidef hscale.le R
  refine ⟨fun hpd v w hvw ↦ ?_, fun hinj ↦ ?_⟩
  · have hdiff : centeredReturns R *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
    have hq : (v - w) ⬝ᵥ (sampleCov scale R *ᵥ (v - w)) = 0 := by
      rw [dotProduct_sampleCov_mulVec, hdiff, zero_dotProduct, mul_zero]
    by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    linarith
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
    change 0 < v ⬝ᵥ (sampleCov scale R *ᵥ v)
    rw [dotProduct_sampleCov_mulVec]
    have hX : centeredReturns R *ᵥ v ≠ 0 := fun h0 ↦
      hv (hinj (by simpa [mulVec_zero] using h0))
    have hpos : 0 < (centeredReturns R *ᵥ v) ⬝ᵥ (centeredReturns R *ᵥ v) := by
      refine lt_of_le_of_ne (dotProduct_self_star_nonneg _) (Ne.symm fun heq ↦ hX ?_)
      exact (dotProduct_self_eq_zero_iff_p _).mp heq
    exact mul_pos hscale hpos

/-- Embed an `n`-asset portfolio vector `w` into the `(n + 1)`-asset universe by placing zero
weight on the dropped flat asset `j₀`. -/
def insertZeroPortfolioWeight {n : ℕ} (j₀ : Fin (n + 1)) (w : Fin n → ℝ) :
    Fin (n + 1) → ℝ := j₀.insertNth (0 : ℝ) w

lemma insertZeroPortfolioWeight_def {n : ℕ} (j₀ : Fin (n + 1)) (w : Fin n → ℝ) :
    insertZeroPortfolioWeight j₀ w = j₀.insertNth (0 : ℝ) w := by rfl

@[simp] theorem insertZeroPortfolioWeight_self {n : ℕ} (j₀ : Fin (n + 1)) (w : Fin n → ℝ) :
    insertZeroPortfolioWeight j₀ w j₀ = 0 :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ (0 : ℝ) w

@[simp] theorem insertZeroPortfolioWeight_succAbove {n : ℕ} (j₀ : Fin (n + 1))
    (w : Fin n → ℝ) (j : Fin n) :
    insertZeroPortfolioWeight j₀ w (j₀.succAbove j) = w j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ (0 : ℝ) w j

/-- Embedding by zero weight on `j₀` preserves long-only portfolio feasibility identically. -/
theorem isLongOnlyPortfolio_insertZero {n : ℕ} (j₀ : Fin (n + 1)) (w : Fin n → ℝ) :
    IsLongOnlyPortfolio (insertZeroPortfolioWeight j₀ w) ↔ IsLongOnlyPortfolio w := by
  rw [isLongOnlyPortfolio_iff, isLongOnlyPortfolio_iff]
  have hsum : ∑ i : Fin (n + 1), insertZeroPortfolioWeight j₀ w i = ∑ j : Fin n, w j := by
    rw [Fin.sum_univ_succAbove _ j₀, insertZeroPortfolioWeight_self, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ insertZeroPortfolioWeight_succAbove j₀ w j
  rw [hsum]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ by simpa using h (j₀.succAbove j), fun h i ↦ ?_⟩
  exact Fin.succAboveCases j₀ (by simp) (fun j ↦ by simpa using h j) i

/-- Portfolio variance of `insertZeroPortfolioWeight j₀ w` under `sampleCov scale R` equals
the variance of `w` under the reduced covariance `sampleCov scale (dropAssetReturns R j₀)`. -/
theorem sampleCov_insertZero_quad {T n : ℕ} (scale : ℝ)
    (R : Matrix (Fin T) (Fin (n + 1)) ℝ) (j₀ : Fin (n + 1)) (w : Fin n → ℝ) :
    insertZeroPortfolioWeight j₀ w ⬝ᵥ
        (sampleCov scale R *ᵥ insertZeroPortfolioWeight j₀ w) =
      w ⬝ᵥ (sampleCov scale (dropAssetReturns R j₀) *ᵥ w) := by
  rw [dotProduct_sampleCov_mulVec, dotProduct_sampleCov_mulVec]
  have hmul : centeredReturns R *ᵥ insertZeroPortfolioWeight j₀ w =
      centeredReturns (dropAssetReturns R j₀) *ᵥ w := by
    ext t
    simp only [mulVec, dotProduct, centeredReturns_dropAssetReturns, submatrix_apply, id_eq]
    rw [Fin.sum_univ_succAbove _ j₀, insertZeroPortfolioWeight_self, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [insertZeroPortfolioWeight_succAbove]
  rw [hmul]

/-- When asset `j₀` is quoted flat across the window, any `(n + 1)`-asset vector `w` has the
exact same sample portfolio variance as its `n`-asset projection `w ∘ j₀.succAbove` under
`dropAssetReturns R j₀`. -/
theorem sampleCov_flat_quad_eq_insertZero {T n : ℕ} (scale : ℝ)
    (R : Matrix (Fin T) (Fin (n + 1)) ℝ) {j₀ : Fin (n + 1)} {val : ℝ}
    (hflat : ∀ t : Fin T, R t j₀ = val) (w : Fin (n + 1) → ℝ) :
    w ⬝ᵥ (sampleCov scale R *ᵥ w) =
      (w ∘ j₀.succAbove) ⬝ᵥ (sampleCov scale (dropAssetReturns R j₀) *ᵥ (w ∘ j₀.succAbove)) := by
  rw [dotProduct_sampleCov_mulVec, dotProduct_sampleCov_mulVec]
  have hzero := centeredReturns_flat_eq_zero R hflat
  have hmul : centeredReturns R *ᵥ w =
      centeredReturns (dropAssetReturns R j₀) *ᵥ (w ∘ j₀.succAbove) := by
    ext t
    simp only [mulVec, dotProduct, centeredReturns_dropAssetReturns, submatrix_apply, id_eq,
      Function.comp_apply]
    rw [Fin.sum_univ_succAbove _ j₀, hzero t, zero_mul, zero_add]
  rw [hmul]

end SampleCovariance

/-! ### 3. Efficient Frontier Sweep, Monotonicity, and Single-Asset Concentration -/

section FrontierSweep

/-- **Portfolio frontier hit optimality (`ssec:frontier` + `prop:recover`)**: cached `(J, R)`
from a prior solve recovers and certifies the global portfolio minimizer at `rho₂` whenever
`sweepU` has nonnegative inequality multipliers and `sweepX` violates no inactive constraint,
agreeing identically with cold `runGI`. -/
theorem portfolio_sweepHit_optimal {n k : ℕ} {hkn : k ≤ n}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} {act : Fin k → Fin (n + 1)}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant hkn Sigma ((portfolioC n).submatrix id act) J R) (hR : IsUnit R)
    (rho₂ : ℝ) (mu : Fin n → ℝ)
    (hu : let xu := sweepUnconstrainedMin J (rho₂ • mu)
      let y := sweepY R (sweepRho ((portfolioC n).submatrix id act)
        (portfolioB n ∘ act) xu)
      let u := sweepU R y
      ∀ p : Fin k, 1 ≤ (act p : ℕ) → 0 ≤ u p)
    (hfeas_out : let xu := sweepUnconstrainedMin J (rho₂ • mu)
      let y := sweepY R (sweepRho ((portfolioC n).submatrix id act)
        (portfolioB n ∘ act) xu)
      let x := sweepX hkn J xu y
      ∀ i : Fin (n + 1), i ∉ Set.range act →
        constraintViolation 1 (portfolioC n) (portfolioB n) x i ≤ 0)
    {wCold : Fin n → ℝ}
    (hcold : IsOptimalGI Sigma (rho₂ • mu) 1 (portfolioC n) (portfolioB n) wCold) :
    let xu := sweepUnconstrainedMin J (rho₂ • mu)
    let y := sweepY R (sweepRho ((portfolioC n).submatrix id act)
      (portfolioB n ∘ act) xu)
    let x := sweepX hkn J xu y
    let u := sweepU R y
    IsKKTGI Sigma (rho₂ • mu) 1 (portfolioC n) (portfolioB n) x (extendMultipliers act u) ∧
      IsOptimalGI Sigma (rho₂ • mu) 1 (portfolioC n) (portfolioB n) x ∧ x = wCold :=
  ⟨(sweepHit_isKKTGI h hR (rho₂ • mu) hu hfeas_out).2.1,
    (sweepHit_isKKTGI h hR (rho₂ • mu) hu hfeas_out).2.2,
    sweepHit_eq_cold_optimal h hR (rho₂ • mu) hu hfeas_out hcold⟩

/-- **Portfolio frontier miss repair and resume (`ssec:frontier` + `prop:repair`)**: when a cached
active set `act` has stale multipliers at a new frontier parameter `rho₂`, `sweepRepair` drops
at most `k` inequality constraints while keeping `(J, R)` and `sweepRepair` resuming via
`runGIFrom` produces the exact same optimal portfolio as a cold `runGI` solve. -/
theorem portfolio_sweepRepair_resume_eq_cold {n k : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (rho₂ : ℝ) (mu : Fin n → ℝ) (hkn : k ≤ n)
    {act : Fin k → Fin (n + 1)} {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hinv : IsGIInvariant hkn Sigma ((portfolioC n).submatrix id act) J R) (hR : IsUnit R)
    {kCold : ℕ} {actCold : Fin kCold → Fin (n + 1)} {wCold : Fin n → ℝ}
    {uCold : Fin kCold → ℝ}
    (hcold : runGI 1 Sigma hSigma (rho₂ • mu) (portfolioC n) (portfolioB n) =
      GIOuterOutcome.optimal kCold actCold wCold uCold) :
    match sweepRepair 1 (portfolioC n) (portfolioB n) (rho₂ • mu) k hkn act J R with
    | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
      k' + passes = k ∧ passes ≤ k ∧
        ∃ kWarm actWarm wWarm uWarm,
          runGIFrom 1 Sigma (rho₂ • mu) (portfolioC n) (portfolioB n) k' hk' act' J' R' x' u' =
            GIOuterOutcome.optimal kWarm actWarm wWarm uWarm ∧ wWarm = wCold := by
  have hpass := sweepRepair_passes_le (mEq := 1) (C := portfolioC n) (b := portfolioB n)
    (a := rho₂ • mu) hkn hinv hR
  have hres := sweepRepair_resume_eq_cold_optimal hSigma (rho₂ • mu) hkn hinv hR hcold
  cases hrep : sweepRepair 1 (portfolioC n) (portfolioB n) (rho₂ • mu) k hkn act J R with
  | ready k' hk' act' J' R' x' u' passes =>
    rw [hrep] at hpass hres
    exact ⟨hpass.1, hpass.2, hres⟩

/-- **Expected-return monotonicity along the efficient frontier**: for `rho₁ < rho₂`, optimal
portfolios `w₁` (at `rho₁`) and `w₂` (at `rho₂`) satisfy `mu ⬝ᵥ w₁ ≤ mu ⬝ᵥ w₂`. -/
theorem portfolio_frontier_return_mono {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {mu w₁ w₂ : Fin n → ℝ} {rho₁ rho₂ : ℝ} (hrho : rho₁ < rho₂)
    (hw₁ : IsOptimalGI Sigma (rho₁ • mu) 1 (portfolioC n) (portfolioB n) w₁)
    (hw₂ : IsOptimalGI Sigma (rho₂ • mu) 1 (portfolioC n) (portfolioB n) w₂) :
    mu ⬝ᵥ w₁ ≤ mu ⬝ᵥ w₂ := by
  have h12 := hw₁.le_of_feasible hw₂.feasible
  have h21 := hw₂.le_of_feasible hw₁.feasible
  rw [qpObjGI_def, qpObjGI_def, smul_dotProduct, smul_eq_mul, smul_dotProduct, smul_eq_mul]
    at h12 h21
  have hmul : (rho₂ - rho₁) * (mu ⬝ᵥ w₁ - mu ⬝ᵥ w₂) ≤ 0 := by linarith
  have hnonpos : mu ⬝ᵥ w₁ - mu ⬝ᵥ w₂ ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hrho)
  linarith

/-- **Variance monotonicity along the efficient frontier**: for `0 ≤ rho₁ < rho₂`, optimal
portfolios `w₁` (at `rho₁`) and `w₂` (at `rho₂`) satisfy
`w₁ ⬝ᵥ (Sigma *ᵥ w₁) ≤ w₂ ⬝ᵥ (Sigma *ᵥ w₂)`. -/
theorem portfolio_frontier_variance_mono {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    {mu w₁ w₂ : Fin n → ℝ} {rho₁ rho₂ : ℝ} (h0 : 0 ≤ rho₁) (hrho : rho₁ < rho₂)
    (hw₁ : IsOptimalGI Sigma (rho₁ • mu) 1 (portfolioC n) (portfolioB n) w₁)
    (hw₂ : IsOptimalGI Sigma (rho₂ • mu) 1 (portfolioC n) (portfolioB n) w₂) :
    w₁ ⬝ᵥ (Sigma *ᵥ w₁) ≤ w₂ ⬝ᵥ (Sigma *ᵥ w₂) := by
  have hret := portfolio_frontier_return_mono hrho hw₁ hw₂
  have h12 := hw₁.le_of_feasible hw₂.feasible
  rw [qpObjGI_def, qpObjGI_def, smul_dotProduct, smul_eq_mul, smul_dotProduct, smul_eq_mul]
    at h12
  have hprod : 0 ≤ rho₁ * (mu ⬝ᵥ w₂ - mu ⬝ᵥ w₁) := mul_nonneg h0 (sub_nonneg.mpr hret)
  linarith

/-- **Single-asset concentration at large return weight `rho`**: whenever `iMax` satisfies
`Sigma iMax iMax - Sigma j iMax ≤ rho * (mu iMax - mu j)` for every asset `j` (automatic for
sufficiently large `rho` whenever `iMax` uniquely maximizes `mu`), the KKT certificate holds at
`Pi.single iMax 1`, so for `Sigma.PosDef` the unique frontier solution concentrates 100% in asset
`iMax`. -/
theorem portfolio_concentrates_single_asset {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {mu : Fin n → ℝ} {iMax : Fin n} {rho : ℝ}
    (hrho : ∀ j : Fin n, Sigma iMax iMax - Sigma j iMax ≤ rho * (mu iMax - mu j))
    {w : Fin n → ℝ} (hw : IsOptimalGI Sigma (rho • mu) 1 (portfolioC n) (portfolioB n) w) :
    w = Pi.single iMax 1 := by
  let wStar : Fin n → ℝ := Pi.single iMax (1 : ℝ)
  let lam : Fin (n + 1) → ℝ :=
    Fin.cases (Sigma iMax iMax - rho * mu iMax)
      (fun j ↦ (Sigma j iMax - Sigma iMax iMax) + rho * (mu iMax - mu j))
  have hkkt : IsKKTGI Sigma (rho • mu) 1 (portfolioC n) (portfolioB n) wStar lam := by
    rw [portfolio_kkt_iff]
    refine ⟨⟨?_, fun j ↦ ?_⟩, fun r ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · simp [wStar, Pi.single_apply]
    · by_cases hj : j = iMax
      · subst hj; simp [wStar]
      · simp [wStar, Pi.single_eq_of_ne hj]
    · have hS : (Sigma *ᵥ wStar) r = Sigma r iMax := by
        simp [wStar, mulVec, dotProduct, Pi.single_apply]
      rw [hS]
      simp only [lam, Fin.cases_zero, Fin.cases_succ]
      ring
    · simp only [lam, Fin.cases_succ]
      linarith [hrho j]
    · by_cases hj : j = iMax
      · subst hj; simp [lam]
      · simp [wStar, Pi.single_eq_of_ne hj]
  exact eq_of_isKKTGI hSigma hkkt hw

end FrontierSweep

/-! ### 4. End-to-End Correlated `Fin 2` Long-Only Portfolio Witness -/

section ConcreteWitness

/-- **End-to-end correlated `Fin 2` portfolio witness**: for the correlated positive-definite
covariance `Sigma = ![![5, 3], ![3, 5]]` and mean `mu = ![3, 1]`:
- At the minimum-variance corner (`rho = 0`), cold `runGI` and `pdasRepairStep` both certify the
  interior portfolio `![1 / 2, 1 / 2]` (`act = ![0]`, both assets held).
- At the return-seeking corner (`rho = 3`), `portfolio_concentrates_single_asset` proves the
  unique optimum concentrates onto `![1, 0]` (`act₁ = ![0, 2]`), and the cached `(J, R)` satisfies
  `IsGIInvariant` and passes `portfolio_sweepHit_optimal` in zero repairs.
- Reusing that stale `(act₁, J, R)` back at `rho = 0` triggers one repair drop (`passes = 1`,
  dropping the bound constraint with negative multiplier `-2`) and resumes via `runGIFrom` to the
  exact cold minimum-variance portfolio `![1 / 2, 1 / 2]`. -/
theorem portfolio_correlated_fin2_witness :
    ∃ (Sigma : Matrix (Fin 2) (Fin 2) ℝ) (mu : Fin 2 → ℝ) (hSigma : Sigma.PosDef)
      (act₁ : Fin 2 → Fin (2 + 1)) (J₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (R₁ : Matrix (Fin 2) (Fin 2) ℝ),
      Sigma = Matrix.of ![![(5 : ℝ), 3], ![3, 5]] ∧
      IsGIInvariant le_rfl Sigma ((portfolioC 2).submatrix id act₁) J₁ R₁ ∧ IsUnit R₁ ∧
      pdasInitSet 1 Sigma 0 (portfolioC 2) (portfolioB 2) = {0} ∧
      pdasRepairStep 1 Sigma 0 (portfolioC 2) (portfolioB 2) {0} = {0} ∧
      pdasPrimal Sigma 0 (portfolioC 2) (portfolioB 2) {0} = ![1 / 2, 1 / 2] ∧
      (∃ k₀ act₀ u₀,
        runGI 1 Sigma hSigma 0 (portfolioC 2) (portfolioB 2) =
          GIOuterOutcome.optimal k₀ act₀ ![1 / 2, 1 / 2] u₀) ∧
      (∀ w, IsOptimalGI Sigma ((3 : ℝ) • mu) 1 (portfolioC 2) (portfolioB 2) w → w = ![1, 0]) ∧
      (match sweepRepair 1 (portfolioC 2) (portfolioB 2) ((3 : ℝ) • mu) 2 le_rfl act₁ J₁ R₁ with
        | SweepRepairOutcome.ready k' _ _ _ _ x' _ passes =>
          k' = 2 ∧ passes = 0 ∧ x' = ![1, 0]) ∧
      (match sweepRepair 1 (portfolioC 2) (portfolioB 2) 0 2 le_rfl act₁ J₁ R₁ with
        | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
          k' = 1 ∧ passes = 1 ∧ x' = ![1 / 2, 1 / 2] ∧
          ∃ kW actW uW,
            runGIFrom 1 Sigma 0 (portfolioC 2) (portfolioB 2) k' hk' act' J' R' x' u' =
              GIOuterOutcome.optimal kW actW ![1 / 2, 1 / 2] uW) := by
  let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(5 : ℝ), 3], ![3, 5]]
  let mu : Fin 2 → ℝ := ![3, 1]
  have hSymm : Sigma.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hSigma : Sigma.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun v hv ↦ by
      rw [show star v ⬝ᵥ (Sigma *ᵥ v) = 3 * (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 + 2 * v 1 ^ 2 by
        simp [Sigma, dotProduct, mulVec, Fin.sum_univ_two]; ring]
      rcases Function.ne_iff.mp hv with ⟨i, hi⟩
      fin_cases i <;> { dsimp at hi; nlinarith [sq_pos_of_ne_zero hi] }
  let act₁ : Fin 2 → Fin 3 := ![0, 2]
  let J₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), -1 / 2], ![1 / 4, 1 / 2]]
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 2]]
  have hC0 : ∀ r : Fin 2, portfolioC 2 r 0 = 1 := portfolioC_apply_zero 2
  have hC1 : ∀ r : Fin 2, portfolioC 2 r 1 = if r = 0 then 1 else 0 := fun r ↦
    portfolioC_apply_succ 2 r 0
  have hC2 : ∀ r : Fin 2, portfolioC 2 r 2 = if r = 1 then 1 else 0 := fun r ↦
    portfolioC_apply_succ 2 r 1
  have hB0 : portfolioB 2 0 = 1 := portfolioB_zero 2
  have hB1 : portfolioB 2 1 = 0 := portfolioB_succ 2 0
  have hB2 : portfolioB 2 2 = 0 := portfolioB_succ 2 1
  have hinv : IsGIInvariant le_rfl Sigma ((portfolioC 2).submatrix id act₁) J₁ R₁ := by
    rw [isGIInvariant_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Sigma, J₁, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R₁]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [J₁, act₁, R₁, splitJ1_def, Matrix.mul_apply, Fin.sum_univ_two, hC0, hC2]
    · ext i; exact Fin.elim0 i
  have hR₁ : IsUnit R₁ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [R₁, Matrix.det_fin_two]
  have hSigma_det : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit
  have hkk0 : IsKKTGI Sigma 0 1 (portfolioC 2) (portfolioB 2) ![1 / 2, 1 / 2] ![4, 0, 0] := by
    rw [show (0 : Fin 2 → ℝ) = (0 : ℝ) • mu by simp, portfolio_kkt_iff]
    refine ⟨⟨by norm_num [Fin.sum_univ_two], fun i ↦ by fin_cases i <;> norm_num⟩,
      fun r ↦ by fin_cases r <;> norm_num [Sigma, mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> norm_num⟩
  have hinit : pdasInitSet 1 Sigma 0 (portfolioC 2) (portfolioB 2) = {0} := by
    ext i
    rw [mem_pdasInitSet, unconstrainedMinGI_zero, mulVec_zero, Pi.zero_apply]
    fin_cases i <;> norm_num [hB0, hB1, hB2]
  have hA0 : Function.Injective (workingCols (portfolioC 2) {0}).mulVec := fun u v huv ↦ by
    have h0 := congrFun huv 0
    rw [← mulVec_pdasExtend, ← mulVec_pdasExtend] at h0
    ext i
    have hi : i = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    subst hi
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hC0] using h0
  have hD0 := (posDef_workingDualHessian_iff_injective hSigma (portfolioC 2) {0}).mpr hA0
  have hSig_eq : Sigma *ᵥ ![1 / 2, 1 / 2] = portfolioC 2 *ᵥ ![4, 0, 0] := by
    have hS : Sigma *ᵥ ![1 / 2, 1 / 2] = ![4, 4] := by
      ext r; fin_cases r <;> norm_num [Sigma, mulVec, dotProduct, Fin.sum_univ_two]
    have hC : portfolioC 2 *ᵥ ![4, 0, 0] = ![4, 4] := by
      ext r; fin_cases r <;> simp [mulVec, dotProduct, Fin.sum_univ_three, hC0, hC1, hC2]
    exact hS.trans hC.symm
  have hlam0 : pdasLambda Sigma 0 (portfolioC 2) (portfolioB 2) {0} = ![4, 0, 0] := by
    have hsol : workingDualHessian Sigma (portfolioC 2) {0} *ᵥ
        (fun _ : ↥({0} : Finset (Fin 3)) ↦ (4 : ℝ)) =
        workingRhs (portfolioB 2) {0} -
          (workingCols (portfolioC 2) {0})ᵀ *ᵥ unconstrainedMinGI Sigma 0 := by
      have hGinv_c : Sigma⁻¹ *ᵥ ((portfolioC 2) *ᵥ ![4, 0, 0]) = ![1 / 2, 1 / 2] := by
        have h := congrArg (Sigma⁻¹ *ᵥ ·) hSig_eq
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Sigma hSigma_det, one_mulVec] at h
        exact h.symm
      ext j
      have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
      subst hj
      have hcol : workingCols (portfolioC 2) {0} *ᵥ
          (fun _ : ↥({0} : Finset (Fin 3)) ↦ (4 : ℝ)) = portfolioC 2 *ᵥ ![4, 0, 0] := by
        ext r; fin_cases r <;> simp [mulVec, dotProduct, Fin.sum_univ_three, hC0, hC1, hC2]
      rw [workingDualHessian_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hcol,
        hGinv_c, unconstrainedMinGI_zero, mulVec_zero, sub_zero]
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, hC0, hB0]
    have hinv_sol := congrArg ((workingDualHessian Sigma (portfolioC 2) {0})⁻¹ *ᵥ ·) hsol
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD0.isUnit),
      one_mulVec] at hinv_sol
    ext i; fin_cases i
    · dsimp
      rw [pdasLambda_apply_mem Sigma 0 (portfolioC 2) (portfolioB 2) (Finset.mem_singleton_self 0),
        ← congrFun hinv_sol ⟨0, Finset.mem_singleton_self 0⟩]
    · rw [pdasLambda_apply_notMem Sigma 0 (portfolioC 2) (portfolioB 2) (by simp)]; norm_num
    · rw [pdasLambda_apply_notMem Sigma 0 (portfolioC 2) (portfolioB 2) (by simp)]; norm_num
  have hx0 : pdasPrimal Sigma 0 (portfolioC 2) (portfolioB 2) {0} = ![1 / 2, 1 / 2] := by
    rw [pdasPrimal_def, unconstrainedMinGI_zero, zero_add, hlam0]
    have h := congrArg (Sigma⁻¹ *ᵥ ·) hSig_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Sigma hSigma_det, one_mulVec] at h
    exact h.symm
  have hfix : pdasRepairStep 1 Sigma 0 (portfolioC 2) (portfolioB 2) {0} = {0} := by
    ext i; rw [mem_pdasRepairStep, hx0, hlam0]
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, hC0, hC1, hC2, hB0, hB1, hB2]
  have hcold0 : ∃ k₀ act₀ u₀,
      runGI 1 Sigma hSigma 0 (portfolioC 2) (portfolioB 2) =
        GIOuterOutcome.optimal k₀ act₀ ![1 / 2, 1 / 2] u₀ := by
    have hterm := runGI_terminates (mEq := 1) hSigma 0 (portfolioC 2) (portfolioB 2)
    cases hrun : runGI 1 Sigma hSigma 0 (portfolioC 2) (portfolioB 2) with
    | step => rw [hrun] at hterm; exact False.elim hterm
    | infeasible =>
      rw [hrun] at hterm
      have hmem : (![(1 / 2 : ℝ), 1 / 2]) ∈ feasibleSetGI 1 (portfolioC 2) (portfolioB 2) :=
        (mem_feasibleSetGI_iff).mpr hkk0.feasible
      rw [hterm] at hmem; exact False.elim hmem
    | optimal k₀ act₀ x₀ u₀ =>
      rw [hrun] at hterm
      have heq := eq_of_isKKTGI hSigma hkk0 hterm.2.2
      exact ⟨k₀, act₀, u₀, heq ▸ rfl⟩
  have hconc3 : ∀ w,
      IsOptimalGI Sigma ((3 : ℝ) • mu) 1 (portfolioC 2) (portfolioB 2) w → w = ![1, 0] := by
    intro w hw
    have h := portfolio_concentrates_single_asset hSigma (iMax := 0) (rho := 3) (fun j ↦ by
      fin_cases j <;> norm_num [Sigma, mu]) hw
    rw [h]; ext i; fin_cases i <;> simp
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hR₁T_det : IsUnit R₁ᵀ.det := by rw [Matrix.det_transpose]; exact hR₁_det
  have hsweep3 : match sweepRepair 1 (portfolioC 2) (portfolioB 2) ((3 : ℝ) • mu) 2 le_rfl
      act₁ J₁ R₁ with
      | SweepRepairOutcome.ready k' _ _ _ _ x' _ passes =>
        k' = 2 ∧ passes = 0 ∧ x' = ![1, 0] := by
    classical
    have hxu3 : sweepUnconstrainedMin J₁ ((3 : ℝ) • mu) = ![9 / 4, -3 / 4] := by
      ext r; fin_cases r <;>
        norm_num [sweepUnconstrainedMin_def, J₁, mu, mulVec, dotProduct, Fin.sum_univ_two]
    have hrho3 : sweepRho ((portfolioC 2).submatrix id act₁) (portfolioB 2 ∘ act₁)
        (sweepUnconstrainedMin J₁ ((3 : ℝ) • mu)) = ![-1 / 2, 3 / 4] := by
      rw [hxu3]; ext p; fin_cases p <;>
        norm_num [sweepRho_def, act₁, mulVec, dotProduct, Fin.sum_univ_two, hC0, hC2, hB0, hB2]
    have hy3 : sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁) (portfolioB 2 ∘ act₁)
        (sweepUnconstrainedMin J₁ ((3 : ℝ) • mu))) = ![-1, 2] := by
      rw [hrho3]
      have h := congrArg (R₁ᵀ⁻¹ *ᵥ ·)
        (by ext p; fin_cases p <;> norm_num [R₁, mulVec, dotProduct, Fin.sum_univ_two] :
          R₁ᵀ *ᵥ ![-1, 2] = ![-1 / 2, 3 / 4])
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R₁ᵀ hR₁T_det,
        one_mulVec, ← sweepY_def] at h
      exact h.symm
    have hx3 : sweepX le_rfl J₁ (sweepUnconstrainedMin J₁ ((3 : ℝ) • mu))
        (sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁) (portfolioB 2 ∘ act₁)
          (sweepUnconstrainedMin J₁ ((3 : ℝ) • mu)))) = ![1, 0] := by
      rw [hy3, hxu3]; ext r; fin_cases r <;>
        norm_num [sweepX_def, splitJ1_def, J₁, mulVec, dotProduct, Fin.sum_univ_two]
    have hu3 : sweepU R₁ (sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁)
        (portfolioB 2 ∘ act₁) (sweepUnconstrainedMin J₁ ((3 : ℝ) • mu)))) = ![-4, 4] := by
      rw [hy3]
      have h := congrArg (R₁⁻¹ *ᵥ ·)
        (by ext p; fin_cases p <;> norm_num [R₁, mulVec, dotProduct, Fin.sum_univ_two] :
          R₁ *ᵥ ![-4, 4] = ![-1, 2])
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R₁ hR₁_det,
        one_mulVec, ← sweepU_def] at h
      exact h.symm
    have hnn3 : ∀ p : Fin 2, 1 ≤ (act₁ p : ℕ) →
        0 ≤ sweepU R₁ (sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁)
          (portfolioB 2 ∘ act₁) (sweepUnconstrainedMin J₁ ((3 : ℝ) • mu)))) p := by
      rw [hu3]; intro p hp; fin_cases p
      · exact absurd hp (by simp [act₁])
      · norm_num
    have hrep3 := sweepRepair_eq_ready 1 (portfolioC 2) (portfolioB 2) ((3 : ℝ) • mu) le_rfl
      act₁ J₁ R₁ hnn3
    rw [hrep3, hx3]
    exact ⟨rfl, rfl, rfl⟩
  have hsweep0 : match sweepRepair 1 (portfolioC 2) (portfolioB 2) 0 2 le_rfl act₁ J₁ R₁ with
      | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
        k' = 1 ∧ passes = 1 ∧ x' = ![1 / 2, 1 / 2] ∧
        ∃ kW actW uW,
          runGIFrom 1 Sigma 0 (portfolioC 2) (portfolioB 2) k' hk' act' J' R' x' u' =
            GIOuterOutcome.optimal kW actW ![1 / 2, 1 / 2] uW := by
    have hxu0 : sweepUnconstrainedMin J₁ 0 = 0 := sweepUnconstrainedMin_zero J₁
    have hrho0 : sweepRho ((portfolioC 2).submatrix id act₁) (portfolioB 2 ∘ act₁)
        (sweepUnconstrainedMin J₁ 0) = ![1, 0] := by
      rw [hxu0]; ext p; fin_cases p <;>
        norm_num [sweepRho_def, act₁, mulVec, dotProduct, hC0, hC2, hB0, hB2]
    have hy0 : sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁) (portfolioB 2 ∘ act₁)
        (sweepUnconstrainedMin J₁ 0)) = ![2, -1] := by
      rw [hrho0]
      have h := congrArg (R₁ᵀ⁻¹ *ᵥ ·)
        (by ext p; fin_cases p <;> norm_num [R₁, mulVec, dotProduct, Fin.sum_univ_two] :
          R₁ᵀ *ᵥ ![2, -1] = ![1, 0])
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R₁ᵀ hR₁T_det,
        one_mulVec, ← sweepY_def] at h
      exact h.symm
    have hu0 : sweepU R₁ (sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁)
        (portfolioB 2 ∘ act₁) (sweepUnconstrainedMin J₁ 0))) = ![5, -2] := by
      rw [hy0]
      have h := congrArg (R₁⁻¹ *ᵥ ·)
        (by ext p; fin_cases p <;> norm_num [R₁, mulVec, dotProduct, Fin.sum_univ_two] :
          R₁ *ᵥ ![5, -2] = ![2, -1])
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R₁ hR₁_det,
        one_mulVec, ← sweepU_def] at h
      exact h.symm
    let S0 := sweepBad 1 act₁ (sweepU R₁ (sweepY R₁ (sweepRho ((portfolioC 2).submatrix id act₁)
      (portfolioB 2 ∘ act₁) (sweepUnconstrainedMin J₁ 0))))
    have hS0 : S0 = {1} := by
      ext p; rw [mem_sweepBad, hu0]; fin_cases p <;> norm_num [act₁]
    have hbad0 : S0.Nonempty := ⟨1, by simp [hS0]⟩
    let pDrop : Fin 2 := S0.min' hbad0
    have hpDrop : pDrop = 1 := by simp [pDrop, hS0]
    have hdel_inv := isGIInvariant_delete (Nat.le_refl 2) hinv pDrop
    rw [deleteCol_def] at hdel_inv
    have hdel_R := isUnit_deleteChaseR (Nat.le_refl 2) hinv hR₁ pDrop
    have hact_eq : (act₁ ∘ pDrop.succAbove) = ![0] := by
      ext q; fin_cases q; simp [hpDrop, act₁]
    let act1' := act₁ ∘ pDrop.succAbove
    let J1' := deleteChaseJ (Nat.le_refl 2) J₁ R₁ pDrop
    let R1' := deleteChaseR R₁ pDrop
    have hact1' : act1' 0 = 0 := congrFun hact_eq 0
    have hsub1 : sweepX (Nat.le_succ 1) J1' (sweepUnconstrainedMin J1' 0)
        (sweepY R1' (sweepRho ((portfolioC 2).submatrix id act1') (portfolioB 2 ∘ act1')
          (sweepUnconstrainedMin J1' 0))) = ![1 / 2, 1 / 2] := by
      have hx_sub := sweepX_eq_subproblemPrimal hdel_inv hdel_R 0 (portfolioB 2 ∘ act1')
      dsimp only at hx_sub
      change sweepX (Nat.le_succ 1) J1' (sweepUnconstrainedMin J1' 0)
          (sweepY R1' (sweepRho ((portfolioC 2).submatrix id act1') (portfolioB 2 ∘ act1')
            (sweepUnconstrainedMin J1' 0))) =
        subproblemPrimal Sigma 0 ((portfolioC 2).submatrix id act1') (portfolioB 2 ∘ act1')
        at hx_sub
      have hA1' : Function.Injective ((portfolioC 2).submatrix id act1').mulVec :=
        hdel_inv.isUnit_R_iff_injective.mp hdel_R
      have heq_opt : ((portfolioC 2).submatrix id act1')ᵀ *ᵥ (![(1 / 2 : ℝ), 1 / 2]) =
          portfolioB 2 ∘ act1' := by
        ext q; fin_cases q; norm_num [hact1', hC0, hB0, mulVec, dotProduct]
      have hmin_opt : ∀ z, ((portfolioC 2).submatrix id act1')ᵀ *ᵥ z = portfolioB 2 ∘ act1' →
          qpObjGI Sigma 0 ![1 / 2, 1 / 2] ≤ qpObjGI Sigma 0 z := fun z hz ↦ by
        have hz0 : z 0 + z 1 = 1 := by
          have h0 := congrFun hz 0
          simpa [hact1', hC0, hB0, mulVec, dotProduct, Fin.sum_univ_two] using h0
        have hdiff := qpObjGI_sub_eq hSymm 0 ![1 / 2, 1 / 2] z
        have hquad : 0 ≤ (z - ![1 / 2, 1 / 2]) ⬝ᵥ (Sigma *ᵥ (z - ![1 / 2, 1 / 2])) := by
          simpa only [star_trivial] using
            hSigma.posSemidef.dotProduct_mulVec_nonneg (z - ![1 / 2, 1 / 2])
        have hlin : (Sigma *ᵥ ![1 / 2, 1 / 2] - 0) ⬝ᵥ (z - ![1 / 2, 1 / 2]) = 0 := by
          have hS0 : Sigma *ᵥ ![1 / 2, 1 / 2] = ![4, 4] := by
            ext r; fin_cases r <;> norm_num [Sigma, mulVec, dotProduct, Fin.sum_univ_two]
          rw [sub_zero, hS0]
          simp [dotProduct, Fin.sum_univ_two]; linarith
        linarith
      rw [hx_sub]
      exact (eq_subproblemPrimal_of_opt hSigma 0 hA1' (portfolioB 2 ∘ act1') heq_opt
        hmin_opt).symm
    have hrep1 : ∃ u', sweepRepair 1 (portfolioC 2) (portfolioB 2) 0 2 le_rfl act₁ J₁ R₁ =
        SweepRepairOutcome.ready 1 (Nat.le_succ 1) act1' J1' R1' ![1 / 2, 1 / 2] u' 1 := by
      have hstep := sweepRepair_succ_of_nonempty 1 (portfolioC 2) (portfolioB 2) 0 le_rfl
        act₁ J₁ R₁ hbad0
      dsimp only at hstep
      have hnn1 : ∀ p : Fin 1, 1 ≤ (act1' p : ℕ) →
          0 ≤ sweepU R1' (sweepY R1' (sweepRho ((portfolioC 2).submatrix id act1')
            (portfolioB 2 ∘ act1') (sweepUnconstrainedMin J1' 0))) p := by
        intro q hq
        have hq' : q = 0 := Fin.eq_zero q
        subst hq'; rw [hact1'] at hq; exact absurd hq (by decide)
      have hready := sweepRepair_eq_ready 1 (portfolioC 2) (portfolioB 2) 0 (Nat.le_succ 1)
        act1' J1' R1' hnn1
      have hsub1' := hsub1
      dsimp only [act1', J1', R1', pDrop, S0] at hready hsub1'
      rw [hready, hsub1'] at hstep
      exact ⟨_, hstep⟩
    obtain ⟨u', hrep_eq⟩ := hrep1
    obtain ⟨k₀, act₀, u₀, hcold_run⟩ := hcold0
    have hwarm := sweepRepair_resume_eq_cold_optimal hSigma 0 le_rfl hinv hR₁ hcold_run
    rw [hrep_eq] at hwarm ⊢
    dsimp only at hwarm ⊢
    obtain ⟨kW, actW, wW, uW, hrunW, heqW⟩ := hwarm
    rw [heqW] at hrunW
    exact ⟨rfl, rfl, rfl, kW, actW, uW, hrunW⟩
  exact ⟨Sigma, mu, hSigma, act₁, J₁, R₁, rfl, hinv, hR₁, hinit, hfix, hx0, hcold0, hconc3,
    hsweep3, hsweep0⟩

end ConcreteWitness

end Papers.arxiv_2608_30933

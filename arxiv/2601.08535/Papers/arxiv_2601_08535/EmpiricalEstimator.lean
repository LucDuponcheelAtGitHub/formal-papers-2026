module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.IIDRisk

/-!
# Section II-B: Empirical Estimator, Frequency-Restricted Loss, and Oracle Decomposition

This module formalizes Section II-B (lines 67–119) of
Haricharan Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side Information"*
(`arXiv:2601.08535v2`), comprising:

* The empirical frequency distribution estimator $\hat\pi^{\mathrm{emp}}_i(X^n) = N_i(X^n)/n$,
  unbiasedness, error orthogonality, and Theorem II.1 (eq. (4)):
  $\mathbb{E}_\pi[\|\pi - \hat\pi^{\mathrm{emp}}(X^n)\|^2] = (1 - \|\pi\|^2)/n$,
  $R(\hat\pi^{\mathrm{emp}}) = (1 - 1/d)/n$, and $R^* \le R(\hat\pi^{\mathrm{emp}}) \le 1/n$.
* The Section II-B Remark (`main.tex:87`) add-$\sqrt{n}/d$ minimax equalizer estimator
  $\hat\pi^{\mathrm{add}-\sqrt{n}/d}_i(X^n) = (N_i(X^n) + \sqrt{n}/d)/(n + \sqrt{n})$ and its
  constant squared $\ell_2$ risk $(1 - 1/d)/(\sqrt{n} + 1)^2$.
* Frequency-restricted squared loss $Q_l$, risk $R_l$, total mass $M_l$, oracle mass
  $\pi_l^{(\mathrm{or})} = M_l / \phi_l$, unavoidable oracle error, and the exact
  oracle–estimator decomposition (eqs. (5)–(8)).

## Main declarations

* `Papers.arxiv_2601_08535.empiricalEstimator`,
  `Papers.arxiv_2601_08535.iidExpect_empiricalEstimator`,
  `Papers.arxiv_2601_08535.iidExpect_sub_empiricalEstimator_mul_const`,
  `Papers.arxiv_2601_08535.estimatorL2Risk_empiricalEstimator`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_probSimplex_empiricalEstimator`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_probSimplexInt_empiricalEstimator`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_empiricalEstimator_le`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_le_empiricalEstimator`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_probSimplexInt_le_empiricalEstimator`,
  `Papers.arxiv_2601_08535.norm_sq_gt_inv_of_ne_simplexBarycenter`,
  `estimatorL2Risk_empiricalEstimator_lt_worstCaseL2Risk_of_ne_simplexBarycenter`,
  `Papers.arxiv_2601_08535.exists_counterexample_thm_kamath_ub_pointwise_eq_worstCase`,
  `Papers.arxiv_2601_08535.addSqrtNDivDEstimator`,
  `Papers.arxiv_2601_08535.estimatorL2Risk_addSqrtNDivDEstimator`.
* `Papers.arxiv_2601_08535.freqLoss`, `Papers.arxiv_2601_08535.freqRisk`,
  `Papers.arxiv_2601_08535.dist_sq_eq_sum_freqLoss`,
  `Papers.arxiv_2601_08535.estimatorL2Risk_eq_sum_freqRisk`,
  `Papers.arxiv_2601_08535.naturalFreqLoss`, `Papers.arxiv_2601_08535.freqTotalMass`,
  `Papers.arxiv_2601_08535.oracleFreqMass`, `Papers.arxiv_2601_08535.oracleFreqError`,
  `Papers.arxiv_2601_08535.naturalFreqLoss_eq_oracle_add_estimator`,
  `Papers.arxiv_2601_08535.naturalFreqLoss_eq_oracle_add_totalMass_sq`.

## Source correspondence

* `main.tex`, Section II-B: eq. (3), Theorem II.1
  (eq. (4)), and the add-$\sqrt{n}/d$ remark (lines 69–88); eqs. (5)–(8)
  (lines 89–119).

## Formalization notes

Theorem II.1 (eq. (4), `main.tex:76–82`) writes
$R^* \le R(\hat\pi^{\mathrm{emp}}) = \mathbb{E}[\|\pi - \hat\pi^{\mathrm{emp}}(X^n)\|^2]$
$= (1 - \|\pi\|^2)/n$, conflating the pointwise risk $(1 - \|\pi\|^2)/n$ at an arbitrary $\pi$
with the worst-case risk $R(\hat\pi^{\mathrm{emp}}) = (1 - 1/d)/n$ (strict inequality holds for
every non-uniform $\pi \in \mathcal{D}_d$; see `README.md`).
-/

public section

open scoped BigOperators
open Convex ProbabilityTheory

namespace Papers.arxiv_2601_08535

/-! ### 1. Empirical Estimator $\hat\pi^{\mathrm{emp}}$ and Risk Identity -/

section EmpiricalEstimator

/-- Empirical frequency distribution estimator $\hat\pi^{\mathrm{emp}}_i(x) = N_i(x)/n$
in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalEstimator {d n : ℕ} (x : Fin n → Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (symbolCount i x : ℝ) / (n : ℝ))

/-- Unfolding formula for `empiricalEstimator`. -/
lemma empiricalEstimator_def {d n : ℕ} (x : Fin n → Fin d) :
    empiricalEstimator x = WithLp.toLp 2 (fun i : Fin d ↦ (symbolCount i x : ℝ) / (n : ℝ)) := by rfl

/-- Coordinate evaluation of `empiricalEstimator`. -/
@[simp, grind =]
lemma empiricalEstimator_apply {d n : ℕ} (x : Fin n → Fin d) (i : Fin d) :
    empiricalEstimator x i = (symbolCount i x : ℝ) / (n : ℝ) := by rfl

/-- For `n > 0`, `empiricalEstimator x ∈ Convex.probSimplex (Fin d)`. -/
lemma empiricalEstimator_mem_probSimplex {d n : ℕ} (hn : 0 < n) (x : Fin n → Fin d) :
    empiricalEstimator x ∈ probSimplex (Fin d) := by
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp only [empiricalEstimator_apply, ← Finset.sum_div]
  have hsum : (∑ i : Fin d, (symbolCount i x : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_symbolCount_univ x
  rw [hsum, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- For `n > 0`, `empiricalEstimator` is unbiased:
`iidExpect π (fun x ↦ empiricalEstimator x i) = π i`. -/
theorem iidExpect_empiricalEstimator {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) (i : Fin d) :
    iidExpect π (fun x : Fin n → Fin d ↦ empiricalEstimator x i) = π i := by
  simp only [empiricalEstimator_apply, div_eq_mul_inv]
  rw [iidExpect_mul_const, iidExpect_symbolCount hπ, mul_comm (n : ℝ) (π i), mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_one]

/-- Orthogonality of the empirical error `π - empiricalEstimator x` to any fixed vector `v`. -/
theorem iidExpect_sub_empiricalEstimator_mul_const {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    iidExpect π
      (fun x : Fin n → Fin d ↦ ∑ i : Fin d, (π i - empiricalEstimator x i) * v i) = 0 := by
  rw [iidExpect_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [iidExpect_mul_const, iidExpect_sub, iidExpect_const hπ,
    iidExpect_empiricalEstimator hn hπ, sub_self, zero_mul]

/-- For `π ∈ probSimplex (Fin d)` and `n > 0`, the squared $\ell_2$ risk of the empirical
estimator equals `(1 - ‖π‖ ^ 2) / n`. -/
theorem estimatorL2Risk_empiricalEstimator {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    estimatorL2Risk (n := n) π empiricalEstimator = (1 - ‖π‖ ^ 2) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [estimatorL2Risk_def]
  simp only [dist_sq_eq_sum_sq_sub]
  rw [iidExpect_sum]
  have hcoord : ∀ i : Fin d,
      iidExpect π (fun x : Fin n → Fin d ↦ (π i - empiricalEstimator x i) ^ 2) =
        (π i - π i ^ 2) / (n : ℝ) := by
    intro i
    have hpoint : (fun x : Fin n → Fin d ↦ (π i - empiricalEstimator x i) ^ 2) =
        fun x ↦ ((symbolCount i x : ℝ) - (n : ℝ) * π i) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      ext x; simp only [empiricalEstimator_apply]; field_simp; ring
    rw [hpoint, iidExpect_mul_const, iidExpect_sq_symbolCount_sub hπ]; field_simp
  simp_rw [hcoord, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_eq_one_of_mem_probSimplex hπ, norm_sq_eq_sum_sq]

/-- Cauchy–Schwarz lower bound on the simplex: for `0 < d` and `π ∈ probSimplex (Fin d)`,
`(d : ℝ)⁻¹ ≤ ‖π‖ ^ 2`. -/
lemma inv_le_norm_sq_of_mem_probSimplex {d : ℕ} (hd : 0 < d)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    (d : ℝ)⁻¹ ≤ ‖π‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ π i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_eq_one_of_mem_probSimplex hπ, ← norm_sq_eq_sum_sq] at hcs
  rw [inv_eq_one_div, div_le_iff₀' hd_pos]
  linarith

/-- Exact barycenter norm identity `‖simplexBarycenter (Fin d)‖ ^ 2 = (d : ℝ)⁻¹`. -/
private lemma norm_sq_simplexBarycenter_eq_inv (d : ℕ) :
    ‖simplexBarycenter (Fin d)‖ ^ 2 = (d : ℝ)⁻¹ := by
  rw [norm_sq_eq_sum_sq]
  simp only [simplexBarycenter_apply, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; field_simp

/-- Exact worst-case squared $\ell_2$-risk of `empiricalEstimator` over `probSimplex (Fin d)`
when `0 < d` and `0 < n`:
`worstCaseL2Risk (probSimplex (Fin d)) empiricalEstimator = (1 - d⁻¹) / n`. -/
theorem worstCaseL2Risk_probSimplex_empiricalEstimator {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d)) empiricalEstimator =
      (1 - (d : ℝ)⁻¹) / (n : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine le_antisymm ?_ ?_
  · rw [worstCaseL2Risk_le_iff Set.Subset.rfl
      ⟨simplexBarycenter (Fin d), simplexBarycenter_mem_probSimplex⟩]
    intro π hπ
    rw [estimatorL2Risk_empiricalEstimator hn hπ]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (inv_le_norm_sq_of_mem_probSimplex hd hπ) 1) (Nat.cast_nonneg n)
  · have hbar := estimatorL2Risk_le_worstCaseL2Risk (n := n) (S := probSimplex (Fin d))
      Set.Subset.rfl simplexBarycenter_mem_probSimplex empiricalEstimator
    rwa [estimatorL2Risk_empiricalEstimator hn simplexBarycenter_mem_probSimplex,
      norm_sq_simplexBarycenter_eq_inv] at hbar

/-- Exact worst-case squared $\ell_2$-risk of `empiricalEstimator` over `probSimplexInt (Fin d)`
when `0 < d` and `0 < n`: `worstCaseL2Risk (probSimplexInt (Fin d)) empiricalEstimator =`
`(1 - d⁻¹) / n`. -/
theorem worstCaseL2Risk_probSimplexInt_empiricalEstimator {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    worstCaseL2Risk (n := n) (probSimplexInt (Fin d)) empiricalEstimator =
      (1 - (d : ℝ)⁻¹) / (n : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine le_antisymm ?_ ?_
  · rw [worstCaseL2Risk_le_iff (probSimplexInt_subset_probSimplex (Fin d))
      ⟨simplexBarycenter (Fin d), simplexBarycenter_mem_probSimplexInt⟩]
    intro π hπ
    have hπp := probSimplexInt_subset_probSimplex (Fin d) hπ
    rw [estimatorL2Risk_empiricalEstimator hn hπp]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (inv_le_norm_sq_of_mem_probSimplex hd hπp) 1) (Nat.cast_nonneg n)
  · have hbar := estimatorL2Risk_le_worstCaseL2Risk (n := n) (S := probSimplexInt (Fin d))
      (probSimplexInt_subset_probSimplex (Fin d)) simplexBarycenter_mem_probSimplexInt
      empiricalEstimator
    rwa [estimatorL2Risk_empiricalEstimator hn simplexBarycenter_mem_probSimplex,
      norm_sq_simplexBarycenter_eq_inv] at hbar

/-- For any nonempty `S ⊆ probSimplex (Fin d)` and `n > 0`,
`worstCaseL2Risk S empiricalEstimator ≤ 1 / n`. -/
theorem worstCaseL2Risk_empiricalEstimator_le {d n : ℕ} (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ probSimplex (Fin d)) (hne : S.Nonempty) :
    worstCaseL2Risk (n := n) S empiricalEstimator ≤ 1 / (n : ℝ) := by
  rw [worstCaseL2Risk_le_iff hS hne]
  intro π hπS
  rw [estimatorL2Risk_empiricalEstimator hn (hS hπS)]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (sq_nonneg ‖π‖)) (Nat.cast_nonneg n)

/-- For `S ⊆ probSimplex (Fin d)`, `minimaxL2Risk S ≤ worstCaseL2Risk S empiricalEstimator`. -/
theorem minimaxL2Risk_le_empiricalEstimator {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ probSimplex (Fin d)) :
    minimaxL2Risk (n := n) S ≤ worstCaseL2Risk (n := n) S empiricalEstimator :=
  minimaxL2Risk_le_worstCaseL2Risk hS (empiricalEstimator (n := n))

/-- Theorem II.1 (eq. (4)) on the open simplex:
`minimaxL2Risk (probSimplexInt (Fin d)) ≤ (1 - (d : ℝ)⁻¹) / n`. -/
theorem minimaxL2Risk_probSimplexInt_le_empiricalEstimator {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    minimaxL2Risk (n := n) (probSimplexInt (Fin d)) ≤ (1 - (d : ℝ)⁻¹) / (n : ℝ) :=
  (minimaxL2Risk_le_empiricalEstimator (probSimplexInt_subset_probSimplex (Fin d))).trans_eq
    (worstCaseL2Risk_probSimplexInt_empiricalEstimator hd hn)

/-- Strict Cauchy–Schwarz lower bound on the simplex: for `0 < d`, `π ∈ probSimplex (Fin d)`,
and `π ≠ simplexBarycenter (Fin d)`, `(d : ℝ)⁻¹ < ‖π‖ ^ 2`. -/
theorem norm_sq_gt_inv_of_ne_simplexBarycenter {d : ℕ} (hd : 0 < d)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d))
    (hne : π ≠ simplexBarycenter (Fin d)) :
    (d : ℝ)⁻¹ < ‖π‖ ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdist_sq : dist π (simplexBarycenter (Fin d)) ^ 2 = ‖π‖ ^ 2 - (d : ℝ)⁻¹ := by
    rw [dist_sq_eq_sum_sq_sub, norm_sq_eq_sum_sq]
    have hterm : ∀ i : Fin d,
        (π i - simplexBarycenter (Fin d) i) ^ 2 =
          π i ^ 2 - 2 * (d : ℝ)⁻¹ * π i + ((d : ℝ)⁻¹) ^ 2 := fun i ↦ by
      rw [simplexBarycenter_apply, Fintype.card_fin]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eq_one_of_mem_probSimplex hπ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hd_ne]; ring
  have hpos : 0 < dist π (simplexBarycenter (Fin d)) ^ 2 :=
    pow_pos (dist_pos.mpr hne) 2
  linarith

/-- For any non-uniform `π ∈ probSimplex (Fin d)` with `0 < d` and `0 < n`, the pointwise squared
$\ell_2$ risk of `empiricalEstimator` at `π` is strictly smaller than its worst-case risk over
`probSimplexInt (Fin d)`. -/
theorem estimatorL2Risk_empiricalEstimator_lt_worstCaseL2Risk_of_ne_simplexBarycenter
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (hne : π ≠ simplexBarycenter (Fin d)) :
    estimatorL2Risk (n := n) π empiricalEstimator <
      worstCaseL2Risk (n := n) (probSimplexInt (Fin d)) empiricalEstimator := by
  rw [estimatorL2Risk_empiricalEstimator hn hπ,
    worstCaseL2Risk_probSimplexInt_empiricalEstimator hd hn]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_left (norm_sq_gt_inv_of_ne_simplexBarycenter hd hπ hne) 1) (Nat.cast_pos.mpr hn)

/-- Concrete open-simplex counterexample showing that the pointwise empirical risk
`(1 - ‖π‖ ^ 2) / n` is strictly smaller than the worst-case empirical risk `(1 - d⁻¹) / n`
for non-uniform `π ∈ probSimplexInt (Fin 2)`. -/
theorem exists_counterexample_thm_kamath_ub_pointwise_eq_worstCase :
    ∃ π : EuclideanSpace ℝ (Fin 2), π ∈ probSimplexInt (Fin 2) ∧
      estimatorL2Risk (n := 1) π empiricalEstimator <
        worstCaseL2Risk (n := 1) (probSimplexInt (Fin 2)) empiricalEstimator := by
  let π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), 3 / 4]
  have hπ : π ∈ probSimplexInt (Fin 2) := by
    rw [mem_probSimplexInt_iff, mem_probSimplex_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [π], ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [π]⟩
    simp [π, Fin.sum_univ_two]; norm_num
  have hne : π ≠ simplexBarycenter (Fin 2) := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [π, simplexBarycenter_apply] at h0
  exact ⟨π, hπ, estimatorL2Risk_empiricalEstimator_lt_worstCaseL2Risk_of_ne_simplexBarycenter
    (by norm_num) (by norm_num) (probSimplexInt_subset_probSimplex (Fin 2) hπ) hne⟩

/-- Add-$\sqrt{n}/d$ equalizer estimator of the Section II-B Remark (`main.tex:87`, after
Kamath et al. (2015, Theorem 3)):
$\hat\pi^{\mathrm{add}-\sqrt{n}/d}_i(x) = \frac{N_i(x) + \sqrt{n}/d}{n + \sqrt{n}}$. -/
noncomputable def addSqrtNDivDEstimator {d n : ℕ} (x : Fin n → Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    (fun i : Fin d ↦ ((symbolCount i x : ℝ) + √(n : ℝ) / (d : ℝ)) / ((n : ℝ) + √(n : ℝ)))

/-- Unfolding formula for `addSqrtNDivDEstimator`. -/
lemma addSqrtNDivDEstimator_def {d n : ℕ} (x : Fin n → Fin d) :
    addSqrtNDivDEstimator x = WithLp.toLp 2
      (fun i : Fin d ↦
        ((symbolCount i x : ℝ) + √(n : ℝ) / (d : ℝ)) / ((n : ℝ) + √(n : ℝ))) := by rfl

/-- Coordinate evaluation of `addSqrtNDivDEstimator`. -/
@[simp, grind =]
lemma addSqrtNDivDEstimator_apply {d n : ℕ} (x : Fin n → Fin d) (i : Fin d) :
    addSqrtNDivDEstimator x i =
      ((symbolCount i x : ℝ) + √(n : ℝ) / (d : ℝ)) / ((n : ℝ) + √(n : ℝ)) := by rfl

/-- For `0 < d` and `0 < n`, `addSqrtNDivDEstimator x ∈ probSimplexInt (Fin d)`. -/
lemma addSqrtNDivDEstimator_mem_probSimplexInt {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (x : Fin n → Fin d) : addSqrtNDivDEstimator x ∈ probSimplexInt (Fin d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) + √(n : ℝ) := by positivity
  have hpos : ∀ i : Fin d, 0 < addSqrtNDivDEstimator x i := fun i ↦ by
    rw [addSqrtNDivDEstimator_apply]; positivity
  refine mem_probSimplexInt_iff.mpr ⟨mem_probSimplex_iff.mpr ⟨fun i ↦ (hpos i).le, ?_⟩, hpos⟩
  simp only [addSqrtNDivDEstimator_apply, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ i : Fin d, (symbolCount i x : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_symbolCount_univ x
  rw [hsum, mul_div_cancel_left₀ _ hd_pos.ne', div_self hden.ne']

/-- Exact constant squared $\ell_2$-risk of the add-$\sqrt{n}/d$ estimator (Section II-B Remark,
`main.tex:87`): for `0 < d`, `0 < n`, and every `π ∈ probSimplex (Fin d)`,
`estimatorL2Risk π addSqrtNDivDEstimator = (1 - (d : ℝ)⁻¹) / (√n + 1) ^ 2`. -/
theorem estimatorL2Risk_addSqrtNDivDEstimator {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    estimatorL2Risk (n := n) π addSqrtNDivDEstimator =
      (1 - (d : ℝ)⁻¹) / (√(n : ℝ) + 1) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hnsqrt : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set α : ℝ := √(n : ℝ) / (√(n : ℝ) + 1)
  have h1α : 1 - α = 1 / (√(n : ℝ) + 1) := by
    dsimp [α]; field_simp [show √(n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hexpr : ∀ x : Fin n → Fin d,
      addSqrtNDivDEstimator x = α • empiricalEstimator x + (1 - α) • simplexBarycenter (Fin d) := by
    intro x; ext i
    simp only [addSqrtNDivDEstimator_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      empiricalEstimator_apply, simplexBarycenter_apply, Fintype.card_fin]
    have hden_eq : (n : ℝ) + √(n : ℝ) = √(n : ℝ) * (√(n : ℝ) + 1) := by
      rw [mul_add, mul_one, ← sq, hnsqrt]
    rw [hden_eq, h1α]
    dsimp [α]
    have hsne : √(n : ℝ) ≠ 0 := hsqrt_pos.ne'
    have h1sne : √(n : ℝ) + 1 ≠ 0 := by positivity
    have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hsne, h1sne, hnne, hdne]
    rw [← hnsqrt, Real.sqrt_sq hsqrt_pos.le]; ring
  have hdecomp : estimatorL2Risk (n := n) π addSqrtNDivDEstimator =
      α ^ 2 * estimatorL2Risk (n := n) π empiricalEstimator +
        (1 - α) ^ 2 * dist π (simplexBarycenter (Fin d)) ^ 2 := by
    rw [estimatorL2Risk_def, estimatorL2Risk_def]
    have hpoint : (fun x : Fin n → Fin d ↦ dist π (addSqrtNDivDEstimator x) ^ 2) =
        fun x ↦ α ^ 2 * dist π (empiricalEstimator x) ^ 2 +
          2 * α * (1 - α) *
            (∑ i : Fin d, (π i - empiricalEstimator x i) * (π - simplexBarycenter (Fin d)) i) +
          (1 - α) ^ 2 * dist π (simplexBarycenter (Fin d)) ^ 2 := by
      ext x
      rw [hexpr x]
      simp only [dist_sq_eq_sum_sq_sub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.sub_apply]
      have h1 : ∀ i : Fin d,
          (π i - (α * empiricalEstimator x i + (1 - α) * simplexBarycenter (Fin d) i)) ^ 2 =
            α ^ 2 * (π i - empiricalEstimator x i) ^ 2 +
              (2 * α * (1 - α) *
                ((π i - empiricalEstimator x i) * (π i - simplexBarycenter (Fin d) i)) +
                (1 - α) ^ 2 * (π i - simplexBarycenter (Fin d) i) ^ 2) := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hpoint, iidExpect_add, iidExpect_add, iidExpect_const_mul, iidExpect_const_mul,
      iidExpect_sub_empiricalEstimator_mul_const hn hπ (π - simplexBarycenter (Fin d)),
      iidExpect_const hπ]
    ring
  have hdist_bar : dist π (simplexBarycenter (Fin d)) ^ 2 = ‖π‖ ^ 2 - (d : ℝ)⁻¹ := by
    rw [dist_sq_eq_sum_sq_sub, norm_sq_eq_sum_sq]
    have hterm : ∀ i : Fin d,
        (π i - simplexBarycenter (Fin d) i) ^ 2 =
          π i ^ 2 - 2 * (d : ℝ)⁻¹ * π i + ((d : ℝ)⁻¹) ^ 2 := fun i ↦ by
      rw [simplexBarycenter_apply, Fintype.card_fin]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eq_one_of_mem_probSimplex hπ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hdne]; ring
  rw [hdecomp, estimatorL2Risk_empiricalEstimator hn hπ, hdist_bar, h1α]
  dsimp [α]
  rw [div_pow, div_pow, hnsqrt]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1s0 : √(n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, h1s0]; ring

/-- Exact worst-case squared $\ell_2$-risk of `addSqrtNDivDEstimator` over `probSimplex (Fin d)`:
`(1 - d⁻¹) / (√n + 1) ^ 2`. -/
theorem worstCaseL2Risk_probSimplex_addSqrtNDivDEstimator {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d)) addSqrtNDivDEstimator =
      (1 - (d : ℝ)⁻¹) / (√(n : ℝ) + 1) ^ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hconst : ∀ π ∈ probSimplex (Fin d),
      estimatorL2Risk (n := n) π addSqrtNDivDEstimator =
        (1 - (d : ℝ)⁻¹) / (√(n : ℝ) + 1) ^ 2 :=
    fun _ hπ ↦ estimatorL2Risk_addSqrtNDivDEstimator hd hn hπ
  refine le_antisymm ?_ ?_
  · rw [worstCaseL2Risk_le_iff Set.Subset.rfl
      ⟨simplexBarycenter (Fin d), simplexBarycenter_mem_probSimplex⟩]
    exact fun π hπ ↦ (hconst π hπ).le
  · have hbar := estimatorL2Risk_le_worstCaseL2Risk (n := n) (S := probSimplex (Fin d))
      Set.Subset.rfl simplexBarycenter_mem_probSimplex addSqrtNDivDEstimator
    rwa [hconst _ simplexBarycenter_mem_probSimplex] at hbar

/-- Exact worst-case squared $\ell_2$-risk of `addSqrtNDivDEstimator` over `probSimplexInt (Fin d)`:
`(1 - d⁻¹) / (√n + 1) ^ 2`. -/
theorem worstCaseL2Risk_probSimplexInt_addSqrtNDivDEstimator {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    worstCaseL2Risk (n := n) (probSimplexInt (Fin d)) addSqrtNDivDEstimator =
      (1 - (d : ℝ)⁻¹) / (√(n : ℝ) + 1) ^ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine le_antisymm ?_ ?_
  · rw [worstCaseL2Risk_le_iff (probSimplexInt_subset_probSimplex (Fin d))
      ⟨simplexBarycenter (Fin d), simplexBarycenter_mem_probSimplexInt⟩]
    intro π hπ
    exact (estimatorL2Risk_addSqrtNDivDEstimator hd hn
      (probSimplexInt_subset_probSimplex (Fin d) hπ)).le
  · have hbar := estimatorL2Risk_le_worstCaseL2Risk (n := n) (S := probSimplexInt (Fin d))
      (probSimplexInt_subset_probSimplex (Fin d)) simplexBarycenter_mem_probSimplexInt
      addSqrtNDivDEstimator
    rwa [estimatorL2Risk_addSqrtNDivDEstimator hd hn simplexBarycenter_mem_probSimplex] at hbar

/-- For `d ≥ 2` and `n > 0`, `addSqrtNDivDEstimator` has strictly smaller worst-case squared
$\ell_2$-risk than `empiricalEstimator` (`(1 - d⁻¹) / (√n + 1)^2 < (1 - d⁻¹) / n`, Section II-B
Remark, `main.tex:87`). -/
theorem worstCaseL2Risk_probSimplex_addSqrtNDivDEstimator_lt_empiricalEstimator {d n : ℕ}
    (hd : 2 ≤ d) (hn : 0 < n) :
    worstCaseL2Risk (n := n) (probSimplex (Fin d)) addSqrtNDivDEstimator <
      worstCaseL2Risk (n := n) (probSimplex (Fin d)) empiricalEstimator := by
  have hd_pos : 0 < d := by omega
  rw [worstCaseL2Risk_probSimplex_addSqrtNDivDEstimator hd_pos hn,
    worstCaseL2Risk_probSimplex_empiricalEstimator hd_pos hn]
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hnum : 0 < 1 - (d : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hd_gt1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine div_lt_div_of_pos_left hnum hn_pos ?_
  nlinarith [Real.sq_sqrt hn_pos.le]

end EmpiricalEstimator

/-! ### 2. Frequency-Restricted Loss $Q_l$, Risk $R_l$, and Oracle Decomposition -/

section FrequencyRestrictedLoss

/-- Squared $\ell_2$ loss $Q_l(\pi, \hat\pi)(x) = \sum_{i \in S_l(x)} (\pi_i - \hat\pi_i)^2$
restricted to `freqSet l x`. -/
def freqLoss {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  ∑ i ∈ freqSet l x, (π i - πhat x i) ^ 2

/-- Unfolding formula for `freqLoss`. -/
lemma freqLoss_def {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    freqLoss l π πhat x = ∑ i ∈ freqSet l x, (π i - πhat x i) ^ 2 := by rfl

/-- Expected frequency-restricted risk $R_l(\pi, \hat\pi) = \mathbb{E}_\pi[Q_l(\pi, \hat\pi)]$. -/
def freqRisk {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  iidExpect π (freqLoss l π πhat)

/-- Unfolding formula for `freqRisk`. -/
lemma freqRisk_def {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    freqRisk l π πhat = iidExpect π (freqLoss l π πhat) := by rfl

/-- Samplewise frequency decomposition `dist π (πhat x) ^ 2 = ∑ l ∈ range (n + 1), freqLoss ...`. -/
theorem dist_sq_eq_sum_freqLoss {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    dist π (πhat x) ^ 2 = ∑ l ∈ Finset.range (n + 1), freqLoss l π πhat x := by
  simp only [dist_sq_eq_sum_sq_sub, freqLoss_def]
  exact (sum_freqSet_range x (fun i ↦ (π i - πhat x i) ^ 2)).symm

/-- Expected frequency decomposition
`estimatorL2Risk π πhat = ∑ l ∈ range (n + 1), freqRisk l π πhat`. -/
theorem estimatorL2Risk_eq_sum_freqRisk {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    estimatorL2Risk π πhat = ∑ l ∈ Finset.range (n + 1), freqRisk l π πhat := by
  simp_rw [estimatorL2Risk_def, dist_sq_eq_sum_freqLoss, iidExpect_sum, freqRisk_def]

/-- Frequency-restricted squared loss $Q_l(\pi, \hat\pi_l)(x) = \sum_{i \in S_l(x)}
(\pi_i - \hat\pi_l)^2$ of a constant value $\hat\pi_l$ on $S_l(x)$. -/
def naturalFreqLoss {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (πhatl : ℝ)
    (x : Fin n → Fin d) : ℝ :=
  ∑ i ∈ freqSet l x, (π i - πhatl) ^ 2

/-- Unfolding formula for `naturalFreqLoss`. -/
lemma naturalFreqLoss_def {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (πhatl : ℝ)
    (x : Fin n → Fin d) :
    naturalFreqLoss l π πhatl x = ∑ i ∈ freqSet l x, (π i - πhatl) ^ 2 := by rfl

/-- Total probability mass $M_l(x) = \sum_{i \in S_l(x)} \pi_i$ on `freqSet l x`. -/
def freqTotalMass {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  ∑ i ∈ freqSet l x, π i

/-- Unfolding formula for `freqTotalMass`. -/
lemma freqTotalMass_def {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    freqTotalMass l π x = ∑ i ∈ freqSet l x, π i := by rfl

/-- `freqTotalMass l π x = subsetMass π (freqSet l x)`. -/
lemma freqTotalMass_eq_subsetMass {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) : freqTotalMass l π x = subsetMass π (freqSet l x) := by
  rw [freqTotalMass_def, subsetMass_def]

/-- Indicator-sum representation $M_l(x) = \sum_{i=1}^d \pi_i\,\mathbf{1}_{N_i(x) = l}$. -/
lemma freqTotalMass_eq_sum_ite {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) :
    freqTotalMass l π x = ∑ i : Fin d, π i * if symbolCount i x = l then (1 : ℝ) else 0 := by
  rw [freqTotalMass_def, freqSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : symbolCount i x = l <;> simp [h]

/-- Indicator-sum representation $\phi_m(x) = \sum_{i=1}^d \mathbf{1}_{N_i(x) = m}$. -/
lemma profileCount_cast_eq_sum_ite {d n : ℕ} (m : ℕ) (x : Fin n → Fin d) :
    (profileCount m x : ℝ) = ∑ i : Fin d, if symbolCount i x = m then (1 : ℝ) else 0 := by
  rw [profileCount_def, freqSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : symbolCount i x = m <;> simp [h]

/-- For `π ∈ probSimplex (Fin d)`, `0 ≤ freqTotalMass l π x`. -/
lemma freqTotalMass_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    0 ≤ freqTotalMass l π x := by
  rw [freqTotalMass_eq_subsetMass]
  exact subsetMass_nonneg hπ (freqSet l x)

/-- For `π ∈ probSimplex (Fin d)`, `freqTotalMass l π x ≤ 1`. -/
lemma freqTotalMass_le_one {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    freqTotalMass l π x ≤ 1 := by
  rw [freqTotalMass_eq_subsetMass]
  exact subsetMass_le_one hπ (freqSet l x)

/-- For `π ∈ probSimplex (Fin d)`, `0 ≤ iidExpect π (freqTotalMass l π)`. -/
lemma iidExpect_freqTotalMass_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (l : ℕ) :
    0 ≤ iidExpect π (freqTotalMass (n := n) l π) :=
  iidExpect_nonneg hπ (freqTotalMass_nonneg hπ l)

/-- For `π ∈ probSimplex (Fin d)`, `iidExpect π (freqTotalMass l π) ≤ 1`. -/
lemma iidExpect_freqTotalMass_le_one {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (l : ℕ) :
    iidExpect π (freqTotalMass (n := n) l π) ≤ 1 := by
  calc
    iidExpect π (freqTotalMass (n := n) l π)
      ≤ iidExpect (n := n) π (fun _ ↦ 1) := iidExpect_mono hπ (freqTotalMass_le_one hπ l)
    _ = 1 := iidExpect_const hπ 1

/-- Oracle natural probability mass $\pi_l^{(\mathrm{or})}(x) = M_l(x) / \phi_l(x)$. -/
noncomputable def oracleFreqMass {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) : ℝ :=
  freqTotalMass l π x / (profileCount l x : ℝ)

/-- Unfolding formula for `oracleFreqMass`. -/
lemma oracleFreqMass_def {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    oracleFreqMass l π x = freqTotalMass l π x / (profileCount l x : ℝ) := by rfl

/-- When `0 < profileCount l x`, `profileCount l x * oracleFreqMass l π x = freqTotalMass l π x`.
-/
lemma mul_oracleFreqMass {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφ : 0 < profileCount l x) :
    (profileCount l x : ℝ) * oracleFreqMass l π x = freqTotalMass l π x :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hφ.ne')

/-- Unavoidable oracle error $\sum_{i \in S_l(x)} (\pi_i - \pi_l^{(\mathrm{or})}(x))^2$. -/
noncomputable def oracleFreqError {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) : ℝ :=
  ∑ i ∈ freqSet l x, (π i - oracleFreqMass l π x) ^ 2

/-- Unfolding formula for `oracleFreqError`. -/
lemma oracleFreqError_def {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    oracleFreqError l π x = ∑ i ∈ freqSet l x, (π i - oracleFreqMass l π x) ^ 2 := by rfl

/-- Bias–variance decomposition around the finite-set mean. -/
lemma sum_sq_sub_eq_sum_sq_sub_mean_add {d : ℕ} (S : Finset (Fin d))
    (π : EuclideanSpace ℝ (Fin d)) (c : ℝ) (hS : 0 < S.card) :
    ∑ i ∈ S, (π i - c) ^ 2 =
      (∑ i ∈ S, (π i - (∑ j ∈ S, π j) / (S.card : ℝ)) ^ 2) +
        (S.card : ℝ) * ((∑ j ∈ S, π j) / (S.card : ℝ) - c) ^ 2 := by
  set μ : ℝ := (∑ j ∈ S, π j) / (S.card : ℝ)
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hsum_zero : ∑ i ∈ S, (π i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard, sub_self]
  have hpoint : ∀ i : Fin d,
      (π i - c) ^ 2 = (π i - μ) ^ 2 + (2 * (μ - c) * (π i - μ) + (μ - c) ^ 2) :=
    fun _ ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul]

/-- Oracle–estimator decomposition when `0 < profileCount l x`:
`naturalFreqLoss l π πhatl x =`
`oracleFreqError l π x + profileCount l x * (oracleFreqMass l π x - πhatl) ^ 2`. -/
theorem naturalFreqLoss_eq_oracle_add_estimator {d n : ℕ} (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatl : ℝ) (x : Fin n → Fin d)
    (hφ : 0 < profileCount l x) :
    naturalFreqLoss l π πhatl x =
      oracleFreqError l π x + (profileCount l x : ℝ) * (oracleFreqMass l π x - πhatl) ^ 2 := by
  rw [naturalFreqLoss_def, oracleFreqError_def, oracleFreqMass_def, freqTotalMass_def,
    profileCount_def]
  exact sum_sq_sub_eq_sum_sq_sub_mean_add
    (freqSet l x) π πhatl (by simpa [profileCount_def] using hφ)

/-- Oracle–estimator total-mass decomposition when `0 < profileCount l x`:
`naturalFreqLoss l π πhatl x = oracleFreqError l π x +`
`(freqTotalMass l π x - profileCount l x * πhatl) ^ 2 / profileCount l x`. -/
theorem naturalFreqLoss_eq_oracle_add_totalMass_sq {d n : ℕ} (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatl : ℝ) (x : Fin n → Fin d)
    (hφ : 0 < profileCount l x) :
    naturalFreqLoss l π πhatl x =
      oracleFreqError l π x +
        (freqTotalMass l π x - (profileCount l x : ℝ) * πhatl) ^ 2 / (profileCount l x : ℝ) := by
  rw [naturalFreqLoss_eq_oracle_add_estimator l π πhatl x hφ]; congr 1
  have hcard : (profileCount l x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hφ.ne'
  rw [oracleFreqMass_def]; field_simp

/-- The oracle natural mass minimizes `naturalFreqLoss l π · x`. -/
theorem oracleFreqError_le_naturalFreqLoss {d n : ℕ} (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatl : ℝ) (x : Fin n → Fin d) (hφ : 0 < profileCount l x) :
    oracleFreqError l π x ≤ naturalFreqLoss l π πhatl x := by
  rw [naturalFreqLoss_eq_oracle_add_estimator l π πhatl x hφ]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end FrequencyRestrictedLoss

end Papers.arxiv_2601_08535

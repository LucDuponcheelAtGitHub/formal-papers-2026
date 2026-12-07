module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan
   Ding, Keqin Li, Kenli Li, "Relaxed Triangle Inequality for Kullback-Leibler Divergence
   Between Multivariate Gaussian Distributions", arXiv:2602.02577 (v2),
   https://arxiv.org/abs/2602.02577v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2602_02577.LambertAux

/-!
# Matrix and Eigenvalue Optimization Lemmas for Gaussian KL Supremum

This module formalizes Appendix A (`appendix/MaxMuFunWithRestriction.tex`, Lemmas A.1 and A.2)
and Appendix B.1 (`appendix/MaxSigmaFun.tex`, Lemma B.1) of `arXiv:2602.02577v2`:

1. **Weighted quadratic difference inequality** (Lemma A.2):
   for $\lambda_i > 0$, $\sum_{i=1}^n x_i^2 = \varepsilon_1$, and
   $\sum_{i=1}^n \lambda_i y_i^2 = \varepsilon_2$,
   $$\sum_{i=1}^n \lambda_i (y_i - x_i)^2 \le \left(\sqrt{\lambda_{\max} \varepsilon_1} +
     \sqrt{\varepsilon_2}\right)^2,$$
   together with complete equality characterizations across all three regimes $\varepsilon_1 = 0$,
   $\varepsilon_2 = 0$, and $\varepsilon_1, \varepsilon_2 > 0$.
2. **Spectral trace-log-determinant identity and eigenvalue enclosures**:
   for positive-definite $\Sigma \in \mathbb{S}^n_{++}$ satisfying
   $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$ ($y \ge 0$), the identity
   $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = \sum_{i=1}^n f(\lambda_i)$, componentwise bounds
   $f(\lambda_i) \le 1 + y$ and $w_1(y) \le \lambda_i \le w_2(y)$, and the rank-one spike
   characterization when $\lambda_{i_0} = w_2(y)$.
3. **Quadratic-form maximization under trace-log-determinant constraint**
   (Lemma A.1):
   $$(\mu_2 - \mu_1)^\top \Sigma (\mu_2 - \mu_1) \le
     \left(\sqrt{w_2(y)\varepsilon_1} + \sqrt{\varepsilon_2}\right)^2$$
   under $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$, $\mu_1^\top \mu_1 = \varepsilon_1$, and
   $\mu_2^\top \Sigma \mu_2 = \varepsilon_2$, together with rank-one spike attainment and converse
   equality necessity for $\varepsilon_1, \varepsilon_2, y > 0$.
4. **Trace-log-determinant product maximization** (Lemma B.1):
   $$-\log(\det(\Sigma_2^{-1})\det\Sigma_1) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1) - n \le F(x, y)$$
   under $-\log\det\Sigma_1 + \mathrm{Tr}(\Sigma_1) = n + x$ and
   $-\log\det(\Sigma_2^{-1}) + \mathrm{Tr}(\Sigma_2^{-1}) = n + y$, together with the simultaneous
   rank-one spike equality characterization for $x, y > 0$ and the single-zero boundary
   counterexample at $x = 0, y > 0$.

## Main declarations

* `Papers.arxiv_2602_02577.maxEigenval`,
  `Papers.arxiv_2602_02577.weighted_sq_sub_sum_le`,
  `Papers.arxiv_2602_02577.weighted_sq_sub_sum_eq_of_eps1_zero`,
  `Papers.arxiv_2602_02577.weighted_sq_sub_sum_eq_iff_of_eps2_zero`,
  `Papers.arxiv_2602_02577.weighted_sq_sub_sum_eq_iff_of_pos`.
* `Papers.arxiv_2602_02577.neg_log_det_add_trace_eq_sum_klAuxFun`,
  `Papers.arxiv_2602_02577.klAuxFun_eigenvalues_le`,
  `Papers.arxiv_2602_02577.eigenvalues_le_w2`,
  `Papers.arxiv_2602_02577.w1_le_eigenvalues`,
  `Papers.arxiv_2602_02577.eigenvalues_eq_one_of_eigenvalues_eq_w2`.
* `Papers.arxiv_2602_02577.spikeDiag`,
  `Papers.arxiv_2602_02577.quadForm_sub_le_of_trace_log_det`,
  `Papers.arxiv_2602_02577.quadForm_sub_eq_of_spikeDiag`,
  `Papers.arxiv_2602_02577.quadForm_sub_eq_iff_of_pos`.
* `Papers.arxiv_2602_02577.neg_log_det_add_trace_mul_sub_le_auxF`,
  `Papers.arxiv_2602_02577.neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos`,
  `Papers.arxiv_2602_02577.counterexample_lem_MaxSigmaFun_zero_x`.

## Source correspondence

* `appendix/MaxMuFunWithRestriction.tex`:
  - Lemma A.1 (`\label{lem_MaxMuFun}`, lines 3–33, 173–260):
    `quadForm_sub_le_of_trace_log_det`, `quadForm_sub_eq_of_spikeDiag`,
    `quadForm_sub_eq_iff_of_pos`.
  - Lemma A.2 (`\label{lem_KernelXYInequality}`, lines 39–171):
    `weighted_sq_sub_sum_le`, `weighted_sq_sub_sum_eq_of_eps1_zero`,
    `weighted_sq_sub_sum_eq_iff_of_eps2_zero`, `weighted_sq_sub_sum_eq_iff_of_pos`.
  - `appendix/MaxMuFunWithRestriction.tex:191`:
    `eigenvalues_le_w2`, `maxEigenval_eigenvalues_le_w2`.
* `appendix/MaxSigmaFun.tex`:
  - Lemma B.1 (`\label{lem_MaxSigmaFun}`, lines 3–53):
    `neg_log_det_add_trace_mul_sub_le_auxF`,
    `neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos`,
    `counterexample_lem_MaxSigmaFun_zero_x`.

## Formalization Notes

* In Lemma B.1 (`\label{lem_MaxSigmaFun}`, `appendix/MaxSigmaFun.tex:3-23`), the inequality
  $-\log(|\Sigma_2^{-1}||\Sigma_1|) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1) - n \le F(x, y)$ holds for
  all $x, y \ge 0$, and the stated simultaneous rank-one spike equality characterization holds
  whenever $x > 0$ and $y > 0$ (`neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos`). On the
  single-zero boundary $x = 0, y > 0$ (or $x > 0, y = 0$), $w_2(0) = 1$ forces $\Sigma_1 = I_n$, so
  every positive-definite $\Sigma_2$ satisfying $-\log|\Sigma_2^{-1}| + \mathrm{Tr}(\Sigma_2^{-1})
  = n + y$ attains equality $F(0, y) = y$, including matrices $\Sigma_2$ with two or more non-unit
  eigenvalues (`counterexample_lem_MaxSigmaFun_zero_x`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix Real Set
open scoped ComplexOrder

namespace Papers.arxiv_2602_02577

/-! ### 1. Weighted quadratic difference inequality (Lemma A.2) -/

/-- The maximum $\lambda_{\max} = \max_{i \in U} \lambda_i$ of a family of real numbers indexed by a
nonempty finite type. -/
def maxEigenval {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty lam

/-- Definitional unfolding of `maxEigenval`. -/
theorem maxEigenval_def {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℝ) :
    maxEigenval lam = Finset.univ.sup' Finset.univ_nonempty lam := by rfl

/-- Every entry $\lambda_i$ is bounded above by `maxEigenval lam`. -/
theorem le_maxEigenval {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℝ) (i : n) :
    lam i ≤ maxEigenval lam :=
  Finset.le_sup' lam (Finset.mem_univ i)

/-- If every $\lambda_i \le c$, then `maxEigenval lam ≤ c`. -/
theorem maxEigenval_le {n : Type*} [Fintype n] [Nonempty n] {lam : n → ℝ} {c : ℝ}
    (h : ∀ i, lam i ≤ c) :
    maxEigenval lam ≤ c :=
  Finset.sup'_le Finset.univ_nonempty lam fun i _ ↦ h i

/-- There exists an index $i$ achieving `lam i = maxEigenval lam`. -/
theorem exists_eq_maxEigenval {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℝ) :
    ∃ i, lam i = maxEigenval lam := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  exact ⟨i, hi.symm⟩

/-- If every $\lambda_i > 0$, then `maxEigenval lam > 0`. -/
theorem maxEigenval_pos {n : Type*} [Fintype n] [Nonempty n] {lam : n → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    0 < maxEigenval lam := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact (hlam i).trans_le (le_maxEigenval lam i)

/-- Weighted square sum bound $\sum_i \lambda_i x_i^2 \le \lambda_{\max} \varepsilon_1$
(`appendix/MaxMuFunWithRestriction.tex:79`). -/
theorem sum_mul_sq_le_maxEigenval_mul {n : Type*} [Fintype n] [Nonempty n]
    {lam x : n → ℝ} {ε₁ : ℝ} (hx : ∑ i, x i ^ 2 = ε₁) :
    ∑ i, lam i * x i ^ 2 ≤ maxEigenval lam * ε₁ := by
  rw [← hx, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_maxEigenval lam i) (sq_nonneg _)

/-- Equality characterization for $\sum_i \lambda_i x_i^2 = \lambda_{\max} \varepsilon_1$
(`appendix/MaxMuFunWithRestriction.tex:83`). -/
theorem sum_mul_sq_eq_maxEigenval_mul_iff {n : Type*} [Fintype n] [Nonempty n]
    {lam x : n → ℝ} {ε₁ : ℝ} (hx : ∑ i, x i ^ 2 = ε₁) :
    ∑ i, lam i * x i ^ 2 = maxEigenval lam * ε₁ ↔
      ∀ i, lam i ≠ maxEigenval lam → x i = 0 := by
  have hdiff : maxEigenval lam * ε₁ - ∑ i, lam i * x i ^ 2 =
      ∑ i, (maxEigenval lam - lam i) * x i ^ 2 := by
    rw [← hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ (maxEigenval lam - lam i) * x i ^ 2 :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (le_maxEigenval lam i)) (sq_nonneg (x i))
  constructor
  · intro heq i hi
    have hsum0 : ∑ j, (maxEigenval lam - lam j) * x j ^ 2 = 0 := by linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with hlam0 | hx0
    · exact False.elim (hi (sub_eq_zero.mp hlam0).symm)
    · exact sq_eq_zero_iff.mp hx0
  · intro h
    have hsum0 : ∑ i, (maxEigenval lam - lam i) * x i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hlami : lam i = maxEigenval lam
      · simp [hlami]
      · simp [h i hlami]
    linarith

/-- **Lemma A.2 (`\label{lem_KernelXYInequality}`, `appendix/MaxMuFunWithRestriction.tex:53`)**:
when $\varepsilon_1 = 0$, $\sum_i \lambda_i (y_i - x_i)^2 = (\sqrt{\lambda_{\max} \varepsilon_1}
+ \sqrt{\varepsilon_2})^2$ holds for all admissible $x, y$ satisfying the constraints. -/
theorem weighted_sq_sub_sum_eq_of_eps1_zero {n : Type*} [Fintype n] [Nonempty n]
    {lam x y : n → ℝ} {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hx : ∑ i, x i ^ 2 = ε₁) (hy : ∑ i, lam i * y i ^ 2 = ε₂) (hε₁0 : ε₁ = 0) :
    ∑ i, lam i * (y i - x i) ^ 2 = (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 := by
  have hx0 : ∀ i, x i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp
      (hx.trans hε₁0) i (Finset.mem_univ i)
  have hsum : ∑ i, lam i * (y i - x i) ^ 2 = ε₂ := by
    rw [← hy]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hx0 i, sub_zero]
  rw [hsum, hε₁0, mul_zero, Real.sqrt_zero, zero_add, Real.sq_sqrt hε₂]

/-- **Lemma A.2 (`\label{lem_KernelXYInequality}`, `appendix/MaxMuFunWithRestriction.tex:54-57`)**:
when $\varepsilon_2 = 0$, equality holds in Lemma A.2 if and only if $x_i = 0$ for all $i$ with
$\lambda_i \ne \lambda_{\max}$. -/
theorem weighted_sq_sub_sum_eq_iff_of_eps2_zero {n : Type*} [Fintype n] [Nonempty n]
    {lam x y : n → ℝ} {ε₁ ε₂ : ℝ} (hlam : ∀ i, 0 < lam i) (hε₁ : 0 ≤ ε₁)
    (hx : ∑ i, x i ^ 2 = ε₁) (hy : ∑ i, lam i * y i ^ 2 = ε₂) (hε₂0 : ε₂ = 0) :
    ∑ i, lam i * (y i - x i) ^ 2 = (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 ↔
      ∀ i, lam i ≠ maxEigenval lam → x i = 0 := by
  have hy0 : ∀ i, y i = 0 := by
    intro i
    have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ lam j * y j ^ 2 :=
      fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg (y j))
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hy.trans hε₂0) i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (hlam i).ne')
  have hLHS : ∑ i, lam i * (y i - x i) ^ 2 = ∑ i, lam i * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hy0 i, zero_sub, neg_sq]
  have hM : 0 ≤ maxEigenval lam * ε₁ := mul_nonneg (maxEigenval_pos hlam).le hε₁
  rw [hLHS, hε₂0, Real.sqrt_zero, add_zero, Real.sq_sqrt hM]
  exact sum_mul_sq_eq_maxEigenval_mul_iff hx

/-- Exact three-square decomposition of
$(\sqrt{\lambda_{\max}\varepsilon_1} + \sqrt{\varepsilon_2})^2 - \sum_i \lambda_i (y_i - x_i)^2$
for $\varepsilon_1 > 0$ and $\varepsilon_2 > 0$. -/
private lemma weighted_sq_sub_sum_deficit_eq {n : Type*} [Fintype n] [Nonempty n]
    {lam x y : n → ℝ} {ε₁ ε₂ : ℝ} (hlam : ∀ i, 0 < lam i) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hx : ∑ i, x i ^ 2 = ε₁) (hy : ∑ i, lam i * y i ^ 2 = ε₂) :
    let M := maxEigenval lam
    let a := √(M * ε₁)
    let b := √ε₂
    let c := M * b / a
    (a + b) ^ 2 - ∑ i, lam i * (y i - x i) ^ 2 =
      ∑ i, ((M - lam i) * x i ^ 2 + c⁻¹ * ((M - lam i) * lam i * y i ^ 2) +
        c * (x i + c⁻¹ * lam i * y i) ^ 2) := by
  intro M a b c
  have hM : 0 < M := maxEigenval_pos hlam
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hM hε₁)
  have hb : 0 < b := Real.sqrt_pos.mpr hε₂
  have hc : 0 < c := div_pos (mul_pos hM hb) ha
  have ha_sq : a ^ 2 = M * ε₁ := Real.sq_sqrt (mul_pos hM hε₁).le
  have hb_sq : b ^ 2 = ε₂ := Real.sq_sqrt hε₂.le
  have hc_eps1 : c * ε₁ = a * b := by
    dsimp [c]
    have hε₁_eq : ε₁ = a ^ 2 / M := by rw [ha_sq, mul_div_cancel_left₀ _ hM.ne']
    rw [hε₁_eq]
    field_simp [ha.ne', hM.ne']
  have hcinv_eps2 : c⁻¹ * (M * ε₂) = a * b := by
    dsimp [c]
    rw [← hb_sq]
    field_simp [ha.ne', hb.ne', hM.ne']
  have hpoint : ∀ i,
      (M - lam i) * x i ^ 2 + c⁻¹ * ((M - lam i) * lam i * y i ^ 2) +
        c * (x i + c⁻¹ * lam i * y i) ^ 2 =
      M * x i ^ 2 + c * x i ^ 2 + c⁻¹ * (M * (lam i * y i ^ 2)) +
        lam i * y i ^ 2 - lam i * (y i - x i) ^ 2 := by
    intro i
    field_simp [hc.ne']
    ring
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hx, hy, hc_eps1, hcinv_eps2, ← ha_sq, ← hb_sq]
  ring

/-- **Lemma A.2 (`\label{lem_KernelXYInequality}`, `appendix/MaxMuFunWithRestriction.tex:39-52`)**:
for $\lambda_i > 0$, $\varepsilon_1, \varepsilon_2 \ge 0$, $\sum_{i=1}^n x_i^2 = \varepsilon_1$,
and $\sum_{i=1}^n \lambda_i y_i^2 = \varepsilon_2$,
$$\sum_{i=1}^n \lambda_i (y_i - x_i)^2 \le \left(\sqrt{\lambda_{\max} \varepsilon_1} +
  \sqrt{\varepsilon_2}\right)^2.$$ -/
theorem weighted_sq_sub_sum_le {n : Type*} [Fintype n] [Nonempty n]
    {lam x y : n → ℝ} {ε₁ ε₂ : ℝ} (hlam : ∀ i, 0 < lam i) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hx : ∑ i, x i ^ 2 = ε₁) (hy : ∑ i, lam i * y i ^ 2 = ε₂) :
    ∑ i, lam i * (y i - x i) ^ 2 ≤ (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 := by
  rcases eq_or_lt_of_le hε₁ with hε₁0 | hε₁_pos
  · exact (weighted_sq_sub_sum_eq_of_eps1_zero hε₂ hx hy hε₁0.symm).le
  · rcases eq_or_lt_of_le hε₂ with hε₂0 | hε₂_pos
    · have hy0 : ∀ i, y i = 0 := by
        intro i
        have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ lam j * y j ^ 2 :=
          fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg (y j))
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
          (hy.trans hε₂0.symm) i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (hlam i).ne')
      have hLHS : ∑ i, lam i * (y i - x i) ^ 2 = ∑ i, lam i * x i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hy0 i, zero_sub, neg_sq]
      rw [hLHS, ← hε₂0, Real.sqrt_zero, add_zero,
        Real.sq_sqrt (mul_nonneg (maxEigenval_pos hlam).le hε₁)]
      exact sum_mul_sq_le_maxEigenval_mul hx
    · have hdef := weighted_sq_sub_sum_deficit_eq hlam hε₁_pos hε₂_pos hx hy
      dsimp only at hdef
      have hM : 0 < maxEigenval lam := maxEigenval_pos hlam
      have ha : 0 < √(maxEigenval lam * ε₁) := Real.sqrt_pos.mpr (mul_pos hM hε₁_pos)
      have hb : 0 < √ε₂ := Real.sqrt_pos.mpr hε₂_pos
      have hc : 0 < maxEigenval lam * √ε₂ / √(maxEigenval lam * ε₁) :=
        div_pos (mul_pos hM hb) ha
      have hsum_nn : 0 ≤ ∑ i,
          ((maxEigenval lam - lam i) * x i ^ 2 +
            (maxEigenval lam * √ε₂ / √(maxEigenval lam * ε₁))⁻¹ *
              ((maxEigenval lam - lam i) * lam i * y i ^ 2) +
            (maxEigenval lam * √ε₂ / √(maxEigenval lam * ε₁)) *
              (x i + (maxEigenval lam * √ε₂ / √(maxEigenval lam * ε₁))⁻¹ *
                lam i * y i) ^ 2) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have h1 : 0 ≤ maxEigenval lam - lam i := sub_nonneg.mpr (le_maxEigenval lam i)
        have h2 : 0 < lam i := hlam i
        positivity
      linarith

/-- **Lemma A.2 (`\label{lem_KernelXYInequality}`, `appendix/MaxMuFunWithRestriction.tex:58-65`)**:
when $\varepsilon_1 > 0$ and $\varepsilon_2 > 0$, equality holds in Lemma A.2 if and only if
$y_i = -\sqrt{\frac{\varepsilon_2}{\lambda_{\max}\varepsilon_1}}\, x_i$ for all $i$ with
$\lambda_i = \lambda_{\max}$ and $x_i = y_i = 0$ for all $i$ with
$\lambda_i \ne \lambda_{\max}$. -/
theorem weighted_sq_sub_sum_eq_iff_of_pos {n : Type*} [Fintype n] [Nonempty n]
    {lam x y : n → ℝ} {ε₁ ε₂ : ℝ} (hlam : ∀ i, 0 < lam i) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hx : ∑ i, x i ^ 2 = ε₁) (hy : ∑ i, lam i * y i ^ 2 = ε₂) :
    ∑ i, lam i * (y i - x i) ^ 2 = (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 ↔
      (∀ i, lam i = maxEigenval lam →
        y i = -√(ε₂ / (maxEigenval lam * ε₁)) * x i) ∧
      (∀ i, lam i ≠ maxEigenval lam → x i = 0 ∧ y i = 0) := by
  set M := maxEigenval lam
  set a := √(M * ε₁)
  set b := √ε₂
  set c := M * b / a
  have hM : 0 < M := maxEigenval_pos hlam
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hM hε₁)
  have hb : 0 < b := Real.sqrt_pos.mpr hε₂
  have hc : 0 < c := div_pos (mul_pos hM hb) ha
  have hdef := weighted_sq_sub_sum_deficit_eq hlam hε₁ hε₂ hx hy
  change (a + b) ^ 2 - ∑ i, lam i * (y i - x i) ^ 2 =
    ∑ i, ((M - lam i) * x i ^ 2 + c⁻¹ * ((M - lam i) * lam i * y i ^ 2) +
      c * (x i + c⁻¹ * lam i * y i) ^ 2) at hdef
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset n),
      0 ≤ (M - lam i) * x i ^ 2 + c⁻¹ * ((M - lam i) * lam i * y i ^ 2) +
        c * (x i + c⁻¹ * lam i * y i) ^ 2 := by
    intro i _
    have h1 : 0 ≤ M - lam i := sub_nonneg.mpr (le_maxEigenval lam i)
    have h2 : 0 < lam i := hlam i
    positivity
  have hratio : b / a = √(ε₂ / (M * ε₁)) := by
    dsimp [a, b]
    rw [Real.sqrt_div hε₂.le]
  constructor
  · intro heq
    have hsum0 : ∑ i, ((M - lam i) * x i ^ 2 + c⁻¹ * ((M - lam i) * lam i * y i ^ 2) +
        c * (x i + c⁻¹ * lam i * y i) ^ 2) = 0 := by linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 := hall0 i (Finset.mem_univ i)
      have h1 : 0 ≤ (M - lam i) * x i ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (le_maxEigenval lam i)) (sq_nonneg _)
      have h2 : 0 ≤ c⁻¹ * ((M - lam i) * lam i * y i ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg
          (mul_nonneg (sub_nonneg.mpr (le_maxEigenval lam i)) (hlam i).le) (sq_nonneg _))
      have h3 : 0 ≤ c * (x i + c⁻¹ * lam i * y i) ^ 2 :=
        mul_nonneg hc.le (sq_nonneg _)
      have hsq0 : (x i + c⁻¹ * lam i * y i) ^ 2 = 0 := by
        have hc3 : c * (x i + c⁻¹ * lam i * y i) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp hc3).resolve_left hc.ne'
      have hlin0 : x i + c⁻¹ * lam i * y i = 0 := sq_eq_zero_iff.mp hsq0
      have hcinv_M : c⁻¹ * lam i = a / b := by
        rw [hi]
        dsimp [c]
        field_simp [ha.ne', hb.ne', hM.ne']
      rw [hcinv_M] at hlin0
      rw [← hratio]
      have : y i = -(b / a) * x i := by
        field_simp [ha.ne', hb.ne'] at hlin0 ⊢
        linarith
      linarith
    · have hi0 := hall0 i (Finset.mem_univ i)
      have hM_pos : 0 < M - lam i :=
        sub_pos.mpr (lt_of_le_of_ne (le_maxEigenval lam i) hi)
      have h1 : 0 ≤ (M - lam i) * x i ^ 2 := mul_nonneg hM_pos.le (sq_nonneg _)
      have h2 : 0 ≤ c⁻¹ * ((M - lam i) * lam i * y i ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hc.le)
          (mul_nonneg (mul_nonneg hM_pos.le (hlam i).le) (sq_nonneg _))
      have h3 : 0 ≤ c * (x i + c⁻¹ * lam i * y i) ^ 2 :=
        mul_nonneg hc.le (sq_nonneg _)
      have hx0 : x i ^ 2 = 0 := by
        have h10 : (M - lam i) * x i ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h10).resolve_left hM_pos.ne'
      have hy0 : y i ^ 2 = 0 := by
        have h20 : c⁻¹ * ((M - lam i) * lam i * y i ^ 2) = 0 := by linarith
        have h20' : (M - lam i) * lam i * y i ^ 2 = 0 :=
          (mul_eq_zero.mp h20).resolve_left (inv_ne_zero hc.ne')
        exact (mul_eq_zero.mp h20').resolve_left (mul_pos hM_pos (hlam i)).ne'
      exact ⟨sq_eq_zero_iff.mp hx0, sq_eq_zero_iff.mp hy0⟩
  · rintro ⟨hmax, hne⟩
    have hsum0 : ∑ i, ((M - lam i) * x i ^ 2 + c⁻¹ * ((M - lam i) * lam i * y i ^ 2) +
        c * (x i + c⁻¹ * lam i * y i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : lam i = M
      · have hyi := hmax i hi
        rw [← hratio] at hyi
        have hlin0 : x i + c⁻¹ * lam i * y i = 0 := by
          rw [hi, hyi]
          dsimp [c]
          field_simp [ha.ne', hb.ne', hM.ne']
          ring
        rw [hlin0, hi]
        ring
      · obtain ⟨hxi, hyi⟩ := hne i hi
        simp [hxi, hyi]
    linarith

/-! ### 2. Spectral trace-log-determinant identity and eigenvalue bounds -/

/-- For a positive-definite real matrix $\Sigma \in \mathbb{S}^n_{++}$,
$-\log\det\Sigma + \mathrm{Tr}(\Sigma) = \sum_{i=1}^n f(\lambda_i)$
where $\lambda_i > 0$ are the eigenvalues of $\Sigma$
(`appendix/MaxMuFunWithRestriction.tex:180`). -/
theorem neg_log_det_add_trace_eq_sum_klAuxFun {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) :
    -Real.log S.det + S.trace = ∑ i, klAuxFun (hS.isHermitian.eigenvalues i) := by
  have hdet : S.det = ∏ i, hS.isHermitian.eigenvalues i := by
    simpa using hS.isHermitian.det_eq_prod_eigenvalues
  have htr : S.trace = ∑ i, hS.isHermitian.eigenvalues i := by
    simpa using hS.isHermitian.trace_eq_sum_eigenvalues
  rw [hdet, htr, Real.log_prod fun i _ ↦ (hS.eigenvalues_pos i).ne',
    neg_add_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [klAuxFun_def]

/-- For any positive-definite real matrix $\Sigma \in \mathbb{S}^n_{++}$,
$-\log\det\Sigma + \mathrm{Tr}(\Sigma) \ge n$. -/
theorem card_le_neg_log_det_add_trace {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) :
    (Fintype.card n : ℝ) ≤ -Real.log S.det + S.trace := by
  rw [neg_log_det_add_trace_eq_sum_klAuxFun hS]
  have hcard : (Fintype.card n : ℝ) = ∑ _i : n, (1 : ℝ) := by simp
  rw [hcard]
  exact Finset.sum_le_sum fun i _ ↦ one_le_klAuxFun (hS.eigenvalues_pos i)

/-- Under $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$, the excess $y$ equals
$\sum_i (f(\lambda_i) - 1)$. -/
theorem sum_klAuxFun_eigenvalues_sub_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ}
    (h : -Real.log S.det + S.trace = Fintype.card n + y) :
    ∑ i, (klAuxFun (hS.isHermitian.eigenvalues i) - 1) = y := by
  rw [Finset.sum_sub_distrib, ← neg_log_det_add_trace_eq_sum_klAuxFun hS]
  have hcard : ∑ _i : n, (1 : ℝ) = Fintype.card n := by simp
  linarith

/-- Under $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$, every eigenvalue $\lambda_i$ of
$\Sigma \in \mathbb{S}^n_{++}$ satisfies $f(\lambda_i) = \lambda_i - \log\lambda_i \le 1 + y$
(`appendix/MaxMuFunWithRestriction.tex:184-187`). -/
theorem klAuxFun_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ}
    (h : -Real.log S.det + S.trace = Fintype.card n + y) (i : n) :
    klAuxFun (hS.isHermitian.eigenvalues i) ≤ 1 + y := by
  have hsum := sum_klAuxFun_eigenvalues_sub_one_eq hS h
  have hle : klAuxFun (hS.isHermitian.eigenvalues i) - 1 ≤
      ∑ j, (klAuxFun (hS.isHermitian.eigenvalues j) - 1) :=
    Finset.single_le_sum
      (fun j _ ↦ sub_nonneg.mpr (one_le_klAuxFun (hS.eigenvalues_pos j)))
      (Finset.mem_univ i)
  linarith

/-- **Eigenvalue upper bound (`\label{eq_lambdaLessThanW2(y)}`,
`appendix/MaxMuFunWithRestriction.tex:191`)**: under
$-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$ with $y \ge 0$, every eigenvalue $\lambda_i$ of
$\Sigma$ satisfies $\lambda_i \le w_2(y)$. -/
theorem eigenvalues_le_w2 {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ} (hy : 0 ≤ y)
    (h : -Real.log S.det + S.trace = Fintype.card n + y) (i : n) :
    hS.isHermitian.eigenvalues i ≤ w2 y :=
  le_w2_of_klAuxFun_le hy (klAuxFun_eigenvalues_le hS h i)

/-- **Maximum eigenvalue upper bound (`\label{eq_lambdaLessThanW2(y)}`,
`appendix/MaxMuFunWithRestriction.tex:191`)**: under
$-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$ with $y \ge 0$,
$\lambda_{\max}(\Sigma) \le w_2(y)$. -/
theorem maxEigenval_eigenvalues_le_w2 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ} (hy : 0 ≤ y)
    (h : -Real.log S.det + S.trace = Fintype.card n + y) :
    maxEigenval hS.isHermitian.eigenvalues ≤ w2 y :=
  maxEigenval_le (eigenvalues_le_w2 hS hy h)

/-- Lower eigenvalue bound: under $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$ with $y \ge 0$,
every eigenvalue $\lambda_i$ of $\Sigma$ satisfies $w_1(y) \le \lambda_i$. -/
theorem w1_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ} (hy : 0 ≤ y)
    (h : -Real.log S.det + S.trace = Fintype.card n + y) (i : n) :
    w1 y ≤ hS.isHermitian.eigenvalues i := by
  set lami := hS.isHermitian.eigenvalues i
  rcases le_total 1 lami with h1 | h1
  · exact (w1_le_one hy).trans h1
  · have hkl : klAuxFun lami ≤ klAuxFun (w1 y) := by
      rw [klAuxFun_w1 hy]
      exact klAuxFun_eigenvalues_le hS h i
    exact (strictAntiOn_klAuxFun_Ioc.le_iff_ge ⟨hS.eigenvalues_pos i, h1⟩ (w1_mem_Ioc hy)).mp hkl

/-- Absolute deviation bound for eigenvalues: under $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$
with $y \ge 0$, $|\lambda_i - 1| \le w_2(y) - 1$ for every $i$. -/
theorem abs_eigenvalues_sub_one_le_w2_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ} (hy : 0 ≤ y)
    (h : -Real.log S.det + S.trace = Fintype.card n + y) (i : n) :
    |hS.isHermitian.eigenvalues i - 1| ≤ w2 y - 1 := by
  set lami := hS.isHermitian.eigenvalues i
  set yi := klAuxFun lami - 1
  have hyi_nn : 0 ≤ yi := sub_nonneg.mpr (one_le_klAuxFun (hS.eigenvalues_pos i))
  have hyi_le : yi ≤ y := by
    have hkl := klAuxFun_eigenvalues_le hS h i
    dsimp [yi]
    linarith
  have habs : |lami - 1| ≤ w2 yi - 1 :=
    abs_sub_one_le_w2_sub_one (hS.eigenvalues_pos i) hyi_nn (by dsimp [yi]; ring)
  have hw2_le : w2 yi ≤ w2 y := monotoneOn_w2 hyi_nn hy hyi_le
  linarith

/-- If $-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$ ($y \ge 0$) and an eigenvalue
$\lambda_{i_0}$ achieves the upper bound $w_2(y)$, then all other eigenvalues equal $1$. -/
theorem eigenvalues_eq_one_of_eigenvalues_eq_w2 {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {y : ℝ} (hy : 0 ≤ y)
    (h : -Real.log S.det + S.trace = Fintype.card n + y)
    {i₀ : n} (hi₀ : hS.isHermitian.eigenvalues i₀ = w2 y) {j : n} (hj : j ≠ i₀) :
    hS.isHermitian.eigenvalues j = 1 := by
  have hsum := sum_klAuxFun_eigenvalues_sub_one_eq hS h
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i ↦ klAuxFun (hS.isHermitian.eigenvalues i) - 1) (Finset.mem_univ i₀)
  rw [hsum, hi₀, klAuxFun_w2 hy, add_sub_cancel_left] at hsplit
  have herase0 : ∑ i ∈ Finset.univ.erase i₀,
      (klAuxFun (hS.isHermitian.eigenvalues i) - 1) = 0 := by linarith
  have hnn : ∀ i ∈ Finset.univ.erase i₀,
      0 ≤ klAuxFun (hS.isHermitian.eigenvalues i) - 1 :=
    fun i _ ↦ sub_nonneg.mpr (one_le_klAuxFun (hS.eigenvalues_pos i))
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp herase0 j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  exact (klAuxFun_eq_one_iff (hS.eigenvalues_pos j)).mp (sub_eq_zero.mp hj0)

/-! ### 3. Rank-one spike matrices and Lemma A.1 -/

/-- The rank-one spike diagonal matrix
$\mathrm{diag}(1, \dots, \mathrm{val}, \dots, 1)$ with entry `val` at index `i₀` and `1` elsewhere
(`appendix/MaxMuFunWithRestriction.tex:28, 32`). -/
def spikeDiag {n : Type*} [DecidableEq n] (i₀ : n) (val : ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ if i = i₀ then val else 1

/-- Definitional unfolding of `spikeDiag`. -/
theorem spikeDiag_def {n : Type*} [DecidableEq n] (i₀ : n) (val : ℝ) :
    spikeDiag i₀ val = Matrix.diagonal fun i ↦ if i = i₀ then val else 1 := by rfl

@[simp, grind =]
theorem spikeDiag_apply_self {n : Type*} [DecidableEq n] (i₀ : n) (val : ℝ) :
    spikeDiag i₀ val i₀ i₀ = val := by
  simp [spikeDiag]

@[simp, grind =]
theorem spikeDiag_apply_of_ne {n : Type*} [DecidableEq n] (i₀ : n) (val : ℝ)
    {j : n} (hj : j ≠ i₀) :
    spikeDiag i₀ val j j = 1 := by
  simp [spikeDiag, hj]

@[simp, grind =]
theorem spikeDiag_one {n : Type*} [DecidableEq n] (i₀ : n) :
    spikeDiag i₀ 1 = 1 := by
  ext i j
  simp [spikeDiag, Matrix.one_apply]

@[simp, grind =]
theorem spikeDiag_transpose {n : Type*} [DecidableEq n] (i₀ : n) (val : ℝ) :
    (spikeDiag i₀ val)ᵀ = spikeDiag i₀ val := by
  simp [spikeDiag]

theorem spikeDiag_mul_spikeDiag {n : Type*} [Fintype n] [DecidableEq n]
    (i₀ : n) (u v : ℝ) :
    spikeDiag i₀ u * spikeDiag i₀ v = spikeDiag i₀ (u * v) := by
  simp only [spikeDiag, diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> ring

@[simp, grind =]
theorem spikeDiag_det {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) (val : ℝ) :
    (spikeDiag i₀ val).det = val := by
  simp [spikeDiag]

theorem spikeDiag_trace {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) (val : ℝ) :
    (spikeDiag i₀ val).trace = (Fintype.card n : ℝ) - 1 + val := by
  rw [spikeDiag_def, trace_diagonal]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i : n ↦ if i = i₀ then val else 1) (Finset.mem_univ i₀)).symm
  rw [hsplit]
  simp only [↓reduceIte]
  have herase : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then val else (1 : ℝ)) =
      ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [herase, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card n := Finset.card_pos.mpr ⟨i₀, Finset.mem_univ i₀⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]
  ring

theorem posDef_spikeDiag {n : Type*} [DecidableEq n] (i₀ : n) {val : ℝ}
    (hval : 0 < val) :
    (spikeDiag i₀ val).PosDef := by
  rw [spikeDiag_def, posDef_diagonal_iff]
  intro i
  split_ifs
  · exact hval
  · exact zero_lt_one

private theorem mul_transpose_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    Q * Qᵀ = 1 :=
  hQ.2

private theorem transpose_mul_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    Qᵀ * Q = 1 :=
  hQ.1

private theorem eq_mul_diagonal_mul_transpose_of_isHermitian
    {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    S = hS.eigenvectorUnitary.1 *
      Matrix.diagonal hS.eigenvalues * (hS.eigenvectorUnitary.1)ᵀ := by
  have h := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Orthogonal conjugation preserves positive definiteness. -/
theorem posDef_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    {Q M : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (hM : M.PosDef) :
    (Q * M * Qᵀ).PosDef := by
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qᵀ, hQ.2, hQ.1⟩, rfl⟩
  exact (hQ_unit.posDef_star_right_conjugate_iff).mpr hM

/-- Orthogonal conjugation preserves determinant. -/
theorem det_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    {Q M : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    (Q * M * Qᵀ).det = M.det := by
  have h1 : Q.det * (Qᵀ).det = 1 := by
    rw [← det_mul, mul_transpose_of_mem_orthogonalGroup hQ, det_one]
  calc (Q * M * Qᵀ).det = (Q.det * (Qᵀ).det) * M.det := by rw [det_mul, det_mul]; ring
    _ = M.det := by rw [h1, one_mul]

private theorem trace_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    {Q M : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    (Q * M * Qᵀ).trace = M.trace := by
  rw [trace_mul_cycle, transpose_mul_of_mem_orthogonalGroup hQ, one_mul]

/-- Orthogonal transformation preserves Euclidean norm $v^\top v = (Q^\top v)^\top (Q^\top v)$. -/
theorem dotProduct_transpose_mulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (v : n → ℝ) :
    (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ v := by
  calc (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v)
      = (v ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ v) := by rw [mulVec_transpose]
    _ = v ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) := (dotProduct_mulVec v Q (Qᵀ *ᵥ v)).symm
    _ = v ⬝ᵥ ((Q * Qᵀ) *ᵥ v) := by rw [mulVec_mulVec]
    _ = v ⬝ᵥ v := by rw [mul_transpose_of_mem_orthogonalGroup hQ, one_mulVec]

/-- Quadratic form of $Q \mathrm{diag}(d) Q^\top$ in orthogonal coordinates $Q^\top v$. -/
theorem dotProduct_orthogonal_conj_diagonal_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (d v : n → ℝ) :
    v ⬝ᵥ ((Q * Matrix.diagonal d * Qᵀ) *ᵥ v) = ∑ i, d i * (Qᵀ *ᵥ v) i ^ 2 := by
  have h1 : v ⬝ᵥ ((Q * Matrix.diagonal d * Qᵀ) *ᵥ v) =
      (Qᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal d *ᵥ (Qᵀ *ᵥ v)) := by
    calc v ⬝ᵥ ((Q * Matrix.diagonal d * Qᵀ) *ᵥ v)
        = v ⬝ᵥ (Q *ᵥ (Matrix.diagonal d *ᵥ (Qᵀ *ᵥ v))) := by
          rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = (v ᵥ* Q) ⬝ᵥ (Matrix.diagonal d *ᵥ (Qᵀ *ᵥ v)) := dotProduct_mulVec _ _ _
      _ = (Qᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal d *ᵥ (Qᵀ *ᵥ v)) := by rw [mulVec_transpose]
  rw [h1]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec_diagonal]
  ring

/-- **Lemma A.1 (`\label{lem_MaxMuFun}`, `appendix/MaxMuFunWithRestriction.tex:3-21`)**:
for any positive-definite matrix $\Sigma \in \mathbb{S}^n_{++}$, vectors $\mu_1, \mu_2 \in
\mathbb{R}^n$, and constants $\varepsilon_1, \varepsilon_2, y \ge 0$ satisfying
$-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$, $\mu_1^\top \mu_1 = \varepsilon_1$, and
$\mu_2^\top \Sigma \mu_2 = \varepsilon_2$,
$$(\mu_2 - \mu_1)^\top \Sigma (\mu_2 - \mu_1) \le
  \left(\sqrt{w_2(y)\varepsilon_1} + \sqrt{\varepsilon_2}\right)^2.$$ -/
theorem quadForm_sub_le_of_trace_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {μ₁ μ₂ : n → ℝ} {ε₁ ε₂ y : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hy : 0 ≤ y)
    (hStr : -Real.log S.det + S.trace = Fintype.card n + y)
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = ε₁) (hμ₂ : μ₂ ⬝ᵥ (S *ᵥ μ₂) = ε₂) :
    (μ₂ - μ₁) ⬝ᵥ (S *ᵥ (μ₂ - μ₁)) ≤ (√(w2 y * ε₁) + √ε₂) ^ 2 := by
  by_cases hne : Nonempty n
  · set Q : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary.1
    have hQ : Q ∈ Matrix.orthogonalGroup n ℝ := hS.isHermitian.eigenvectorUnitary.2
    set lam : n → ℝ := hS.isHermitian.eigenvalues
    set x : n → ℝ := Qᵀ *ᵥ μ₁
    set yv : n → ℝ := Qᵀ *ᵥ μ₂
    have hS_eq : S = Q * Matrix.diagonal lam * Qᵀ :=
      eq_mul_diagonal_mul_transpose_of_isHermitian hS.isHermitian
    have hx_sum : ∑ i, x i ^ 2 = ε₁ := by
      have hdot := dotProduct_transpose_mulVec_self hQ μ₁
      rw [hμ₁] at hdot
      rw [← hdot]
      simp only [x, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hyv_sum : ∑ i, lam i * yv i ^ 2 = ε₂ := by
      have hdot := dotProduct_orthogonal_conj_diagonal_mulVec Q lam μ₂
      rw [← hS_eq, hμ₂] at hdot
      exact hdot.symm
    have hsub_eq : (μ₂ - μ₁) ⬝ᵥ (S *ᵥ (μ₂ - μ₁)) = ∑ i, lam i * (yv i - x i) ^ 2 := by
      have hdot := dotProduct_orthogonal_conj_diagonal_mulVec Q lam (μ₂ - μ₁)
      rw [← hS_eq] at hdot
      rw [hdot]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x, yv, mulVec_sub]
    have hle1 : ∑ i, lam i * (yv i - x i) ^ 2 ≤ (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 :=
      weighted_sq_sub_sum_le hS.eigenvalues_pos hε₁ hε₂ hx_sum hyv_sum
    have hmax_le : maxEigenval lam ≤ w2 y := maxEigenval_eigenvalues_le_w2 hS hy hStr
    have hsqrt_le : √(maxEigenval lam * ε₁) ≤ √(w2 y * ε₁) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax_le hε₁)
    have hle2 : (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 ≤ (√(w2 y * ε₁) + √ε₂) ^ 2 := by
      gcongr
    rw [hsub_eq]
    exact hle1.trans hle2
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have h0 : (μ₂ - μ₁) ⬝ᵥ (S *ᵥ (μ₂ - μ₁)) = 0 := by simp [dotProduct]
    rw [h0]
    exact sq_nonneg _

/-- Positive definiteness of the rank-one spike matrix
$\Sigma = Q \mathrm{diag}(1, \dots, w_2(y), \dots, 1) Q^\top$ for $Q \in O(n)$ and $y \ge 0$. -/
theorem posDef_mul_spikeDiag_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n) {y : ℝ} (hy : 0 ≤ y) :
    (Q * spikeDiag i₀ (w2 y) * Qᵀ).PosDef :=
  posDef_orthogonal_conj hQ (posDef_spikeDiag i₀ (w2_pos hy))

/-- Trace-log-determinant constraint satisfaction
$-\log\det\Sigma + \mathrm{Tr}(\Sigma) = n + y$ for
$\Sigma = Q \mathrm{diag}(1, \dots, w_2(y), \dots, 1) Q^\top$ with $Q \in O(n)$ and $y \ge 0$
(`appendix/MaxMuFunWithRestriction.tex:238-241`). -/
theorem neg_log_det_add_trace_mul_spikeDiag_mul_transpose
    {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n) {y : ℝ} (hy : 0 ≤ y) :
    -Real.log (Q * spikeDiag i₀ (w2 y) * Qᵀ).det +
      (Q * spikeDiag i₀ (w2 y) * Qᵀ).trace = Fintype.card n + y := by
  rw [det_orthogonal_conj hQ, trace_orthogonal_conj hQ, spikeDiag_det, spikeDiag_trace,
    log_w2 hy]
  ring

/-- The $i_0$-th column $e_{i_0} = (Q_{j, i_0})_j$ of an orthogonal matrix $Q \in O(n)$ has unit
Euclidean norm. -/
theorem orthogonal_col_dotProduct_self {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n) :
    (fun j ↦ Q j i₀) ⬝ᵥ (fun j ↦ Q j i₀) = 1 := by
  have h := congr_fun (congr_fun (transpose_mul_of_mem_orthogonalGroup hQ) i₀) i₀
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h

/-- The $i_0$-th column $e_{i_0} = (Q_{j, i_0})_j$ of $Q \in O(n)$ is an eigenvector of
$Q\,\mathrm{spikeDiag}(i_0, \mathrm{val})\,Q^\top$ with eigenvalue $\mathrm{val}$. -/
theorem mul_spikeDiag_mul_transpose_mulVec_col {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n) (val : ℝ) :
    (Q * spikeDiag i₀ val * Qᵀ) *ᵥ (fun j ↦ Q j i₀) = val • (fun j ↦ Q j i₀) := by
  have hcol : (fun j ↦ Q j i₀) = Q *ᵥ Pi.single i₀ 1 := by ext j; simp [Matrix.col]
  have hQt : Qᵀ *ᵥ (fun j ↦ Q j i₀) = Pi.single i₀ 1 := by
    rw [hcol, mulVec_mulVec, transpose_mul_of_mem_orthogonalGroup hQ, one_mulVec]
  have hdiag : spikeDiag i₀ val *ᵥ Pi.single i₀ 1 = val • Pi.single i₀ 1 := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [spikeDiag, mulVec_diagonal]
    · simp [spikeDiag, mulVec_diagonal, hj]
  rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hQt, hdiag, mulVec_smul, ← hcol]

/-- **Lemma A.1 attainment (`\label{eq_KernelMuSigmaConditions}`,
`appendix/MaxMuFunWithRestriction.tex:22-33, 228-257`)**:
for any $Q \in O(n)$, $i_0 \in n$, sign $s \in \{1, -1\}$, and $\varepsilon_1, \varepsilon_2, y
\ge 0$, letting $e_1 = (Q_{j, i_0})_j$, $\Sigma = Q\,\mathrm{spikeDiag}(i_0, w_2(y))\,Q^\top$,
$\mu_1 = (s\sqrt{\varepsilon_1}) e_1$, and
$\mu_2 = (-s\sqrt{\varepsilon_2 / w_2(y)}) e_1$, the constraints and equality in Lemma A.1 hold. -/
theorem quadForm_sub_eq_of_spikeDiag {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n)
    {s : ℝ} (hs : s ^ 2 = 1) {ε₁ ε₂ y : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hy : 0 ≤ y) :
    let e₁ : n → ℝ := fun j ↦ Q j i₀
    let S : Matrix n n ℝ := Q * spikeDiag i₀ (w2 y) * Qᵀ
    let μ₁ : n → ℝ := (s * √ε₁) • e₁
    let μ₂ : n → ℝ := (-s * √(ε₂ / w2 y)) • e₁
    S.PosDef ∧
      -Real.log S.det + S.trace = Fintype.card n + y ∧
      μ₁ ⬝ᵥ μ₁ = ε₁ ∧
      μ₂ ⬝ᵥ (S *ᵥ μ₂) = ε₂ ∧
      (μ₂ - μ₁) ⬝ᵥ (S *ᵥ (μ₂ - μ₁)) = (√(w2 y * ε₁) + √ε₂) ^ 2 := by
  intro e₁ S μ₁ μ₂
  have he₁ : e₁ ⬝ᵥ e₁ = 1 := orthogonal_col_dotProduct_self hQ i₀
  have hSe₁ : S *ᵥ e₁ = w2 y • e₁ := mul_spikeDiag_mul_transpose_mulVec_col hQ i₀ (w2 y)
  have hw2_pos : 0 < w2 y := w2_pos hy
  refine ⟨posDef_mul_spikeDiag_mul_transpose hQ i₀ hy,
    neg_log_det_add_trace_mul_spikeDiag_mul_transpose hQ i₀ hy, ?_, ?_, ?_⟩
  · dsimp [μ₁]
    rw [smul_dotProduct, dotProduct_smul, he₁, smul_eq_mul, smul_eq_mul, mul_one]
    calc (s * √ε₁) * (s * √ε₁) = s ^ 2 * (√ε₁) ^ 2 := by ring
      _ = ε₁ := by rw [hs, one_mul, Real.sq_sqrt hε₁]
  · dsimp [μ₂]
    rw [mulVec_smul, hSe₁, smul_dotProduct, dotProduct_smul, dotProduct_smul, he₁,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    calc (-s * √(ε₂ / w2 y)) * (-s * √(ε₂ / w2 y) * w2 y)
        = s ^ 2 * (w2 y * (√(ε₂ / w2 y)) ^ 2) := by ring
      _ = ε₂ := by
        rw [hs, one_mul, Real.sq_sqrt (div_nonneg hε₂ hw2_pos.le),
          mul_div_cancel₀ _ hw2_pos.ne']
  · have hdiff : μ₂ - μ₁ = (-s * (√(ε₂ / w2 y) + √ε₁)) • e₁ := by
      dsimp [μ₁, μ₂]
      rw [← sub_smul]
      congr 1
      ring
    rw [hdiff, mulVec_smul, hSe₁, smul_dotProduct, dotProduct_smul, dotProduct_smul, he₁,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    have hsqrt_mul : √(w2 y) * √(ε₂ / w2 y) = √ε₂ := by
      rw [← Real.sqrt_mul hw2_pos.le, mul_div_cancel₀ _ hw2_pos.ne']
    have hsqrt_w2_eps1 : √(w2 y) * √ε₁ = √(w2 y * ε₁) :=
      (Real.sqrt_mul hw2_pos.le ε₁).symm
    calc (-s * (√(ε₂ / w2 y) + √ε₁)) * (-s * (√(ε₂ / w2 y) + √ε₁) * w2 y)
        = s ^ 2 * ((√(w2 y)) ^ 2 * (√(ε₂ / w2 y) + √ε₁) ^ 2) := by
          rw [Real.sq_sqrt hw2_pos.le]
          ring
      _ = (√(w2 y) * √(ε₂ / w2 y) + √(w2 y) * √ε₁) ^ 2 := by
          rw [hs, one_mul]
          ring
      _ = (√(w2 y * ε₁) + √ε₂) ^ 2 := by
          rw [hsqrt_mul, hsqrt_w2_eps1, add_comm]

/-- **Lemma A.1 complete equality characterization for $\varepsilon_1, \varepsilon_2, y > 0$
(`\label{lem_MaxMuFun}`, `appendix/MaxMuFunWithRestriction.tex:22-33`)**:
when $\varepsilon_1 > 0$, $\varepsilon_2 > 0$, and $y > 0$, under the constraints of Lemma A.1,
$(\mu_2 - \mu_1)^\top \Sigma (\mu_2 - \mu_1) =
(\sqrt{w_2(y)\varepsilon_1} + \sqrt{\varepsilon_2})^2$ holds if and only if there exist
$Q \in O(n)$, $i_0 \in n$, and $s \in \{1, -1\}$ such that
$\Sigma = Q\,\mathrm{spikeDiag}(i_0, w_2(y))\,Q^\top$,
$\mu_1 = (s\sqrt{\varepsilon_1}) (Q_{j, i_0})_j$, and
$\mu_2 = (-s\sqrt{\varepsilon_2 / w_2(y)}) (Q_{j, i_0})_j$. -/
theorem quadForm_sub_eq_iff_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) {μ₁ μ₂ : n → ℝ} {ε₁ ε₂ y : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hy : 0 < y)
    (hStr : -Real.log S.det + S.trace = Fintype.card n + y)
    (hμ₁ : μ₁ ⬝ᵥ μ₁ = ε₁) (hμ₂ : μ₂ ⬝ᵥ (S *ᵥ μ₂) = ε₂) :
    (μ₂ - μ₁) ⬝ᵥ (S *ᵥ (μ₂ - μ₁)) = (√(w2 y * ε₁) + √ε₂) ^ 2 ↔
      ∃ Q ∈ Matrix.orthogonalGroup n ℝ, ∃ i₀ : n, ∃ s : ℝ,
        (s = 1 ∨ s = -1) ∧
        S = Q * spikeDiag i₀ (w2 y) * Qᵀ ∧
        μ₁ = (s * √ε₁) • (fun j ↦ Q j i₀) ∧
        μ₂ = (-s * √(ε₂ / w2 y)) • (fun j ↦ Q j i₀) := by
  constructor
  · intro heq
    have hne : Nonempty n := by
      by_contra hnot
      have : IsEmpty n := not_nonempty_iff.mp hnot
      have : μ₁ ⬝ᵥ μ₁ = 0 := by simp [dotProduct]
      linarith
    set Q : Matrix n n ℝ := hS.isHermitian.eigenvectorUnitary.1
    have hQ : Q ∈ Matrix.orthogonalGroup n ℝ := hS.isHermitian.eigenvectorUnitary.2
    set lam : n → ℝ := hS.isHermitian.eigenvalues
    set x : n → ℝ := Qᵀ *ᵥ μ₁
    set yv : n → ℝ := Qᵀ *ᵥ μ₂
    have hS_eq : S = Q * Matrix.diagonal lam * Qᵀ :=
      eq_mul_diagonal_mul_transpose_of_isHermitian hS.isHermitian
    have hx_sum : ∑ i, x i ^ 2 = ε₁ := by
      have hdot := dotProduct_transpose_mulVec_self hQ μ₁
      rw [hμ₁] at hdot
      rw [← hdot]
      simp only [x, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hyv_sum : ∑ i, lam i * yv i ^ 2 = ε₂ := by
      have hdot := dotProduct_orthogonal_conj_diagonal_mulVec Q lam μ₂
      rw [← hS_eq, hμ₂] at hdot
      exact hdot.symm
    have hsub_eq : (μ₂ - μ₁) ⬝ᵥ (S *ᵥ (μ₂ - μ₁)) = ∑ i, lam i * (yv i - x i) ^ 2 := by
      have hdot := dotProduct_orthogonal_conj_diagonal_mulVec Q lam (μ₂ - μ₁)
      rw [← hS_eq] at hdot
      rw [hdot]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x, yv, mulVec_sub]
    have hle1 : ∑ i, lam i * (yv i - x i) ^ 2 ≤ (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 :=
      weighted_sq_sub_sum_le hS.eigenvalues_pos hε₁.le hε₂.le hx_sum hyv_sum
    have hmax_le : maxEigenval lam ≤ w2 y := maxEigenval_eigenvalues_le_w2 hS hy.le hStr
    have hsqrt_le : √(maxEigenval lam * ε₁) ≤ √(w2 y * ε₁) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax_le hε₁.le)
    have hle2 : (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 ≤ (√(w2 y * ε₁) + √ε₂) ^ 2 := by
      gcongr
    have heq1 : ∑ i, lam i * (yv i - x i) ^ 2 = (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 := by
      linarith
    have heq2 : (√(maxEigenval lam * ε₁) + √ε₂) ^ 2 = (√(w2 y * ε₁) + √ε₂) ^ 2 := by
      linarith
    have hmax_eq : maxEigenval lam = w2 y := by
      have hsqrt_eq : √(maxEigenval lam * ε₁) = √(w2 y * ε₁) := by
        nlinarith [Real.sqrt_nonneg (maxEigenval lam * ε₁), Real.sqrt_nonneg (w2 y * ε₁),
          Real.sqrt_pos.mpr hε₂]
      have hmul_eq : maxEigenval lam * ε₁ = w2 y * ε₁ := by
        have hsq := congrArg (· ^ 2) hsqrt_eq
        rwa [Real.sq_sqrt (mul_nonneg (maxEigenval_pos hS.eigenvalues_pos).le hε₁.le),
          Real.sq_sqrt (mul_nonneg (w2_pos hy.le).le hε₁.le)] at hsq
      exact mul_right_cancel₀ hε₁.ne' hmul_eq
    obtain ⟨i₀, hi₀⟩ := exists_eq_maxEigenval lam
    have hi₀_w2 : lam i₀ = w2 y := hi₀.trans hmax_eq
    have hother : ∀ j ≠ i₀, lam j = 1 :=
      fun j hj ↦ eigenvalues_eq_one_of_eigenvalues_eq_w2 hS hy.le hStr hi₀_w2 hj
    have hdiag_eq : Matrix.diagonal lam = spikeDiag i₀ (w2 y) := by
      rw [spikeDiag_def]
      congr 1; ext j
      by_cases hj : j = i₀
      · subst hj; simp [hi₀_w2]
      · simp [hj, hother j hj]
    obtain ⟨hmax_cond, hne_cond⟩ :=
      (weighted_sq_sub_sum_eq_iff_of_pos (hS.eigenvalues_pos : ∀ i, 0 < lam i)
        hε₁ hε₂ hx_sum hyv_sum).mp heq1
    have hw2_gt1 : 1 < w2 y := one_lt_w2 hy
    have hxy_other : ∀ j ≠ i₀, x j = 0 ∧ yv j = 0 := by
      intro j hj
      apply hne_cond j
      change lam j ≠ maxEigenval lam
      rw [hother j hj, hmax_eq]
      exact hw2_gt1.ne
    have hxi₀_sq : x i₀ ^ 2 = ε₁ := by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ 2) (Finset.mem_univ i₀)).symm
      rw [hx_sum] at hsplit
      have herase0 : ∑ j ∈ Finset.univ.erase i₀, x j ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [(hxy_other j (Finset.mem_erase.mp hj).1).1, sq_eq_zero_iff]
      linarith
    set s : ℝ := x i₀ / √ε₁
    have hs_sq : s ^ 2 = 1 := by
      dsimp [s]
      rw [div_pow, hxi₀_sq, Real.sq_sqrt hε₁.le, div_self hε₁.ne']
    have hs_or : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs_sq
    have hxi₀ : x i₀ = s * √ε₁ := by
      dsimp [s]
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hε₁).ne').symm
    have hyvi₀ : yv i₀ = -s * √(ε₂ / w2 y) := by
      have hy1 := hmax_cond i₀ hi₀
      rw [hmax_eq, hxi₀] at hy1
      have hrad : √(ε₂ / (w2 y * ε₁)) * √ε₁ = √(ε₂ / w2 y) := by
        rw [← Real.sqrt_mul (div_nonneg hε₂.le (mul_pos (w2_pos hy.le) hε₁).le)]
        congr 1
        field_simp [hε₁.ne', (w2_pos hy.le).ne']
      calc yv i₀ = -√(ε₂ / (w2 y * ε₁)) * (s * √ε₁) := hy1
        _ = -s * (√(ε₂ / (w2 y * ε₁)) * √ε₁) := by ring
        _ = -s * √(ε₂ / w2 y) := by rw [hrad]
    have hx_single : x = (s * √ε₁) • Pi.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hxi₀]
      · simp [hj, (hxy_other j hj).1]
    have hyv_single : yv = (-s * √(ε₂ / w2 y)) • Pi.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hyvi₀]
      · simp [hj, (hxy_other j hj).2]
    have hcol : Q *ᵥ Pi.single i₀ 1 = fun j ↦ Q j i₀ := by ext j; simp [Matrix.col]
    have hμ₁_eq : μ₁ = (s * √ε₁) • (fun j ↦ Q j i₀) := by
      calc μ₁ = (Q * Qᵀ) *ᵥ μ₁ := by rw [mul_transpose_of_mem_orthogonalGroup hQ, one_mulVec]
        _ = Q *ᵥ x := by rw [← mulVec_mulVec]
        _ = (s * √ε₁) • (fun j ↦ Q j i₀) := by rw [hx_single, mulVec_smul, hcol]
    have hμ₂_eq : μ₂ = (-s * √(ε₂ / w2 y)) • (fun j ↦ Q j i₀) := by
      calc μ₂ = (Q * Qᵀ) *ᵥ μ₂ := by rw [mul_transpose_of_mem_orthogonalGroup hQ, one_mulVec]
        _ = Q *ᵥ yv := by rw [← mulVec_mulVec]
        _ = (-s * √(ε₂ / w2 y)) • (fun j ↦ Q j i₀) := by rw [hyv_single, mulVec_smul, hcol]
    refine ⟨Q, hQ, i₀, s, hs_or, ?_, hμ₁_eq, hμ₂_eq⟩
    rw [hS_eq, hdiag_eq]
  · rintro ⟨Q, hQ, i₀, s, hs_or, rfl, rfl, rfl⟩
    have hs_sq : s ^ 2 = 1 := sq_eq_one_iff.mpr hs_or
    exact (quadForm_sub_eq_of_spikeDiag hQ i₀ hs_sq hε₁.le hε₂.le hy.le).2.2.2.2

/-! ### 4. Trace-log-determinant product maximization (Lemma B.1) -/

/-- For a positive-definite matrix $A \in \mathbb{S}^n_{++}$,
$\mathrm{Tr}((A - I_n)^2) = \sum_{i=1}^n (\lambda_i(A) - 1)^2$. -/
theorem trace_sub_one_mul_self_eq_sum_eigenvalues_sub_one_sq
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ((A - 1) * (A - 1)).trace = ∑ i, (hA.isHermitian.eigenvalues i - 1) ^ 2 := by
  set Q : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary.1
  have hQ : Q ∈ Matrix.orthogonalGroup n ℝ := hA.isHermitian.eigenvectorUnitary.2
  set lam : n → ℝ := hA.isHermitian.eigenvalues
  have hA_eq : A = Q * Matrix.diagonal lam * Qᵀ :=
    eq_mul_diagonal_mul_transpose_of_isHermitian hA.isHermitian
  have h1_eq : (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ ↦ 1) * Qᵀ := by
    rw [diagonal_one, mul_one, mul_transpose_of_mem_orthogonalGroup hQ]
  have hsub : A - 1 = Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
    conv_lhs => rw [hA_eq, h1_eq]
    rw [← sub_mul, ← mul_sub, ← diagonal_sub]
  have hsq : (A - 1) * (A - 1) = Q * Matrix.diagonal (fun i ↦ (lam i - 1) ^ 2) * Qᵀ := by
    rw [hsub]
    calc (Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ) *
          (Q * Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ)
        = Q * Matrix.diagonal (fun i ↦ lam i - 1) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ lam i - 1) * Qᵀ := by
          simp only [mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ lam i - 1) *
            Matrix.diagonal (fun i ↦ lam i - 1)) * Qᵀ := by
          simp only [transpose_mul_of_mem_orthogonalGroup hQ, mul_one, mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ (lam i - 1) ^ 2) * Qᵀ := by
          rw [diagonal_mul_diagonal]
          congr 3; ext i; ring
  rw [hsq, trace_orthogonal_conj hQ, trace_diagonal]

/-- Under $-\log\det A + \mathrm{Tr}(A) = n + x$,
$\mathrm{Tr}((A - I_n)^2) \le (w_2(x) - 1)^2$. -/
theorem trace_sub_one_mul_self_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : ℝ}
    (hAtr : -Real.log A.det + A.trace = Fintype.card n + x) :
    ((A - 1) * (A - 1)).trace ≤ (w2 x - 1) ^ 2 := by
  rw [trace_sub_one_mul_self_eq_sum_eigenvalues_sub_one_sq hA]
  set lam : n → ℝ := hA.isHermitian.eigenvalues
  set xi : n → ℝ := fun i ↦ klAuxFun (lam i) - 1
  have hxi_nn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ xi i :=
    fun i _ ↦ sub_nonneg.mpr (one_le_klAuxFun (hA.eigenvalues_pos i))
  have hxi_sum : ∑ i, xi i = x := sum_klAuxFun_eigenvalues_sub_one_eq hA hAtr
  have hterm_le : ∀ i ∈ (Finset.univ : Finset n), (lam i - 1) ^ 2 ≤ (w2 (xi i) - 1) ^ 2 := by
    intro i hi
    have habs : |lam i - 1| ≤ w2 (xi i) - 1 :=
      abs_sub_one_le_w2_sub_one (hA.eigenvalues_pos i) (hxi_nn i hi) (by dsimp [xi]; ring)
    simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg _) habs
  calc ∑ i, (lam i - 1) ^ 2
      ≤ ∑ i, (w2 (xi i) - 1) ^ 2 := Finset.sum_le_sum hterm_le
    _ ≤ (w2 (∑ i, xi i) - 1) ^ 2 := sum_w2_sub_one_sq_le Finset.univ hxi_nn
    _ = (w2 x - 1) ^ 2 := by rw [hxi_sum]

/-- When $x > 0$ and $-\log\det A + \mathrm{Tr}(A) = n + x$, equality
$\mathrm{Tr}((A - I_n)^2) = (w_2(x) - 1)^2$ holds only if
$A = Q\,\mathrm{spikeDiag}(i_0, w_2(x))\,Q^\top$ for $Q = \mathrm{eigenvectorUnitary}(A)$ and some
$i_0 \in n$. -/
theorem exists_eq_spikeDiag_of_trace_sub_one_mul_self_eq
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {x : ℝ} (hx : 0 < x)
    (hAtr : -Real.log A.det + A.trace = Fintype.card n + x)
    (heq : ((A - 1) * (A - 1)).trace = (w2 x - 1) ^ 2) :
    ∃ Q ∈ Matrix.orthogonalGroup n ℝ, ∃ i₀ : n,
      A = Q * spikeDiag i₀ (w2 x) * Qᵀ := by
  rw [trace_sub_one_mul_self_eq_sum_eigenvalues_sub_one_sq hA] at heq
  set Q : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary.1
  have hQ : Q ∈ Matrix.orthogonalGroup n ℝ := hA.isHermitian.eigenvectorUnitary.2
  set lam : n → ℝ := hA.isHermitian.eigenvalues
  set xi : n → ℝ := fun i ↦ klAuxFun (lam i) - 1
  have hxi_nn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ xi i :=
    fun i _ ↦ sub_nonneg.mpr (one_le_klAuxFun (hA.eigenvalues_pos i))
  have hxi_sum : ∑ i, xi i = x := sum_klAuxFun_eigenvalues_sub_one_eq hA hAtr
  have hterm_le : ∀ i ∈ (Finset.univ : Finset n), (lam i - 1) ^ 2 ≤ (w2 (xi i) - 1) ^ 2 := by
    intro i hi
    have habs : |lam i - 1| ≤ w2 (xi i) - 1 :=
      abs_sub_one_le_w2_sub_one (hA.eigenvalues_pos i) (hxi_nn i hi) (by dsimp [xi]; ring)
    simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg _) habs
  have hle1 : ∑ i, (lam i - 1) ^ 2 ≤ ∑ i, (w2 (xi i) - 1) ^ 2 := Finset.sum_le_sum hterm_le
  have hle2 : ∑ i, (w2 (xi i) - 1) ^ 2 ≤ (w2 (∑ i, xi i) - 1) ^ 2 :=
    sum_w2_sub_one_sq_le Finset.univ hxi_nn
  rw [hxi_sum] at hle2
  have heq_w2 : ∑ i, (w2 (xi i) - 1) ^ 2 = (w2 (∑ i, xi i) - 1) ^ 2 := by
    rw [hxi_sum]; linarith
  have heq_term : ∑ i, (lam i - 1) ^ 2 = ∑ i, (w2 (xi i) - 1) ^ 2 := by linarith
  obtain ⟨i₀, _, hi₀_eq, hother0⟩ :=
    exists_eq_sum_of_sum_w2_sub_one_sq_eq Finset.univ hxi_nn (by linarith) heq_w2
  rw [hxi_sum] at hi₀_eq
  have hdiff0 : ∑ i, ((w2 (xi i) - 1) ^ 2 - (lam i - 1) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, heq_term, sub_self]
  have hdiff_nn : ∀ i ∈ (Finset.univ : Finset n),
      0 ≤ (w2 (xi i) - 1) ^ 2 - (lam i - 1) ^ 2 :=
    fun i hi ↦ sub_nonneg.mpr (hterm_le i hi)
  have hi₀_sq_eq : (lam i₀ - 1) ^ 2 = (w2 x - 1) ^ 2 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff0 i₀ (Finset.mem_univ i₀)
    rw [hi₀_eq] at h0
    linarith
  have hkl_i₀ : klAuxFun (lam i₀) = 1 + x := by dsimp [xi] at hi₀_eq; linarith
  have hlami₀ : lam i₀ = w2 x :=
    (sq_sub_one_eq_sq_w2_sub_one_iff (hA.eigenvalues_pos i₀) hx.le hkl_i₀).mp hi₀_sq_eq
  have hlam_other : ∀ j ≠ i₀, lam j = 1 := fun j hj ↦
    (klAuxFun_eq_one_iff (hA.eigenvalues_pos j)).mp
      (sub_eq_zero.mp (hother0 j (Finset.mem_univ j) hj))
  have hdiag_eq : Matrix.diagonal lam = spikeDiag i₀ (w2 x) := by
    rw [spikeDiag_def]; congr 1; ext j
    by_cases hj : j = i₀
    · subst hj; simp [hlami₀]
    · simp [hj, hlam_other j hj]
  refine ⟨Q, hQ, i₀, ?_⟩
  rw [eq_mul_diagonal_mul_transpose_of_isHermitian hA.isHermitian, hdiag_eq]

/-- For symmetric real matrices $M, N$, $\mathrm{Tr}(M N) = \sum_{i, j} M_{i,j} N_{i,j}$. -/
private lemma trace_mul_eq_sum_mul_of_isHermitian {n : Type*} [Fintype n]
    {M N : Matrix n n ℝ} (hN : N.IsHermitian) :
    (M * N).trace = ∑ i, ∑ j, M i j * N i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hNji : N j i = N i j := by simpa using congr_fun (congr_fun hN.eq i) j
  rw [hNji]

/-- For a symmetric real matrix $M$, $\mathrm{Tr}(M^2) = \sum_{i, j} M_{i,j}^2$. -/
private lemma trace_mul_self_eq_sum_sq_of_isHermitian {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  rw [trace_mul_eq_sum_mul_of_isHermitian hM]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Frobenius sum-of-squares identity for symmetric matrices $M, N$:
$$2ab(ab - \mathrm{Tr}(MN)) = b^2(a^2 - \mathrm{Tr}(N^2)) + a^2(b^2 - \mathrm{Tr}(M^2))
  + \sum_{i, j} (b N_{i,j} - a M_{i,j})^2.$$ -/
private lemma frobenius_deficit_identity {n : Type*} [Fintype n]
    {M N : Matrix n n ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (a b : ℝ) :
    2 * a * b * (a * b - (M * N).trace) =
      b ^ 2 * (a ^ 2 - (N * N).trace) + a ^ 2 * (b ^ 2 - (M * M).trace) +
        ∑ i, ∑ j, (b * N i j - a * M i j) ^ 2 := by
  rw [trace_mul_eq_sum_mul_of_isHermitian hN,
    trace_mul_self_eq_sum_sq_of_isHermitian hM,
    trace_mul_self_eq_sum_sq_of_isHermitian hN]
  have hpoint : ∀ i j,
      (b * N i j - a * M i j) ^ 2 =
        b ^ 2 * N i j ^ 2 + a ^ 2 * M i j ^ 2 - 2 * a * b * (M i j * N i j) :=
    fun _ _ ↦ by ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Frobenius Cauchy-Schwarz bound: if $M, N$ are symmetric real matrices with
$\mathrm{Tr}(N^2) \le a^2$ ($a \ge 0$) and $\mathrm{Tr}(M^2) \le b^2$ ($b \ge 0$), then
$\mathrm{Tr}(M N) \le a b$. -/
private lemma trace_mul_le_of_trace_sq_le {n : Type*} [Fintype n]
    {M N : Matrix n n ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hNa : (N * N).trace ≤ a ^ 2) (hMb : (M * M).trace ≤ b ^ 2) :
    (M * N).trace ≤ a * b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hN0 : ∀ i j, N i j = 0 := by
      intro i j
      rw [trace_mul_self_eq_sum_sq_of_isHermitian hN, zero_pow two_ne_zero] at hNa
      have hsum0 : ∑ k, ∑ l, N k l ^ 2 = 0 :=
        le_antisymm hNa (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (N k l)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (N i l)).mp hi0 j (Finset.mem_univ j)
    rw [trace_mul_eq_sum_mul_of_isHermitian hN, zero_mul]
    simp [hN0]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hM0 : ∀ i j, M i j = 0 := by
        intro i j
        rw [trace_mul_self_eq_sum_sq_of_isHermitian hM, zero_pow two_ne_zero] at hMb
        have hsum0 : ∑ k, ∑ l, M k l ^ 2 = 0 :=
          le_antisymm hMb (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
          fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (M k l)).mp hsum0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg
          fun l _ ↦ sq_nonneg (M i l)).mp hi0 j (Finset.mem_univ j)
      rw [trace_mul_eq_sum_mul_of_isHermitian hN, mul_zero]
      simp [hM0]
    · have hid := frobenius_deficit_identity hM hN a b
      have h1 : 0 ≤ b ^ 2 * (a ^ 2 - (N * N).trace) :=
        mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hNa)
      have h2 : 0 ≤ a ^ 2 * (b ^ 2 - (M * M).trace) :=
        mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hMb)
      have h3 : 0 ≤ ∑ i, ∑ j, (b * N i j - a * M i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsub_nn : 0 ≤ a * b - (M * N).trace :=
        nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < 2 * a * b)
      linarith

/-- Decomposition of $-\log(\det(\Sigma_2^{-1})\det\Sigma_1) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1)
- n$ into $x + y + \mathrm{Tr}((\Sigma_2^{-1} - I_n)(\Sigma_1 - I_n))$. -/
theorem neg_log_det_add_trace_mul_sub_eq {n : Type*} [Fintype n] [DecidableEq n]
    {S₁ S₂ : Matrix n n ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {x y : ℝ}
    (hS₁tr : -Real.log S₁.det + S₁.trace = Fintype.card n + x)
    (hS₂tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card n + y) :
    -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card n =
      x + y + ((S₂⁻¹ - 1) * (S₁ - 1)).trace := by
  have hlog : Real.log ((S₂⁻¹).det * S₁.det) = Real.log (S₂⁻¹).det + Real.log S₁.det :=
    Real.log_mul hS₂.inv.det_pos.ne' hS₁.det_pos.ne'
  have hmul : (S₂⁻¹ - 1) * (S₁ - 1) = S₂⁻¹ * S₁ - S₂⁻¹ - S₁ + 1 := by noncomm_ring
  have htr : ((S₂⁻¹ - 1) * (S₁ - 1)).trace =
      (S₂⁻¹ * S₁).trace - (S₂⁻¹).trace - S₁.trace + Fintype.card n := by
    rw [hmul, trace_add, trace_sub, trace_sub, trace_one]
  linarith

/-- **Lemma B.1 (`\label{lem_MaxSigmaFun}`, `appendix/MaxSigmaFun.tex:3-15`)**:
for positive-definite matrices $\Sigma_1, \Sigma_2 \in \mathbb{S}^n_{++}$ and $x, y \ge 0$
satisfying $-\log\det\Sigma_1 + \mathrm{Tr}(\Sigma_1) = n + x$ and
$-\log\det(\Sigma_2^{-1}) + \mathrm{Tr}(\Sigma_2^{-1}) = n + y$,
$$-\log(\det(\Sigma_2^{-1})\det\Sigma_1) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1) - n \le F(x, y).$$ -/
theorem neg_log_det_add_trace_mul_sub_le_auxF {n : Type*} [Fintype n] [DecidableEq n]
    {S₁ S₂ : Matrix n n ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hS₁tr : -Real.log S₁.det + S₁.trace = Fintype.card n + x)
    (hS₂tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card n + y) :
    -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card n ≤ auxF x y := by
  rw [neg_log_det_add_trace_mul_sub_eq hS₁ hS₂ hS₁tr hS₂tr, auxF_def]
  have hM : (S₂⁻¹ - 1).IsHermitian := hS₂.inv.isHermitian.sub isHermitian_one
  have hN : (S₁ - 1).IsHermitian := hS₁.isHermitian.sub isHermitian_one
  have hNa : ((S₁ - 1) * (S₁ - 1)).trace ≤ (w2 x - 1) ^ 2 :=
    trace_sub_one_mul_self_le hS₁ hS₁tr
  have hMb : ((S₂⁻¹ - 1) * (S₂⁻¹ - 1)).trace ≤ (w2 y - 1) ^ 2 :=
    trace_sub_one_mul_self_le hS₂.inv hS₂tr
  have hcs := trace_mul_le_of_trace_sq_le hM hN
    (w2_sub_one_nonneg hx) (w2_sub_one_nonneg hy) hNa hMb
  linarith

/-- Inverse of an orthogonally conjugated spike matrix
$(Q\,\mathrm{spikeDiag}(i_0, \mathrm{val})\,Q^\top)^{-1} =
Q\,\mathrm{spikeDiag}(i_0, \mathrm{val}^{-1})\,Q^\top$ for $Q \in O(n)$ and $\mathrm{val} \ne 0$. -/
theorem inv_mul_spikeDiag_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n) {val : ℝ}
    (hval : val ≠ 0) :
    (Q * spikeDiag i₀ val * Qᵀ)⁻¹ = Q * spikeDiag i₀ val⁻¹ * Qᵀ := by
  refine inv_eq_right_inv ?_
  calc (Q * spikeDiag i₀ val * Qᵀ) * (Q * spikeDiag i₀ val⁻¹ * Qᵀ)
      = Q * spikeDiag i₀ val * (Qᵀ * Q) * spikeDiag i₀ val⁻¹ * Qᵀ := by
        simp only [mul_assoc]
    _ = Q * (spikeDiag i₀ val * spikeDiag i₀ val⁻¹) * Qᵀ := by
        simp only [transpose_mul_of_mem_orthogonalGroup hQ, mul_one, mul_assoc]
    _ = 1 := by
        rw [spikeDiag_mul_spikeDiag, mul_inv_cancel₀ hval, spikeDiag_one, mul_one,
          mul_transpose_of_mem_orthogonalGroup hQ]

private lemma spikeDiag_sub_one {n : Type*} [DecidableEq n] (i₀ : n) (u : ℝ) :
    spikeDiag i₀ u - 1 =
      (u - 1) • Matrix.diagonal (fun i ↦ if i = i₀ then (1 : ℝ) else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = i₀ <;> simp [spikeDiag, hi]
  · simp [spikeDiag, hij]

private lemma mul_spikeDiag_mul_transpose_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ : n) (u : ℝ) :
    Q * spikeDiag i₀ u * Qᵀ - 1 =
      (u - 1) • (Q * Matrix.diagonal (fun i ↦ if i = i₀ then (1 : ℝ) else 0) * Qᵀ) := by
  calc Q * spikeDiag i₀ u * Qᵀ - 1
      = Q * spikeDiag i₀ u * Qᵀ - Q * 1 * Qᵀ := by
        rw [mul_one, mul_transpose_of_mem_orthogonalGroup hQ]
    _ = Q * (spikeDiag i₀ u - 1) * Qᵀ := by
        rw [← sub_mul, ← mul_sub]
    _ = (u - 1) • (Q * Matrix.diagonal (fun i ↦ if i = i₀ then (1 : ℝ) else 0) * Qᵀ) := by
        rw [spikeDiag_sub_one, Matrix.mul_smul, Matrix.smul_mul]

/-- **Lemma B.1 equality characterization for $x > 0$ and $y > 0$
(`\label{lem_MaxSigmaFun}`, `appendix/MaxSigmaFun.tex:15-23`)**:
when $x > 0$ and $y > 0$, under the constraints of Lemma B.1,
$-\log(\det(\Sigma_2^{-1})\det\Sigma_1) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1) - n = F(x, y)$
holds if and only if there exist $Q \in O(n)$ and $i_0 \in n$ such that
$\Sigma_1 = Q\,\mathrm{spikeDiag}(i_0, w_2(x))\,Q^\top$ and
$\Sigma_2 = Q\,\mathrm{spikeDiag}(i_0, w_2(y)^{-1})\,Q^\top$. -/
theorem neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos
    {n : Type*} [Fintype n] [DecidableEq n]
    {S₁ S₂ : Matrix n n ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hS₁tr : -Real.log S₁.det + S₁.trace = Fintype.card n + x)
    (hS₂tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card n + y) :
    -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card n = auxF x y ↔
      ∃ Q ∈ Matrix.orthogonalGroup n ℝ, ∃ i₀ : n,
        S₁ = Q * spikeDiag i₀ (w2 x) * Qᵀ ∧
        S₂ = Q * spikeDiag i₀ (w2 y)⁻¹ * Qᵀ := by
  rw [neg_log_det_add_trace_mul_sub_eq hS₁ hS₂ hS₁tr hS₂tr, auxF_def]
  set M := S₂⁻¹ - 1
  set N := S₁ - 1
  set a := w2 x - 1
  set b := w2 y - 1
  have ha : 0 < a := w2_sub_one_pos hx
  have hb : 0 < b := w2_sub_one_pos hy
  have hM : M.IsHermitian := hS₂.inv.isHermitian.sub isHermitian_one
  have hN : N.IsHermitian := hS₁.isHermitian.sub isHermitian_one
  have hNa : (N * N).trace ≤ a ^ 2 := trace_sub_one_mul_self_le hS₁ hS₁tr
  have hMb : (M * M).trace ≤ b ^ 2 := trace_sub_one_mul_self_le hS₂.inv hS₂tr
  constructor
  · intro heq
    have htr_eq : (M * N).trace = a * b := by linarith
    have hid := frobenius_deficit_identity hM hN a b
    rw [htr_eq, sub_self, mul_zero] at hid
    have h1 : 0 ≤ b ^ 2 * (a ^ 2 - (N * N).trace) :=
      mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hNa)
    have h2 : 0 ≤ a ^ 2 * (b ^ 2 - (M * M).trace) :=
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hMb)
    have h3 : 0 ≤ ∑ i, ∑ j, (b * N i j - a * M i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hN_sq_eq : (N * N).trace = a ^ 2 := by
      have hb_term : b ^ 2 * (a ^ 2 - (N * N).trace) = 0 := by linarith
      have hsub0 := (mul_eq_zero.mp hb_term).resolve_left (sq_pos_of_pos hb).ne'
      linarith
    have hsum_sq0 : ∑ i, ∑ j, (b * N i j - a * M i j) ^ 2 = 0 := by linarith
    have hprop : ∀ i j, b * N i j = a * M i j := by
      intro i j
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (b * N k l - a * M k l)).mp
        hsum_sq0 i (Finset.mem_univ i)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun l _ ↦ sq_nonneg (b * N i l - a * M i l)).mp hi0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij0)
    obtain ⟨Q, hQ, i₀, hS₁_eq⟩ :=
      exists_eq_spikeDiag_of_trace_sub_one_mul_self_eq hS₁ hx hS₁tr hN_sq_eq
    set E : Matrix n n ℝ :=
      Q * Matrix.diagonal (fun i ↦ if i = i₀ then (1 : ℝ) else 0) * Qᵀ
    have hN_eq : N = a • E := by
      dsimp [N, a, E]; rw [hS₁_eq]
      exact mul_spikeDiag_mul_transpose_sub_one hQ i₀ (w2 x)
    have hM_eq : M = b • E := by
      ext i j
      have hij := hprop i j
      rw [hN_eq] at hij
      simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
      exact mul_left_cancel₀ ha.ne' (by linarith)
    have hS₂_inv_eq : S₂⁻¹ = Q * spikeDiag i₀ (w2 y) * Qᵀ :=
      sub_left_inj.mp (hM_eq.trans (mul_spikeDiag_mul_transpose_sub_one hQ i₀ (w2 y)).symm)
    have hS₂_eq : S₂ = Q * spikeDiag i₀ (w2 y)⁻¹ * Qᵀ := by
      let _ : Invertible S₂ := hS₂.isUnit.invertible
      calc S₂ = (S₂⁻¹)⁻¹ := (Matrix.inv_inv_of_invertible S₂).symm
        _ = (Q * spikeDiag i₀ (w2 y) * Qᵀ)⁻¹ := by rw [hS₂_inv_eq]
        _ = Q * spikeDiag i₀ (w2 y)⁻¹ * Qᵀ :=
          inv_mul_spikeDiag_mul_transpose hQ i₀ (w2_pos hy.le).ne'
    exact ⟨Q, hQ, i₀, hS₁_eq, hS₂_eq⟩
  · rintro ⟨Q, hQ, i₀, hS₁_eq, hS₂_eq⟩
    have hS₂_inv_eq : S₂⁻¹ = Q * spikeDiag i₀ (w2 y) * Qᵀ := by
      rw [hS₂_eq, inv_mul_spikeDiag_mul_transpose hQ i₀ (inv_ne_zero (w2_pos hy.le).ne'), inv_inv]
    set D₀ : Matrix n n ℝ := Matrix.diagonal fun i ↦ if i = i₀ then (1 : ℝ) else 0
    have hD₀_sq : D₀ * D₀ = D₀ := by
      dsimp [D₀]; rw [diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> ring
    have hD₀_tr : D₀.trace = 1 := by dsimp [D₀]; rw [trace_diagonal]; simp
    set E : Matrix n n ℝ := Q * D₀ * Qᵀ
    have hE_sq : E * E = E := by
      dsimp [E]
      calc (Q * D₀ * Qᵀ) * (Q * D₀ * Qᵀ)
          = Q * D₀ * (Qᵀ * Q) * D₀ * Qᵀ := by simp only [mul_assoc]
        _ = Q * (D₀ * D₀) * Qᵀ := by
          simp only [transpose_mul_of_mem_orthogonalGroup hQ, mul_one, mul_assoc]
        _ = E := by rw [hD₀_sq]
    have hN_eq : N = a • E := by
      dsimp [N, a, E, D₀]; rw [hS₁_eq]
      exact mul_spikeDiag_mul_transpose_sub_one hQ i₀ (w2 x)
    have hM_eq : M = b • E := by
      dsimp [M, b, E, D₀]; rw [hS₂_inv_eq]
      exact mul_spikeDiag_mul_transpose_sub_one hQ i₀ (w2 y)
    have htr_MN : (M * N).trace = a * b := by
      rw [hM_eq, hN_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE_sq, trace_smul,
        trace_orthogonal_conj hQ, hD₀_tr, smul_eq_mul, mul_one, mul_comm]
    linarith

/-- Reindexing the spike position from $i_1$ to any prescribed $i_0$ via column swap on
$Q \in O(n)$. -/
theorem exists_orthogonal_spikeDiag_at {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (i₀ i₁ : n) :
    ∃ Q' ∈ Matrix.orthogonalGroup n ℝ,
      ∀ val : ℝ, Q * spikeDiag i₁ val * Qᵀ = Q' * spikeDiag i₀ val * Q'ᵀ := by
  let σ : n ≃ n := Equiv.swap i₀ i₁
  let Q' : Matrix n n ℝ := Q.submatrix id σ
  have hQ' : Q' ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext j k
    simp only [Q', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp σ (fun l ↦ Q j l * Q k l)]
    exact congr_fun (congr_fun (mul_transpose_of_mem_orthogonalGroup hQ) j) k
  have hmul_diag : ∀ (M : Matrix n n ℝ) (d : n → ℝ) (r c : n),
      (M * Matrix.diagonal d * Mᵀ) r c = ∑ l, M r l * d l * M c l := by
    intro M d r c
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  refine ⟨Q', hQ', fun val ↦ ?_⟩
  ext j k
  rw [spikeDiag_def, spikeDiag_def, hmul_diag, hmul_diag]
  simp only [Q', Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp σ (fun l ↦ Q j l * (if l = i₁ then val else 1) * Q k l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hiff : σ l = i₁ ↔ l = i₀ := by
    dsimp [σ]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  rw [if_congr hiff rfl rfl]

/-- **Lemma B.1 equality characterization at a fixed first index $i_0 \in n$**:
for $x > 0$ and $y > 0$, equality holds in Lemma B.1 if and only if there exists
$Q \in O(n)$ such that $\Sigma_1 = Q\,\mathrm{spikeDiag}(i_0, w_2(x))\,Q^\top$ and
$\Sigma_2 = Q\,\mathrm{spikeDiag}(i_0, w_2(y)^{-1})\,Q^\top$. -/
theorem neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos_at
    {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n)
    {S₁ S₂ : Matrix n n ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hS₁tr : -Real.log S₁.det + S₁.trace = Fintype.card n + x)
    (hS₂tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card n + y) :
    -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card n = auxF x y ↔
      ∃ Q ∈ Matrix.orthogonalGroup n ℝ,
        S₁ = Q * spikeDiag i₀ (w2 x) * Qᵀ ∧
        S₂ = Q * spikeDiag i₀ (w2 y)⁻¹ * Qᵀ := by
  rw [neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos hS₁ hS₂ hx hy hS₁tr hS₂tr]
  constructor
  · rintro ⟨Q, hQ, i₁, h1, h2⟩
    obtain ⟨Q', hQ', hswap⟩ := exists_orthogonal_spikeDiag_at hQ i₀ i₁
    exact ⟨Q', hQ', h1.trans (hswap (w2 x)), h2.trans (hswap (w2 y)⁻¹)⟩
  · rintro ⟨Q, hQ, h1, h2⟩
    exact ⟨Q, hQ, i₀, h1, h2⟩

/-- **Single-zero boundary counterexample for the unguarded iff in Lemma B.1
(`README.md#formalization-notes`)**:
for $n = \mathrm{Fin}\,2$, $x = 0$, $y = 1$, $\Sigma_1 = I_2$, and
$\Sigma_2 = w_2(1/2)^{-1} I_2$, both matrices are positive definite and satisfy the trace-log-det
constraints with $x = 0$ and $y = 1$, and
$-\log(\det(\Sigma_2^{-1})\det\Sigma_1) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1) - 2 = F(0, 1) = 1$,
yet $\Sigma_2$ is not of the rank-one spike form
$Q\,\mathrm{spikeDiag}(i_0, w_2(1)^{-1})\,Q^\top$ for any $Q \in O(2)$ and $i_0 \in \mathrm{Fin}\,2$
(both eigenvalues of $\Sigma_2$ equal $w_2(1/2)^{-1} \ne 1$). -/
theorem counterexample_lem_MaxSigmaFun_zero_x :
    ∃ (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ),
      0 ≤ x ∧ 0 ≤ y ∧
      S₁.PosDef ∧ S₂.PosDef ∧
      -Real.log S₁.det + S₁.trace = Fintype.card (Fin 2) + x ∧
      -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card (Fin 2) + y ∧
      -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace - Fintype.card (Fin 2) = auxF x y ∧
      ¬(∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ i₀ : Fin 2,
          S₁ = Q * spikeDiag i₀ (w2 x) * Qᵀ ∧
          S₂ = Q * spikeDiag i₀ (w2 y)⁻¹ * Qᵀ) := by
  let c : ℝ := w2 (1 / 2)
  have hc_gt1 : 1 < c := one_lt_w2 (by norm_num)
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ c⁻¹
  have hS₁ : S₁.PosDef := PosDef.one
  have hS₂ : S₂.PosDef := by
    dsimp [S₂]; rw [posDef_diagonal_iff]; intro _; exact inv_pos.mpr hc_pos
  have hS₂_inv : S₂⁻¹ = Matrix.diagonal fun _ ↦ c := by
    refine inv_eq_right_inv ?_
    dsimp [S₂]; rw [diagonal_mul_diagonal]
    ext i j; simp [Matrix.one_apply, inv_mul_cancel₀ hc_pos.ne']
  have hS₁_tr : -Real.log S₁.det + S₁.trace = Fintype.card (Fin 2) + 0 := by simp [S₁]
  have hS₂_tr : -Real.log (S₂⁻¹).det + (S₂⁻¹).trace = Fintype.card (Fin 2) + 1 := by
    rw [hS₂_inv, det_diagonal, trace_diagonal]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Fintype.card_fin]
    have hlog : Real.log (c * c) = 2 * (c - (1 + 1 / 2)) := by
      rw [Real.log_mul hc_pos.ne' hc_pos.ne',
        show c = w2 (1 / 2) by rfl, log_w2 (by norm_num)]
      ring
    rw [hlog]; ring
  have hobj : -Real.log ((S₂⁻¹).det * S₁.det) + (S₂⁻¹ * S₁).trace -
      Fintype.card (Fin 2) = auxF 0 1 := by
    have hS₁_det : S₁.det = 1 := det_one
    have hmul : S₂⁻¹ * S₁ = S₂⁻¹ := mul_one _
    rw [hS₁_det, mul_one, hmul, auxF_zero_left]
    linarith
  have hnot_spike : ¬(∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∃ i₀ : Fin 2,
      S₁ = Q * spikeDiag i₀ (w2 0) * Qᵀ ∧
      S₂ = Q * spikeDiag i₀ (w2 1)⁻¹ * Qᵀ) := by
    rintro ⟨Q, hQ, i₀, _, hS₂_spike⟩
    have htr := congrArg Matrix.trace hS₂_spike
    rw [trace_orthogonal_conj hQ, spikeDiag_trace] at htr
    have htr_S₂ : S₂.trace = c⁻¹ + c⁻¹ := by dsimp [S₂]; rw [trace_diagonal, Fin.sum_univ_two]
    rw [htr_S₂, Fintype.card_fin, Nat.cast_ofNat] at htr
    have hdet := congrArg Matrix.det hS₂_spike
    rw [det_orthogonal_conj hQ, spikeDiag_det] at hdet
    have hdet_S₂ : S₂.det = c⁻¹ * c⁻¹ := by dsimp [S₂]; rw [det_diagonal, Fin.prod_univ_two]
    rw [hdet_S₂] at hdet
    have hsq0 : (c⁻¹ - 1) ^ 2 = 0 := by linarith
    have hcinv1 : c⁻¹ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hc1 : c = 1 := inv_eq_one.mp hcinv1
    linarith
  exact ⟨S₁, S₂, 0, 1, le_rfl, zero_le_one, hS₁, hS₂, hS₁_tr, hS₂_tr, hobj, hnot_spike⟩

end Papers.arxiv_2602_02577

end

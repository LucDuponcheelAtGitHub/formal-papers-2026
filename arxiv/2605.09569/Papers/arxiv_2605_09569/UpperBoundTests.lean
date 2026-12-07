module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09569.Model
public import Papers.arxiv_2605_09569.TruncatedChiSq

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic

/-!
# Upper-Bound Test Procedures and Risk Bounds for Submatrix Detection

Constituent and aggregated tests of Section 3 (`arXiv:2605.09569v2`), reusable Type I / Type II
error bounds (including superset alternatives), and Appendix B risk lemmas with transpose duals
(`\ref{lem:linear-test}`, `\ref{lem_maxlinear_test}`, `\ref{lem:linear-trunc-test}`,
`\ref{lem:max-trunc-test}`).

## Main declarations

* Statistics & thresholds: `truncChiSqStat₁`, `truncChiSqStat₂`, `maxTruncChiSqStat₁`,
  `maxTruncChiSqStat₂`, `maxLinStat₁`, `maxLinStat₂`, `tauTruncChiSq₁`, `tauTruncChiSq₂`,
  `tauMaxTruncChiSq₁`, `tauMaxTruncChiSq₂`.
* Tests: `truncChiSqTest₁`, `truncChiSqTest₁Ge`, `truncChiSqTest₂`, `truncChiSqTest₂Ge`,
  `maxTruncChiSqTest₁`, `maxTruncChiSqTest₁Ge`, `maxTruncChiSqTest₂`, `maxTruncChiSqTest₂Ge`,
  `linTest`, `maxLinTest₁`, `maxLinTest₂`, `deltaA`, `deltaB`, `deltaC`, `deltaD`,
  `deltaStarZero`, `deltaStar`.
* Error bounds & Appendix B: `prob_linTest_null_le`, `prob_linTest_alt_le`,
  `prob_maxLinTest₁_null_le`, `prob_maxLinTest₁_alt_le_of_superset`,
  `prob_truncChiSqTest₁_ge_null_le`, `prob_truncChiSqTest₁_alt_le`,
  `prob_maxTruncChiSqTest₁_ge_null_le`, `prob_maxTruncChiSqTest₁_alt_le_of_superset`,
  `lem_linear_test`, `lem_maxlinear_test`, `lem_maxlinear_test_paper`, `lem_maxlinear_test₂`,
  `lem_linear_trunc_test`, `lem_linear_trunc_test₂`, `lem_max_trunc_test`,
  `lem_max_trunc_test_choose`, `lem_max_trunc_test₂`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_09569

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

/-! ### Helper Measurability and Combinatorial Lemmas -/

private lemma measurable_finset_sup' {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable fun x ↦ s.sup' hs (fun b ↦ f b x) := by
  classical revert hs hf
  induction s using Finset.cons_induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    intro hs hf; rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact (funext fun x ↦ by simp : (fun x ↦ (Finset.cons a ∅ ha).sup' hs (f · x)) = f a) ▸
        hf a (Finset.mem_cons_self a _)
    · exact (funext fun x ↦ by rw [Finset.sup'_cons hs'] :
        (fun x ↦ (Finset.cons a s ha).sup' hs (f · x)) = fun x ↦ max (f a x) (s.sup' hs' (f · x))) ▸
        (hf a (Finset.mem_cons_self a _)).max (ih hs' fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma measurable_powersetCard_sup' {d₁ d₂ s₁ : ℕ}
    (f : Finset (Fin d₁) → Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) (hf : ∀ J₁, Measurable (f J₁)) :
    Measurable fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦
      if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty then
        ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦ f J₁ Y else 0 := by
  by_cases hne : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty
  · have heq : (fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦
        if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty then
          ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦ f J₁ Y else 0) =
        fun Y ↦ ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' hne fun J₁ ↦ f J₁ Y :=
      funext fun Y ↦ by simp only [hne, ↓reduceDIte]
    exact heq ▸ measurable_finset_sup' _ hne _ fun J₁ _ ↦ hf J₁
  · have heq : (fun Y : Matrix (Fin d₁) (Fin d₂) ℝ ↦
        if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty then
          ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦ f J₁ Y else 0) =
        fun _ ↦ 0 := funext fun Y ↦ by simp only [hne, ↓reduceDIte]
    exact heq ▸ measurable_const

private lemma log_exp_mul_choose_ge_one {d s : ℕ} (hsd : s ≤ d) :
    1 ≤ Real.log (Real.exp 1 * d.choose s) := by
  have hpos : (1 : ℝ) ≤ d.choose s := by exact_mod_cast Nat.choose_pos hsd
  simpa using Real.log_le_log (Real.exp_pos 1) (le_mul_of_one_le_right (Real.exp_pos 1).le hpos)

private lemma indicator_gt_one_iff {α : Type*} (f : α → ℝ) (h : ℝ) (x : α) :
    {y | h < f y}.indicator (1 : α → ℝ) x = 1 ↔ h < f x := by
  classical rw [Set.indicator_apply]; split_ifs <;> simp_all
private lemma indicator_gt_zero_iff {α : Type*} (f : α → ℝ) (h : ℝ) (x : α) :
    {y | h < f y}.indicator (1 : α → ℝ) x = 0 ↔ f x ≤ h := by
  classical rw [Set.indicator_apply]; split_ifs <;> simp_all
private lemma indicator_ge_one_iff {α : Type*} (f : α → ℝ) (h : ℝ) (x : α) :
    {y | h ≤ f y}.indicator (1 : α → ℝ) x = 1 ↔ h ≤ f x := by
  classical rw [Set.indicator_apply]; split_ifs <;> simp_all
private lemma indicator_ge_zero_iff {α : Type*} (f : α → ℝ) (h : ℝ) (x : α) :
    {y | h ≤ f y}.indicator (1 : α → ℝ) x = 0 ↔ f x < h := by
  classical rw [Set.indicator_apply]; split_ifs <;> simp_all

@[fun_prop] lemma measurable_totalMeanStat {d₁ d₂ : ℕ} :
    Measurable (totalMeanStat : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) :=
  (funext totalMeanStat_apply : (totalMeanStat : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) = _) ▸
    (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      Matrix.measurable_apply).const_mul _

@[fun_prop] lemma measurable_submatrixLinearStat {d₁ d₂ : ℕ} (J₁ : Finset (Fin d₁)) :
    Measurable (submatrixLinearStat J₁ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) :=
  (funext (submatrixLinearStat_apply J₁) :
    (submatrixLinearStat J₁ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ) = _) ▸
    (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      Matrix.measurable_apply).const_mul _

/-! ### Test Statistics, Thresholds, Binary Tests, and Aggregated Tests -/
section StatisticsAndTests
section TruncChiSqAndLinear
variable {d₁ d₂ : ℕ}

/-- Column-averaged truncated $\chi^2$ statistic $t_{\mathrm{trunc}-\chi^2, 1}$. -/
noncomputable def truncChiSqStat₁ (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean Finset.univ j Y)
lemma truncChiSqStat₁_def (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqStat₁ τ Y =
      ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean Finset.univ j Y) := (rfl)
@[fun_prop] lemma measurable_truncChiSqStat₁ (τ : ℝ) :
    Measurable (truncChiSqStat₁ (d₁ := d₁) (d₂ := d₂) τ) :=
  (funext (truncChiSqStat₁_def τ) : truncChiSqStat₁ (d₁ := d₁) (d₂ := d₂) τ = _) ▸
    Finset.measurable_sum _ fun j _ ↦
      (measurable_truncSqTerm τ).comp (measurable_submatrixColMean Finset.univ j)

/-- Row-averaged truncated $\chi^2$ statistic $t_{\mathrm{trunc}-\chi^2, 2}$. -/
noncomputable def truncChiSqStat₂ (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  truncChiSqStat₁ τ Yᵀ
lemma truncChiSqStat₂_def (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqStat₂ τ Y = truncChiSqStat₁ τ Yᵀ := (rfl)
lemma truncChiSqStat₂_apply (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqStat₂ τ Y = ∑ i : Fin d₁, truncSqTerm τ (submatrixRowMean i Finset.univ Y) := by
  simp only [truncChiSqStat₂_def, truncChiSqStat₁_def,
    submatrixRowMean_eq_submatrixColMean_transpose]
@[fun_prop] lemma measurable_truncChiSqStat₂ (τ : ℝ) :
    Measurable (truncChiSqStat₂ (d₁ := d₁) (d₂ := d₂) τ) :=
  (measurable_truncChiSqStat₁ τ).comp (by fun_prop)

/-- Truncated $\chi^2$ test $\Delta_{\mathrm{trunc}-\chi^2, 1}^h$ ($> h$). -/
noncomputable def truncChiSqTest₁ (τ h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  {Y | h < truncChiSqStat₁ τ Y}.indicator 1
lemma truncChiSqTest₁_def (τ h : ℝ) :
    truncChiSqTest₁ (d₁ := d₁) (d₂ := d₂) τ h = {Y | h < truncChiSqStat₁ τ Y}.indicator 1 := (rfl)
lemma isBinaryTest_truncChiSqTest₁ (τ h : ℝ) :
    IsBinaryTest (truncChiSqTest₁ (d₁ := d₁) (d₂ := d₂) τ h) :=
  isBinaryTest_indicator_one (measurableSet_lt measurable_const (measurable_truncChiSqStat₁ τ))
@[fun_prop] lemma measurable_truncChiSqTest₁ (τ h : ℝ) :
    Measurable (truncChiSqTest₁ (d₁ := d₁) (d₂ := d₂) τ h) :=
  (isBinaryTest_truncChiSqTest₁ τ h).measurable
@[simp, grind =] lemma truncChiSqTest₁_eq_one_iff (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqTest₁ τ h Y = 1 ↔ h < truncChiSqStat₁ τ Y := indicator_gt_one_iff _ _ _
@[simp, grind =] lemma truncChiSqTest₁_eq_zero_iff (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqTest₁ τ h Y = 0 ↔ truncChiSqStat₁ τ Y ≤ h := indicator_gt_zero_iff _ _ _

/-- Non-strict truncated $\chi^2$ test ($\ge h$). -/
noncomputable def truncChiSqTest₁Ge (τ h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  {Y | h ≤ truncChiSqStat₁ τ Y}.indicator 1
lemma truncChiSqTest₁Ge_def (τ h : ℝ) :
    truncChiSqTest₁Ge (d₁ := d₁) (d₂ := d₂) τ h =
      {Y | h ≤ truncChiSqStat₁ τ Y}.indicator 1 := (rfl)
lemma isBinaryTest_truncChiSqTest₁Ge (τ h : ℝ) :
    IsBinaryTest (truncChiSqTest₁Ge (d₁ := d₁) (d₂ := d₂) τ h) :=
  isBinaryTest_indicator_one (measurableSet_le measurable_const (measurable_truncChiSqStat₁ τ))
@[fun_prop] lemma measurable_truncChiSqTest₁Ge (τ h : ℝ) :
    Measurable (truncChiSqTest₁Ge (d₁ := d₁) (d₂ := d₂) τ h) :=
  (isBinaryTest_truncChiSqTest₁Ge τ h).measurable
@[simp, grind =] lemma truncChiSqTest₁Ge_eq_one_iff (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqTest₁Ge τ h Y = 1 ↔ h ≤ truncChiSqStat₁ τ Y := indicator_ge_one_iff _ _ _
@[simp, grind =] lemma truncChiSqTest₁Ge_eq_zero_iff (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    truncChiSqTest₁Ge τ h Y = 0 ↔ truncChiSqStat₁ τ Y < h := indicator_ge_zero_iff _ _ _

/-- Transpose-dual truncated $\chi^2$ test $\Delta_{\mathrm{trunc}-\chi^2, 2}^h$. -/
noncomputable def truncChiSqTest₂ (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  truncChiSqTest₁ τ h Yᵀ
lemma truncChiSqTest₂_def (τ h : ℝ) :
    truncChiSqTest₂ (d₁ := d₁) (d₂ := d₂) τ h = fun Y ↦ truncChiSqTest₁ τ h Yᵀ := (rfl)
lemma isBinaryTest_truncChiSqTest₂ (τ h : ℝ) :
    IsBinaryTest (truncChiSqTest₂ (d₁ := d₁) (d₂ := d₂) τ h) :=
  isBinaryTest_comp_transpose (isBinaryTest_truncChiSqTest₁ τ h)
@[fun_prop] lemma measurable_truncChiSqTest₂ (τ h : ℝ) :
    Measurable (truncChiSqTest₂ (d₁ := d₁) (d₂ := d₂) τ h) :=
  (isBinaryTest_truncChiSqTest₂ τ h).measurable

/-- Non-strict transpose-dual truncated $\chi^2$ test ($\ge h$). -/
noncomputable def truncChiSqTest₂Ge (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  truncChiSqTest₁Ge τ h Yᵀ
lemma truncChiSqTest₂Ge_def (τ h : ℝ) :
    truncChiSqTest₂Ge (d₁ := d₁) (d₂ := d₂) τ h = fun Y ↦ truncChiSqTest₁Ge τ h Yᵀ := (rfl)
lemma isBinaryTest_truncChiSqTest₂Ge (τ h : ℝ) :
    IsBinaryTest (truncChiSqTest₂Ge (d₁ := d₁) (d₂ := d₂) τ h) :=
  isBinaryTest_comp_transpose (isBinaryTest_truncChiSqTest₁Ge τ h)
@[fun_prop] lemma measurable_truncChiSqTest₂Ge (τ h : ℝ) :
    Measurable (truncChiSqTest₂Ge (d₁ := d₁) (d₂ := d₂) τ h) :=
  (isBinaryTest_truncChiSqTest₂Ge τ h).measurable

/-- Bonferroni-corrected truncated $\chi^2$ statistic $t_{\mathrm{max-trunc}-\chi^2, 1}$. -/
noncomputable def maxTruncChiSqStat₁ (s₁ : ℕ) (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty then
    ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦
      ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) else 0
lemma maxTruncChiSqStat₁_def (s₁ : ℕ) (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxTruncChiSqStat₁ s₁ τ Y = if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty
      then ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦
        ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) else 0 := (rfl)
lemma maxTruncChiSqStat₁_eq_sup' {s₁ : ℕ} (hsd : s₁ ≤ d₁) (τ : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : maxTruncChiSqStat₁ s₁ τ Y =
      ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup'
        (Finset.powersetCard_nonempty.mpr
          (hsd.trans_eq (Finset.card_univ.trans (Fintype.card_fin d₁)).symm))
        fun J₁ ↦ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) := by
  rw [maxTruncChiSqStat₁_def]; split_ifs with h
  · rfl
  · exact absurd (Finset.powersetCard_nonempty.mpr (by simpa using hsd)) h
lemma sum_truncSqTerm_le_maxTruncChiSqStat₁ {s₁ : ℕ} {J₁ : Finset (Fin d₁)} (hJ₁ : J₁.card = s₁)
    (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) ≤ maxTruncChiSqStat₁ s₁ τ Y := by
  rw [maxTruncChiSqStat₁_eq_sup' (hJ₁ ▸ by simpa using Finset.card_le_univ J₁)]
  exact Finset.le_sup' (fun J ↦ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J j Y))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J₁, hJ₁⟩)
lemma lt_maxTruncChiSqStat₁_iff {s₁ : ℕ} (hsd : s₁ ≤ d₁) (τ h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : h < maxTruncChiSqStat₁ s₁ τ Y ↔ ∃ J₁ ∈
      (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
        h < ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) := by
  rw [maxTruncChiSqStat₁_eq_sup' hsd, Finset.lt_sup'_iff]
lemma le_maxTruncChiSqStat₁_iff {s₁ : ℕ} (hsd : s₁ ≤ d₁) (τ h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : h ≤ maxTruncChiSqStat₁ s₁ τ Y ↔ ∃ J₁ ∈
      (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
        h ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) := by
  rw [maxTruncChiSqStat₁_eq_sup' hsd, Finset.le_sup'_iff]
@[fun_prop] lemma measurable_maxTruncChiSqStat₁ (s₁ : ℕ) (τ : ℝ) :
    Measurable (maxTruncChiSqStat₁ (d₁ := d₁) (d₂ := d₂) s₁ τ) :=
  (funext (maxTruncChiSqStat₁_def s₁ τ) : maxTruncChiSqStat₁ (d₁ := d₁) (d₂ := d₂) s₁ τ = _) ▸
    measurable_powersetCard_sup' _ fun J₁ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_truncSqTerm τ).comp (measurable_submatrixColMean J₁ j)

/-- Transpose-dual Bonferroni truncated $\chi^2$ statistic $t_{\mathrm{max-trunc}-\chi^2, 2}$. -/
noncomputable def maxTruncChiSqStat₂ (s₂ : ℕ) (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  maxTruncChiSqStat₁ s₂ τ Yᵀ
lemma maxTruncChiSqStat₂_def (s₂ : ℕ) (τ : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxTruncChiSqStat₂ s₂ τ Y = maxTruncChiSqStat₁ s₂ τ Yᵀ := (rfl)
@[fun_prop] lemma measurable_maxTruncChiSqStat₂ (s₂ : ℕ) (τ : ℝ) :
    Measurable (maxTruncChiSqStat₂ (d₁ := d₁) (d₂ := d₂) s₂ τ) :=
  (measurable_maxTruncChiSqStat₁ s₂ τ).comp (by fun_prop)

/-- Bonferroni truncated $\chi^2$ test $\Delta_{\mathrm{max-trunc}-\chi^2, 1}^h$. -/
noncomputable def maxTruncChiSqTest₁ (s₁ : ℕ) (τ h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  {Y | h < maxTruncChiSqStat₁ s₁ τ Y}.indicator 1
lemma maxTruncChiSqTest₁_def (s₁ : ℕ) (τ h : ℝ) : maxTruncChiSqTest₁ (d₁ := d₁) (d₂ := d₂) s₁ τ h =
    {Y | h < maxTruncChiSqStat₁ s₁ τ Y}.indicator 1 := (rfl)
lemma isBinaryTest_maxTruncChiSqTest₁ (s₁ : ℕ) (τ h : ℝ) :
    IsBinaryTest (maxTruncChiSqTest₁ (d₁ := d₁) (d₂ := d₂) s₁ τ h) :=
  isBinaryTest_indicator_one
    (measurableSet_lt measurable_const (measurable_maxTruncChiSqStat₁ s₁ τ))
@[fun_prop] lemma measurable_maxTruncChiSqTest₁ (s₁ : ℕ) (τ h : ℝ) :
    Measurable (maxTruncChiSqTest₁ (d₁ := d₁) (d₂ := d₂) s₁ τ h) :=
  (isBinaryTest_maxTruncChiSqTest₁ s₁ τ h).measurable
@[simp, grind =] lemma maxTruncChiSqTest₁_eq_one_iff (s₁ : ℕ) (τ h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxTruncChiSqTest₁ s₁ τ h Y = 1 ↔ h < maxTruncChiSqStat₁ s₁ τ Y := indicator_gt_one_iff _ _ _
@[simp, grind =] lemma maxTruncChiSqTest₁_eq_zero_iff (s₁ : ℕ) (τ h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxTruncChiSqTest₁ s₁ τ h Y = 0 ↔ maxTruncChiSqStat₁ s₁ τ Y ≤ h := indicator_gt_zero_iff _ _ _

/-- Non-strict Bonferroni truncated $\chi^2$ test ($\ge h$). -/
noncomputable def maxTruncChiSqTest₁Ge (s₁ : ℕ) (τ h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  {Y | h ≤ maxTruncChiSqStat₁ s₁ τ Y}.indicator 1
lemma maxTruncChiSqTest₁Ge_def (s₁ : ℕ) (τ h : ℝ) :
    maxTruncChiSqTest₁Ge (d₁ := d₁) (d₂ := d₂) s₁ τ h =
      {Y | h ≤ maxTruncChiSqStat₁ s₁ τ Y}.indicator 1 := (rfl)
lemma isBinaryTest_maxTruncChiSqTest₁Ge (s₁ : ℕ) (τ h : ℝ) :
    IsBinaryTest (maxTruncChiSqTest₁Ge (d₁ := d₁) (d₂ := d₂) s₁ τ h) :=
  isBinaryTest_indicator_one
    (measurableSet_le measurable_const (measurable_maxTruncChiSqStat₁ s₁ τ))
@[fun_prop] lemma measurable_maxTruncChiSqTest₁Ge (s₁ : ℕ) (τ h : ℝ) :
    Measurable (maxTruncChiSqTest₁Ge (d₁ := d₁) (d₂ := d₂) s₁ τ h) :=
  (isBinaryTest_maxTruncChiSqTest₁Ge s₁ τ h).measurable
@[simp, grind =] lemma maxTruncChiSqTest₁Ge_eq_one_iff (s₁ : ℕ) (τ h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxTruncChiSqTest₁Ge s₁ τ h Y = 1 ↔ h ≤ maxTruncChiSqStat₁ s₁ τ Y := indicator_ge_one_iff _ _ _
@[simp, grind =] lemma maxTruncChiSqTest₁Ge_eq_zero_iff (s₁ : ℕ) (τ h : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxTruncChiSqTest₁Ge s₁ τ h Y = 0 ↔ maxTruncChiSqStat₁ s₁ τ Y < h := indicator_ge_zero_iff _ _ _

/-- Transpose-dual Bonferroni truncated $\chi^2$ test $\Delta_{\mathrm{max-trunc}-\chi^2, 2}^h$. -/
noncomputable def maxTruncChiSqTest₂ (s₂ : ℕ) (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  maxTruncChiSqTest₁ s₂ τ h Yᵀ
lemma maxTruncChiSqTest₂_def (s₂ : ℕ) (τ h : ℝ) :
    maxTruncChiSqTest₂ (d₁ := d₁) (d₂ := d₂) s₂ τ h = fun Y ↦ maxTruncChiSqTest₁ s₂ τ h Yᵀ := (rfl)
lemma isBinaryTest_maxTruncChiSqTest₂ (s₂ : ℕ) (τ h : ℝ) :
    IsBinaryTest (maxTruncChiSqTest₂ (d₁ := d₁) (d₂ := d₂) s₂ τ h) :=
  isBinaryTest_comp_transpose (isBinaryTest_maxTruncChiSqTest₁ s₂ τ h)
@[fun_prop] lemma measurable_maxTruncChiSqTest₂ (s₂ : ℕ) (τ h : ℝ) :
    Measurable (maxTruncChiSqTest₂ (d₁ := d₁) (d₂ := d₂) s₂ τ h) :=
  (isBinaryTest_maxTruncChiSqTest₂ s₂ τ h).measurable

/-- Non-strict transpose-dual Bonferroni truncated $\chi^2$ test ($\ge h$). -/
noncomputable def maxTruncChiSqTest₂Ge (s₂ : ℕ) (τ h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  maxTruncChiSqTest₁Ge s₂ τ h Yᵀ
lemma maxTruncChiSqTest₂Ge_def (s₂ : ℕ) (τ h : ℝ) :
    maxTruncChiSqTest₂Ge (d₁ := d₁) (d₂ := d₂) s₂ τ h =
      fun Y ↦ maxTruncChiSqTest₁Ge s₂ τ h Yᵀ := (rfl)
lemma isBinaryTest_maxTruncChiSqTest₂Ge (s₂ : ℕ) (τ h : ℝ) :
    IsBinaryTest (maxTruncChiSqTest₂Ge (d₁ := d₁) (d₂ := d₂) s₂ τ h) :=
  isBinaryTest_comp_transpose (isBinaryTest_maxTruncChiSqTest₁Ge s₂ τ h)
@[fun_prop] lemma measurable_maxTruncChiSqTest₂Ge (s₂ : ℕ) (τ h : ℝ) :
    Measurable (maxTruncChiSqTest₂Ge (d₁ := d₁) (d₂ := d₂) s₂ τ h) :=
  (isBinaryTest_maxTruncChiSqTest₂Ge s₂ τ h).measurable

/-- Linear test $\Delta_{\mathrm{lin}}^h = \mathbf{1}(t_{\mathrm{lin}} > h)$. -/
noncomputable def linTest (h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  {Y | h < totalMeanStat Y}.indicator 1
lemma linTest_def (h : ℝ) :
    linTest (d₁ := d₁) (d₂ := d₂) h = {Y | h < totalMeanStat Y}.indicator 1 := (rfl)
lemma isBinaryTest_linTest (h : ℝ) : IsBinaryTest (linTest (d₁ := d₁) (d₂ := d₂) h) :=
  isBinaryTest_indicator_one (measurableSet_lt measurable_const measurable_totalMeanStat)
@[fun_prop] lemma measurable_linTest (h : ℝ) : Measurable (linTest (d₁ := d₁) (d₂ := d₂) h) :=
  (isBinaryTest_linTest h).measurable
@[simp, grind =] lemma linTest_eq_one_iff (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    linTest h Y = 1 ↔ h < totalMeanStat Y := indicator_gt_one_iff _ _ _
@[simp, grind =] lemma linTest_eq_zero_iff (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    linTest h Y = 0 ↔ totalMeanStat Y ≤ h := indicator_gt_zero_iff _ _ _
lemma linTest_transpose (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : linTest h Yᵀ = linTest h Y := by
  simp only [linTest_def, Set.indicator_apply, Set.mem_ofPred_eq, totalMeanStat_transpose,
    Pi.one_apply]

/-- Bonferroni-corrected linear test statistic $t_{\mathrm{max-lin}, 1}$. -/
noncomputable def maxLinStat₁ (s₁ : ℕ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty then
    ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦ submatrixLinearStat J₁ Y
  else 0
lemma maxLinStat₁_def (s₁ : ℕ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : maxLinStat₁ s₁ Y =
    if h : ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).Nonempty then
      ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup' h fun J₁ ↦ submatrixLinearStat J₁ Y
    else 0 := (rfl)
lemma maxLinStat₁_eq_sup' {s₁ : ℕ} (hsd : s₁ ≤ d₁) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxLinStat₁ s₁ Y = ((Finset.univ : Finset (Fin d₁)).powersetCard s₁).sup'
      (Finset.powersetCard_nonempty.mpr
        (hsd.trans_eq (Finset.card_univ.trans (Fintype.card_fin d₁)).symm))
      fun J₁ ↦ submatrixLinearStat J₁ Y := by
  rw [maxLinStat₁_def]; split_ifs with h
  · rfl
  · exact absurd (Finset.powersetCard_nonempty.mpr (by simpa using hsd)) h
lemma submatrixLinearStat_le_maxLinStat₁ {s₁ : ℕ} {J₁ : Finset (Fin d₁)} (hJ₁ : J₁.card = s₁)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : submatrixLinearStat J₁ Y ≤ maxLinStat₁ s₁ Y := by
  rw [maxLinStat₁_eq_sup' (hJ₁ ▸ by simpa using Finset.card_le_univ J₁)]
  exact Finset.le_sup' (fun J ↦ submatrixLinearStat J Y)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J₁, hJ₁⟩)
lemma lt_maxLinStat₁_iff {s₁ : ℕ} (hsd : s₁ ≤ d₁) (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    h < maxLinStat₁ s₁ Y ↔ ∃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
      h < submatrixLinearStat J₁ Y := by rw [maxLinStat₁_eq_sup' hsd, Finset.lt_sup'_iff]
@[fun_prop] lemma measurable_maxLinStat₁ (s₁ : ℕ) :
    Measurable (maxLinStat₁ (d₁ := d₁) (d₂ := d₂) s₁) :=
  (funext (maxLinStat₁_def s₁) : maxLinStat₁ (d₁ := d₁) (d₂ := d₂) s₁ = _) ▸
    measurable_powersetCard_sup' _ fun J₁ ↦ measurable_submatrixLinearStat J₁

/-- Transpose-dual Bonferroni linear test statistic $t_{\mathrm{max-lin}, 2}$. -/
noncomputable def maxLinStat₂ (s₂ : ℕ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ := maxLinStat₁ s₂ Yᵀ
lemma maxLinStat₂_def (s₂ : ℕ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxLinStat₂ s₂ Y = maxLinStat₁ s₂ Yᵀ := (rfl)
@[fun_prop] lemma measurable_maxLinStat₂ (s₂ : ℕ) :
    Measurable (maxLinStat₂ (d₁ := d₁) (d₂ := d₂) s₂) :=
  (measurable_maxLinStat₁ s₂).comp (by fun_prop)

/-- Bonferroni-corrected linear test $\Delta_{\mathrm{max-lin}, 1}^h$. -/
noncomputable def maxLinTest₁ (s₁ : ℕ) (h : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  {Y | h < maxLinStat₁ s₁ Y}.indicator 1
lemma maxLinTest₁_def (s₁ : ℕ) (h : ℝ) :
    maxLinTest₁ (d₁ := d₁) (d₂ := d₂) s₁ h = {Y | h < maxLinStat₁ s₁ Y}.indicator 1 := (rfl)
lemma isBinaryTest_maxLinTest₁ (s₁ : ℕ) (h : ℝ) :
    IsBinaryTest (maxLinTest₁ (d₁ := d₁) (d₂ := d₂) s₁ h) :=
  isBinaryTest_indicator_one (measurableSet_lt measurable_const (measurable_maxLinStat₁ s₁))
@[fun_prop] lemma measurable_maxLinTest₁ (s₁ : ℕ) (h : ℝ) :
    Measurable (maxLinTest₁ (d₁ := d₁) (d₂ := d₂) s₁ h) :=
  (isBinaryTest_maxLinTest₁ s₁ h).measurable
@[simp, grind =] lemma maxLinTest₁_eq_one_iff (s₁ : ℕ) (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxLinTest₁ s₁ h Y = 1 ↔ h < maxLinStat₁ s₁ Y := indicator_gt_one_iff _ _ _
@[simp, grind =] lemma maxLinTest₁_eq_zero_iff (s₁ : ℕ) (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    maxLinTest₁ s₁ h Y = 0 ↔ maxLinStat₁ s₁ Y ≤ h := indicator_gt_zero_iff _ _ _

/-- Transpose-dual Bonferroni linear test $\Delta_{\mathrm{max-lin}, 2}^h$. -/
noncomputable def maxLinTest₂ (s₂ : ℕ) (h : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  maxLinTest₁ s₂ h Yᵀ
lemma maxLinTest₂_def (s₂ : ℕ) (h : ℝ) :
    maxLinTest₂ (d₁ := d₁) (d₂ := d₂) s₂ h = fun Y ↦ maxLinTest₁ s₂ h Yᵀ := (rfl)
lemma isBinaryTest_maxLinTest₂ (s₂ : ℕ) (h : ℝ) :
    IsBinaryTest (maxLinTest₂ (d₁ := d₁) (d₂ := d₂) s₂ h) :=
  isBinaryTest_comp_transpose (isBinaryTest_maxLinTest₁ s₂ h)
@[fun_prop] lemma measurable_maxLinTest₂ (s₂ : ℕ) (h : ℝ) :
    Measurable (maxLinTest₂ (d₁ := d₁) (d₂ := d₂) s₂ h) :=
  (isBinaryTest_maxLinTest₂ s₂ h).measurable

end TruncChiSqAndLinear

section Thresholds

private lemma one_le_sqrt_mul_log_one_add {C c r : ℝ} (hc : 0 < c) (hcr : c ≤ r)
    (hC : (Real.log (1 + c))⁻¹ ≤ C) : 1 ≤ √(C * Real.log (1 + r)) := by
  have hlog : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  rw [Real.le_sqrt' zero_lt_one, one_pow]
  calc (1 : ℝ) = (Real.log (1 + c))⁻¹ * Real.log (1 + c) := (inv_mul_cancel₀ hlog.ne').symm
    _ ≤ C * Real.log (1 + r) := mul_le_mul hC (Real.log_le_log (by linarith) (by linarith))
        hlog.le (le_trans (inv_pos.mpr hlog).le hC)

private lemma exp_neg_half_sq_sqrt_mul_log_le {C r : ℝ} (hC : 2 ≤ C) (hr : 0 ≤ r) :
    Real.exp (-((√(C * Real.log (1 + r))) ^ 2) / 2) ≤ (1 + r)⁻¹ := by
  have hlog_nn : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  rw [Real.sq_sqrt (mul_nonneg (by linarith) hlog_nn)]
  conv_rhs => rw [← Real.exp_log (by linarith : 0 < 1 + r), ← Real.exp_neg]
  rw [Real.exp_le_exp]; nlinarith

/-- Truncation threshold $\tau_{\mathrm{trunc}-\chi^2, 1}$. -/
noncomputable def tauTruncChiSq₁ (C : ℝ) (s₂ d₂ : ℕ) : ℝ :=
  √(C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))
lemma tauTruncChiSq₁_def (C : ℝ) (s₂ d₂ : ℕ) :
    tauTruncChiSq₁ C s₂ d₂ = √(C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := (rfl)
/-- Transpose-dual truncation threshold $\tau_{\mathrm{trunc}-\chi^2, 2}$. -/
noncomputable def tauTruncChiSq₂ (C : ℝ) (s₁ d₁ : ℕ) : ℝ := tauTruncChiSq₁ C s₁ d₁
lemma tauTruncChiSq₂_def (C : ℝ) (s₁ d₁ : ℕ) :
    tauTruncChiSq₂ C s₁ d₁ = tauTruncChiSq₁ C s₁ d₁ := (rfl)
/-- Bonferroni truncation threshold $\tau_{\mathrm{max-trunc}-\chi^2, 1}$. -/
noncomputable def tauMaxTruncChiSq₁ (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  √(C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)))
lemma tauMaxTruncChiSq₁_def (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : tauMaxTruncChiSq₁ C s₁ s₂ d₁ d₂ =
    √(C * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁))) := (rfl)
/-- Transpose-dual Bonferroni truncation threshold $\tau_{\mathrm{max-trunc}-\chi^2, 2}$. -/
noncomputable def tauMaxTruncChiSq₂ (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  tauMaxTruncChiSq₁ C s₂ s₁ d₂ d₁
lemma tauMaxTruncChiSq₂_def (C : ℝ) (s₁ s₂ d₁ d₂ : ℕ) :
    tauMaxTruncChiSq₂ C s₁ s₂ d₁ d₂ = tauMaxTruncChiSq₁ C s₂ s₁ d₂ d₁ := (rfl)

lemma one_le_tauTruncChiSq₁ {C c : ℝ} {s₂ d₂ : ℕ} (hc : 0 < c)
    (hcd : c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2) (hC : (Real.log (1 + c))⁻¹ ≤ C) :
    1 ≤ tauTruncChiSq₁ C s₂ d₂ := tauTruncChiSq₁_def C s₂ d₂ ▸ one_le_sqrt_mul_log_one_add hc hcd hC
lemma exp_neg_half_sq_tauTruncChiSq₁_le {C : ℝ} (hC : 2 ≤ C) (s₂ d₂ : ℕ) :
    Real.exp (-(tauTruncChiSq₁ C s₂ d₂) ^ 2 / 2) ≤ (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)⁻¹ :=
  tauTruncChiSq₁_def C s₂ d₂ ▸ exp_neg_half_sq_sqrt_mul_log_le hC (by positivity)
lemma one_le_tauMaxTruncChiSq₁ {C c : ℝ} {s₁ s₂ d₁ d₂ : ℕ} (hc : 0 < c)
    (hcd : c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁))
    (hC : (Real.log (1 + c))⁻¹ ≤ C) : 1 ≤ tauMaxTruncChiSq₁ C s₁ s₂ d₁ d₂ :=
  tauMaxTruncChiSq₁_def C s₁ s₂ d₁ d₂ ▸ one_le_sqrt_mul_log_one_add hc hcd hC
lemma exp_neg_half_sq_tauMaxTruncChiSq₁_le {C : ℝ} (hC : 2 ≤ C) (s₁ s₂ d₁ d₂ : ℕ)
    (hsd : s₁ ≤ d₁) : Real.exp (-(tauMaxTruncChiSq₁ C s₁ s₂ d₁ d₂) ^ 2 / 2) ≤
      (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁))⁻¹ :=
  tauMaxTruncChiSq₁_def C s₁ s₂ d₁ d₂ ▸ exp_neg_half_sq_sqrt_mul_log_le hC
    (mul_nonneg (by positivity) (by linarith [log_exp_mul_choose_ge_one hsd]))

lemma max_inv_log_one_add_one_eq_two : max (Real.log (1 + 1))⁻¹ 2 = 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog : (1 / 2 : ℝ) < Real.log (1 + 1) := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, ← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  exact max_eq_right ((inv_le_comm₀ (lt_trans (by norm_num) hlog) (by norm_num)).mpr (by linarith))

end Thresholds

section AggregatedTests

/-- Aggregated row-dense test $\Delta_a^{h_1, h_2}$. -/
noncomputable def deltaA (s₂ d₁ d₂ : ℕ) (C h₁ h₂ : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  if 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 then truncChiSqTest₁ (tauTruncChiSq₁ C s₂ d₂) h₁ else linTest h₂
lemma deltaA_def (s₂ d₁ d₂ : ℕ) (C h₁ h₂ : ℝ) : deltaA s₂ d₁ d₂ C h₁ h₂ =
    if 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 then truncChiSqTest₁ (tauTruncChiSq₁ C s₂ d₂) h₁
    else linTest h₂ := (rfl)
lemma isBinaryTest_deltaA (s₂ d₁ d₂ : ℕ) (C h₁ h₂ : ℝ) : IsBinaryTest (deltaA s₂ d₁ d₂ C h₁ h₂) :=
  by rw [deltaA_def]; split_ifs; exacts [isBinaryTest_truncChiSqTest₁ _ _, isBinaryTest_linTest _]
@[fun_prop] lemma measurable_deltaA (s₂ d₁ d₂ : ℕ) (C h₁ h₂ : ℝ) :
    Measurable (deltaA s₂ d₁ d₂ C h₁ h₂) := (isBinaryTest_deltaA s₂ d₁ d₂ C h₁ h₂).measurable

/-- Aggregated column-dense test $\Delta_b^{h_1', h_2'}$, transpose dual of `deltaA`. -/
noncomputable def deltaB (s₁ d₁ d₂ : ℕ) (C h₁' h₂' : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  deltaA s₁ d₂ d₁ C h₁' h₂' Yᵀ
lemma deltaB_def (s₁ d₁ d₂ : ℕ) (C h₁' h₂' : ℝ) :
    deltaB s₁ d₁ d₂ C h₁' h₂' = fun Y ↦ deltaA s₁ d₂ d₁ C h₁' h₂' Yᵀ := (rfl)
lemma deltaB_apply (s₁ d₁ d₂ : ℕ) (C h₁' h₂' : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    deltaB s₁ d₁ d₂ C h₁' h₂' Y = if 1 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 then
      truncChiSqTest₂ (tauTruncChiSq₂ C s₁ d₁) h₁' Y else linTest h₂' Y := by
  rw [deltaB_def, deltaA_def]; split_ifs; exacts [rfl, linTest_transpose h₂' Y]
lemma isBinaryTest_deltaB (s₁ d₁ d₂ : ℕ) (C h₁' h₂' : ℝ) :
    IsBinaryTest (deltaB s₁ d₁ d₂ C h₁' h₂') :=
  isBinaryTest_comp_transpose (isBinaryTest_deltaA s₁ d₂ d₁ C h₁' h₂')
@[fun_prop] lemma measurable_deltaB (s₁ d₁ d₂ : ℕ) (C h₁' h₂' : ℝ) :
    Measurable (deltaB s₁ d₁ d₂ C h₁' h₂') := (isBinaryTest_deltaB s₁ d₁ d₂ C h₁' h₂').measurable

/-- Aggregated row-sparse test $\Delta_c^{h_3, h_4}$. -/
noncomputable def deltaC (s₁ s₂ d₁ d₂ : ℕ) (C h₃ h₄ : ℝ) : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  if 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) then
    maxTruncChiSqTest₁ s₁ (tauMaxTruncChiSq₁ C s₁ s₂ d₁ d₂) h₃
  else maxLinTest₁ s₁ h₄
lemma deltaC_def (s₁ s₂ d₁ d₂ : ℕ) (C h₃ h₄ : ℝ) : deltaC s₁ s₂ d₁ d₂ C h₃ h₄ =
    if 1 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) then
      maxTruncChiSqTest₁ s₁ (tauMaxTruncChiSq₁ C s₁ s₂ d₁ d₂) h₃ else maxLinTest₁ s₁ h₄ := (rfl)
lemma isBinaryTest_deltaC (s₁ s₂ d₁ d₂ : ℕ) (C h₃ h₄ : ℝ) :
    IsBinaryTest (deltaC s₁ s₂ d₁ d₂ C h₃ h₄) := by
  rw [deltaC_def]; split_ifs
  exacts [isBinaryTest_maxTruncChiSqTest₁ _ _ _, isBinaryTest_maxLinTest₁ _ _]
@[fun_prop] lemma measurable_deltaC (s₁ s₂ d₁ d₂ : ℕ) (C h₃ h₄ : ℝ) :
    Measurable (deltaC s₁ s₂ d₁ d₂ C h₃ h₄) := (isBinaryTest_deltaC s₁ s₂ d₁ d₂ C h₃ h₄).measurable

/-- Aggregated column-sparse test $\Delta_d^{h_3', h_4'}$, transpose dual of `deltaC`. -/
noncomputable def deltaD (s₁ s₂ d₁ d₂ : ℕ) (C h₃' h₄' : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ := deltaC s₂ s₁ d₂ d₁ C h₃' h₄' Yᵀ
lemma deltaD_def (s₁ s₂ d₁ d₂ : ℕ) (C h₃' h₄' : ℝ) :
    deltaD s₁ s₂ d₁ d₂ C h₃' h₄' = fun Y ↦ deltaC s₂ s₁ d₂ d₁ C h₃' h₄' Yᵀ := (rfl)
lemma deltaD_apply (s₁ s₂ d₁ d₂ : ℕ) (C h₃' h₄' : ℝ) (Y : Matrix (Fin d₁) (Fin d₂) ℝ) :
    deltaD s₁ s₂ d₁ d₂ C h₃' h₄' Y =
      if 1 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) then
        maxTruncChiSqTest₂ s₂ (tauMaxTruncChiSq₂ C s₁ s₂ d₁ d₂) h₃' Y
      else maxLinTest₂ s₂ h₄' Y := by rw [deltaD_def, deltaC_def]; split_ifs <;> rfl
lemma isBinaryTest_deltaD (s₁ s₂ d₁ d₂ : ℕ) (C h₃' h₄' : ℝ) :
    IsBinaryTest (deltaD s₁ s₂ d₁ d₂ C h₃' h₄') :=
  isBinaryTest_comp_transpose (isBinaryTest_deltaC s₂ s₁ d₂ d₁ C h₃' h₄')
@[fun_prop] lemma measurable_deltaD (s₁ s₂ d₁ d₂ : ℕ) (C h₃' h₄' : ℝ) :
    Measurable (deltaD s₁ s₂ d₁ d₂ C h₃' h₄') :=
  (isBinaryTest_deltaD s₁ s₂ d₁ d₂ C h₃' h₄').measurable

/-- Combined union test $\Delta^*_0 = \Delta_a \lor \Delta_b \lor \Delta_c \lor \Delta_d$. -/
noncomputable def deltaStarZero (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ)
    (Y : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  max (max (deltaA s₂ d₁ d₂ C h₁ h₂ Y) (deltaB s₁ d₁ d₂ C h₁' h₂' Y))
    (max (deltaC s₁ s₂ d₁ d₂ C h₃ h₄ Y) (deltaD s₁ s₂ d₁ d₂ C h₃' h₄' Y))
lemma deltaStarZero_def (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    deltaStarZero s₁ s₂ d₁ d₂ C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' =
      fun Y ↦ max (max (deltaA s₂ d₁ d₂ C h₁ h₂ Y) (deltaB s₁ d₁ d₂ C h₁' h₂' Y))
        (max (deltaC s₁ s₂ d₁ d₂ C h₃ h₄ Y) (deltaD s₁ s₂ d₁ d₂ C h₃' h₄' Y)) := (rfl)
lemma isBinaryTest_deltaStarZero (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    IsBinaryTest (deltaStarZero s₁ s₂ d₁ d₂ C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄') :=
  isBinaryTest_max
    (isBinaryTest_max (isBinaryTest_deltaA _ _ _ _ _ _) (isBinaryTest_deltaB _ _ _ _ _ _))
    (isBinaryTest_max (isBinaryTest_deltaC _ _ _ _ _ _ _) (isBinaryTest_deltaD _ _ _ _ _ _ _))
@[fun_prop] lemma measurable_deltaStarZero (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    Measurable (deltaStarZero s₁ s₂ d₁ d₂ C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄') :=
  (isBinaryTest_deltaStarZero _ _ _ _ _ _ _ _ _ _ _ _ _).measurable

/-- Regime-selecting optimal test $\Delta^*$ driven by the dominating term in $\tilde{R}$. -/
noncomputable def deltaStar (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
  if ubRate s₁ s₂ d₁ d₂ = phi s₁ s₂ d₁ d₂ then deltaA s₂ d₁ d₂ C h₁ h₂
  else if ubRate s₁ s₂ d₁ d₂ = phi s₂ s₁ d₂ d₁ then deltaB s₁ d₁ d₂ C h₁' h₂'
  else if ubRate s₁ s₂ d₁ d₂ = psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁ then deltaC s₁ s₂ d₁ d₂ C h₃ h₄
  else deltaD s₁ s₂ d₁ d₂ C h₃' h₄'
lemma deltaStar_def (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    deltaStar s₁ s₂ d₁ d₂ C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' =
      if ubRate s₁ s₂ d₁ d₂ = phi s₁ s₂ d₁ d₂ then deltaA s₂ d₁ d₂ C h₁ h₂
      else if ubRate s₁ s₂ d₁ d₂ = phi s₂ s₁ d₂ d₁ then deltaB s₁ d₁ d₂ C h₁' h₂'
      else if ubRate s₁ s₂ d₁ d₂ = psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁ then
        deltaC s₁ s₂ d₁ d₂ C h₃ h₄ else deltaD s₁ s₂ d₁ d₂ C h₃' h₄' := (rfl)
lemma isBinaryTest_deltaStar (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    IsBinaryTest (deltaStar s₁ s₂ d₁ d₂ C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄') := by
  rw [deltaStar_def]; split_ifs; exacts [isBinaryTest_deltaA _ _ _ _ _ _,
    isBinaryTest_deltaB _ _ _ _ _ _, isBinaryTest_deltaC _ _ _ _ _ _ _,
    isBinaryTest_deltaD _ _ _ _ _ _ _]
@[fun_prop] lemma measurable_deltaStar (s₁ s₂ d₁ d₂ : ℕ) (C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄' : ℝ) :
    Measurable (deltaStar s₁ s₂ d₁ d₂ C h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄') :=
  (isBinaryTest_deltaStar _ _ _ _ _ _ _ _ _ _ _ _ _).measurable

lemma ubRate_eq_of_ne (s₁ s₂ d₁ d₂ : ℕ) (h₁ : ubRate s₁ s₂ d₁ d₂ ≠ phi s₁ s₂ d₁ d₂)
    (h₂ : ubRate s₁ s₂ d₁ d₂ ≠ phi s₂ s₁ d₂ d₁)
    (h₃ : ubRate s₁ s₂ d₁ d₂ ≠ psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) :
    ubRate s₁ s₂ d₁ d₂ = psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂ := by
  rw [ubRate_def] at h₁ h₂ h₃ ⊢
  rcases min_cases (min (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂))
      (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm] at h₃ ⊢; rcases min_cases (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁)
      (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) with ⟨hm', _⟩ | ⟨hm', _⟩; exacts [absurd hm' h₃, hm']
  · rw [hm] at h₁ h₂; rcases min_cases (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) with ⟨hm', _⟩ | ⟨hm', _⟩
    exacts [absurd hm' h₁, absurd hm' h₂]

lemma testRisk_truncChiSqTest₂ {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (truncChiSqTest₂ τ h) = testRisk s₂ s₁ d₂ d₁ μ (truncChiSqTest₁ τ h) :=
  truncChiSqTest₂_def τ h ▸ testRisk_comp_transpose _ (measurable_truncChiSqTest₁ τ h)
lemma testRisk_truncChiSqTest₂Ge {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (truncChiSqTest₂Ge τ h) =
      testRisk s₂ s₁ d₂ d₁ μ (truncChiSqTest₁Ge τ h) :=
  truncChiSqTest₂Ge_def τ h ▸ testRisk_comp_transpose _ (measurable_truncChiSqTest₁Ge τ h)
lemma testRisk_maxTruncChiSqTest₂ {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (maxTruncChiSqTest₂ s₂ τ h) =
      testRisk s₂ s₁ d₂ d₁ μ (maxTruncChiSqTest₁ s₂ τ h) :=
  maxTruncChiSqTest₂_def s₂ τ h ▸ testRisk_comp_transpose _ (measurable_maxTruncChiSqTest₁ s₂ τ h)
lemma testRisk_maxTruncChiSqTest₂Ge {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (maxTruncChiSqTest₂Ge s₂ τ h) =
      testRisk s₂ s₁ d₂ d₁ μ (maxTruncChiSqTest₁Ge s₂ τ h) :=
  maxTruncChiSqTest₂Ge_def s₂ τ h ▸
    testRisk_comp_transpose _ (measurable_maxTruncChiSqTest₁Ge s₂ τ h)
lemma testRisk_maxLinTest₂ {s₁ s₂ d₁ d₂ : ℕ} {μ h : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (maxLinTest₂ s₂ h) = testRisk s₂ s₁ d₂ d₁ μ (maxLinTest₁ s₂ h) :=
  maxLinTest₂_def s₂ h ▸ testRisk_comp_transpose _ (measurable_maxLinTest₁ s₂ h)
lemma testRisk_deltaB {s₁ s₂ d₁ d₂ : ℕ} {μ C h₁' h₂' : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (deltaB s₁ d₁ d₂ C h₁' h₂') =
      testRisk s₂ s₁ d₂ d₁ μ (deltaA s₁ d₂ d₁ C h₁' h₂') :=
  deltaB_def s₁ d₁ d₂ C h₁' h₂' ▸ testRisk_comp_transpose _ (measurable_deltaA _ _ _ _ _ _)
lemma testRisk_deltaD {s₁ s₂ d₁ d₂ : ℕ} {μ C h₃' h₄' : ℝ} :
    testRisk s₁ s₂ d₁ d₂ μ (deltaD s₁ s₂ d₁ d₂ C h₃' h₄') =
      testRisk s₂ s₁ d₂ d₁ μ (deltaC s₂ s₁ d₂ d₁ C h₃' h₄') :=
  deltaD_def s₁ s₂ d₁ d₂ C h₃' h₄' ▸ testRisk_comp_transpose _ (measurable_deltaC _ _ _ _ _ _ _)

lemma testRisk_max_le_add {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ}
    {Δ₁ Δ₂ : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ} (h₁ : IsBinaryTest Δ₁) (h₂ : IsBinaryTest Δ₂) :
    testRisk s₁ s₂ d₁ d₂ μ (fun Y ↦ max (Δ₁ Y) (Δ₂ Y)) ≤
      testRisk s₁ s₂ d₁ d₂ μ Δ₁ + testRisk s₁ s₂ d₁ d₂ μ Δ₂ := by
  rw [testRisk_def, testRisk_def, testRisk_def]
  have h1s : {Y | max (Δ₁ Y) (Δ₂ Y) = (1 : ℝ)} = {Y | Δ₁ Y = 1} ∪ {Y | Δ₂ Y = 1} := by
    ext Y; rcases (isBinaryTest_iff.mp h₁).2 Y with a | a <;>
      rcases (isBinaryTest_iff.mp h₂).2 Y with b | b <;> simp [a, b]
  have h0s : {Y | max (Δ₁ Y) (Δ₂ Y) = (0 : ℝ)} ⊆ {Y | Δ₁ Y = 0} := fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq] at hY ⊢
    rcases (isBinaryTest_iff.mp h₁).2 Y with a | a <;>
      rcases (isBinaryTest_iff.mp h₂).2 Y with b | b <;> simp_all
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | max (Δ₁ Y) (Δ₂ Y) = 1} ≤
      (obsLaw 0).real {Y | Δ₁ Y = 1} + (obsLaw 0).real {Y | Δ₂ Y = 1} :=
    h1s ▸ measureReal_union_le _ _
  have halt : (⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real {Y | max (Δ₁ Y) (Δ₂ Y) = 0}) ≤
      (⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real {Y | Δ₁ Y = 0}) +
        (⨆ X : submatrixClass s₁ s₂ d₁ d₂ μ, (obsLaw X.1).real {Y | Δ₂ Y = 0}) := by
    refine Real.iSup_le (fun X ↦ ?_) (add_nonneg (Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
      (Real.iSup_nonneg fun _ ↦ measureReal_nonneg))
    have hle1 := (measureReal_mono h0s).trans (le_ciSup
      (f := fun Z : submatrixClass s₁ s₂ d₁ d₂ μ ↦ (obsLaw Z.1).real {Y | Δ₁ Y = 0})
      ⟨1, Set.forall_mem_range.mpr fun _ ↦ measureReal_le_one⟩ X)
    linarith [Real.iSup_nonneg (f := fun Z : submatrixClass s₁ s₂ d₁ d₂ μ ↦
      (obsLaw Z.1).real {Y | Δ₂ Y = 0}) fun _ ↦ measureReal_nonneg]
  linarith

end AggregatedTests
end StatisticsAndTests

/-! ### Reusable Type I and Type II Error Bounds -/
section ErrorBounds

private lemma measureReal_Ioi_gaussianReal_zero_one_le_exp {h : ℝ} (hh : 0 ≤ h) :
    (gaussianReal 0 1).real (Set.Ioi h) ≤ Real.exp (-h ^ 2 / 2) := by
  have h1 := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) h hh
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) h)
  rw [mgf_id_gaussianReal] at h1
  refine (measureReal_mono Set.Ioi_subset_Ici_self).trans (h1.trans_eq ?_)
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add, ← Real.exp_add]; congr 1; ring

private lemma prob_le_le_inv_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {m h : ℝ} (hZ : HasLaw Z (gaussianReal m 1) P) (hm : h < m) :
    P.real {ω | Z ω ≤ h} ≤ 1 / (m - h) ^ 2 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmean : P[Z] = m := by rw [hZ.integral_eq, integral_id_gaussianReal]
  have hvar : Var[Z; P] = 1 := by rw [hZ.variance_eq, variance_id_gaussianReal]; simp
  have hsub : {ω | Z ω ≤ h} ⊆ {ω | m - h ≤ |Z ω - P[Z]|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hmean, abs_sub_comm]
    exact (by linarith : m - h ≤ m - Z ω).trans (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq (hZ.memLp (memLp_id_gaussianReal 2)) (sub_pos.mpr hm)
  rw [hvar] at hcheb
  exact (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb)

private lemma entry_nonneg_of_mem_submatrixClassOn {d₁ d₂ : ℕ} {S₁ : Finset (Fin d₁)}
    {S₂ : Finset (Fin d₂)} {μ : ℝ} (hμ : 0 ≤ μ) {X : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hX : X ∈ submatrixClassOn S₁ S₂ μ) (i : Fin d₁) (j : Fin d₂) : 0 ≤ X i j := by
  rw [mem_submatrixClassOn_iff] at hX; by_cases hij : i ∈ S₁ ∧ j ∈ S₂
  exacts [hμ.trans (hX.1 i hij.1 j hij.2), (hX.2 i j hij).symm.le]

private lemma sum_submatrix_ge_of_subset {d₁ d₂ s₁ s₂ : ℕ} {μ : ℝ} {S₁ : Finset (Fin d₁)}
    {S₂ : Finset (Fin d₂)} {J₁ : Finset (Fin d₁)} (hS₁ : S₁.card = s₁) (hS₂ : S₂.card = s₂)
    (hμ : 0 ≤ μ) {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hX : X ∈ submatrixClassOn S₁ S₂ μ)
    (hSJ : S₁ ⊆ J₁) : (s₁ : ℝ) * s₂ * μ ≤ ∑ i ∈ J₁, ∑ j : Fin d₂, X i j := by
  have hX' := hX; rw [mem_submatrixClassOn_iff] at hX
  have heq : (s₁ : ℝ) * s₂ * μ = ∑ _i ∈ S₁, ∑ _j ∈ S₂, μ := by
    simp [Finset.sum_const, nsmul_eq_mul, hS₁, hS₂]; ring
  calc (s₁ : ℝ) * s₂ * μ = ∑ _i ∈ S₁, ∑ _j ∈ S₂, μ := heq
    _ ≤ ∑ i ∈ S₁, ∑ j ∈ S₂, X i j :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hX.1 i hi j hj
    _ ≤ ∑ i ∈ S₁, ∑ j : Fin d₂, X i j := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₂)
          fun j _ _ ↦ entry_nonneg_of_mem_submatrixClassOn hμ hX' i j
    _ ≤ ∑ i ∈ J₁, ∑ j : Fin d₂, X i j := Finset.sum_le_sum_of_subset_of_nonneg hSJ fun i _ _ ↦
        Finset.sum_nonneg fun j _ ↦ entry_nonneg_of_mem_submatrixClassOn hμ hX' i j

private lemma submatrixColMean_ge_of_subset {d₁ d₂ s₁ : ℕ} {μ : ℝ} {S₁ : Finset (Fin d₁)}
    {S₂ : Finset (Fin d₂)} {J₁ : Finset (Fin d₁)} (hS₁ : S₁.card = s₁) (hμ : 0 ≤ μ)
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hX : X ∈ submatrixClassOn S₁ S₂ μ) (hSJ : S₁ ⊆ J₁)
    {j : Fin d₂} (hj : j ∈ S₂) :
    μ * ((s₁ : ℝ) / √(J₁.card : ℝ)) ≤ submatrixColMean J₁ j X := by
  have hX' := hX; rw [mem_submatrixClassOn_iff] at hX; rw [submatrixColMean_apply]
  have hsum : (s₁ : ℝ) * μ ≤ ∑ i ∈ J₁, X i j :=
    (by simp [Finset.sum_const, nsmul_eq_mul, hS₁] : (s₁ : ℝ) * μ = ∑ _i ∈ S₁, μ).trans_le <|
      (Finset.sum_le_sum fun i hi ↦ hX.1 i hi j hj).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSJ fun i _ _ ↦
          entry_nonneg_of_mem_submatrixClassOn hμ hX' i j)
  calc μ * ((s₁ : ℝ) / √(J₁.card : ℝ)) = (√(J₁.card : ℝ))⁻¹ * ((s₁ : ℝ) * μ) := by ring
    _ ≤ (√(J₁.card : ℝ))⁻¹ * ∑ i ∈ J₁, X i j := by gcongr

private lemma submatrixColMean_eq_zero_of_notMem {d₁ d₂ : ℕ} {S₁ : Finset (Fin d₁)}
    {S₂ : Finset (Fin d₂)} {μ : ℝ} {X : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hX : X ∈ submatrixClassOn S₁ S₂ μ) (J₁ : Finset (Fin d₁)) {j : Fin d₂} (hj : j ∉ S₂) :
    submatrixColMean J₁ j X = 0 := by
  rw [mem_submatrixClassOn_iff] at hX; rw [submatrixColMean_apply]
  rw [Finset.sum_eq_zero fun i _ ↦ hX.2 i j fun h ↦ hj h.2, mul_zero]

private lemma union_powersetCard_null_le {d₁ d₂ s₁ : ℕ} {b : ℝ}
    (E : Finset (Fin d₁) → Set (Matrix (Fin d₁) (Fin d₂) ℝ))
    (hE : ∀ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
      (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real (E J₁) ≤ b) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        (⋃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁, E J₁) ≤ (d₁.choose s₁ : ℝ) * b :=
  (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum hE).trans_eq <| by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

private lemma prob_submatrixLinearStat_alt_le {d₁ d₂ s₁ s₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} {S₁ J₁ : Finset (Fin d₁)} {S₂ : Finset (Fin d₂)}
    (hs₁ : 1 ≤ s₁) (hd₂ : 1 ≤ d₂) (hμ : 0 < μ) (hS₁ : S₁.card = s₁) (hS₂ : S₂.card = s₂)
    (hOn : X ∈ submatrixClassOn S₁ S₂ μ) (hSJ : S₁ ⊆ J₁)
    (hh : h < μ * ((s₁ : ℝ) * s₂) / √((J₁.card : ℝ) * d₂)) :
    (obsLaw X).real {Y | submatrixLinearStat J₁ Y ≤ h} ≤
      1 / (μ * ((s₁ : ℝ) * s₂) / √((J₁.card : ℝ) * d₂) - h) ^ 2 := by
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (Nat.le_trans hs₁ (hS₁ ▸ Finset.card_le_card hSJ))
  have hm : μ * ((s₁ : ℝ) * s₂) / √((J₁.card : ℝ) * d₂) ≤ submatrixLinearStat J₁ X := by
    rw [submatrixLinearStat_apply]
    calc μ * ((s₁ : ℝ) * s₂) / √((J₁.card : ℝ) * d₂) =
          (√((J₁.card : ℝ) * d₂))⁻¹ * ((s₁ : ℝ) * s₂ * μ) := by ring
      _ ≤ (√((J₁.card : ℝ) * d₂))⁻¹ * ∑ i ∈ J₁, ∑ j, X i j := by
          gcongr; exact sum_submatrix_ge_of_subset hS₁ hS₂ hμ.le hOn hSJ
  exact (prob_le_le_inv_sq_of_hasLaw_gaussianReal
    (hasLaw_submatrixLinearStat X hJ₁_ne hd₂) (hh.trans_le hm)).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hh)) (by gcongr))

/-- Null Type I error bound for `linTest h`. -/
theorem prob_linTest_null_le {d₁ d₂ : ℕ} {h : ℝ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hh : 0 ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | linTest h Y = 1} ≤
      Real.exp (-h ^ 2 / 2) := by
  rw [show {Y : Matrix (Fin d₁) (Fin d₂) ℝ | linTest h Y = 1} = {Y | h < totalMeanStat Y}
    from by ext Y; simp,
    (hasLaw_totalMeanStat (0 : Matrix (Fin d₁) (Fin d₂) ℝ) hd₁ hd₂).measureReal_eq
      measurableSet_Ioi, totalMeanStat_zero]
  exact measureReal_Ioi_gaussianReal_zero_one_le_exp hh

/-- Alternative Type II error bound for `linTest h` under `h < μ * s₁ * s₂ / √(d₁ * d₂)`. -/
theorem prob_linTest_alt_le_of_lt {s₁ s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (_hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂)
    (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh : h < μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂)) :
    (obsLaw X).real {Y | linTest h Y = 0} ≤
      1 / (μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂) - h) ^ 2 := by
  rw [mem_submatrixClass_iff] at hX; obtain ⟨S₁, S₂, hS₁, hS₂, hOn⟩ := hX
  rw [show {Y : Matrix (Fin d₁) (Fin d₂) ℝ | linTest h Y = 0} =
      {Y | submatrixLinearStat Finset.univ Y ≤ h}
    from by ext Y; simp [totalMeanStat_apply, submatrixLinearStat_apply]]
  simpa using prob_submatrixLinearStat_alt_le hs₁ (hs₂.trans hd₂) hμ hS₁ hS₂ hOn
    (Finset.subset_univ S₁) (by simpa using hh)

/-- Alternative Type II error bound for `linTest h` when `2 * h ≤ μ * s₁ * s₂ / √(d₁ * d₂)`. -/
theorem prob_linTest_alt_le {s₁ s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂)
    (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh : 2 * h ≤ μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂)) :
    (obsLaw X).real {Y | linTest h Y = 0} ≤ 4 / (μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂)) ^ 2 := by
  have : 0 < d₁ := hs₁.trans hd₁
  have : 0 < d₂ := hs₂.trans hd₂
  let m : ℝ := μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂)
  have hm_pos : 0 < m := by positivity
  have hsq : m ^ 2 / 4 ≤ (m - h) ^ 2 := by nlinarith
  exact (prob_linTest_alt_le_of_lt hs₁ hd₁ hs₂ hd₂ hμ hX (by linarith)).trans
    ((one_div_le_one_div_of_le (by positivity) hsq).trans_eq (by ring))

/-- Null Type I error bound for `maxLinTest₁ s₁ h`. -/
theorem prob_maxLinTest₁_null_le {s₁ d₁ d₂ : ℕ} {h : ℝ} (hs₁ : 1 ≤ s₁) (hd₁ : s₁ ≤ d₁)
    (hd₂ : 1 ≤ d₂) (hh : 0 ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | maxLinTest₁ s₁ h Y = 1} ≤
      (d₁.choose s₁ : ℝ) * Real.exp (-h ^ 2 / 2) := by
  rw [show {Y : Matrix (Fin d₁) (Fin d₂) ℝ | maxLinTest₁ s₁ h Y = 1} =
      ⋃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
        {Y | h < submatrixLinearStat J₁ Y} from by ext Y; simp [lt_maxLinStat₁_iff hd₁]]
  refine union_powersetCard_null_le _ fun J₁ hJ₁ ↦ ?_
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp
    (by rw [(Finset.mem_powersetCard.mp hJ₁).2]; exact hs₁)
  rw [(hasLaw_submatrixLinearStat (0 : Matrix (Fin d₁) (Fin d₂) ℝ) hJ₁_ne hd₂).measureReal_eq
    measurableSet_Ioi, submatrixLinearStat_zero]
  exact measureReal_Ioi_gaussianReal_zero_one_le_exp hh

/-- Superset-compatible Type II error bound for `maxLinTest₁ s₁' h` under `s₁ ≤ s₁' ≤ d₁`. -/
theorem prob_maxLinTest₁_alt_le_of_superset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hs₁' : s₁ ≤ s₁') (hd₁ : s₁' ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh : h < μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂)) :
    (obsLaw X).real {Y | maxLinTest₁ s₁' h Y = 0} ≤
      1 / (μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂) - h) ^ 2 := by
  rw [mem_submatrixClass_iff] at hX; obtain ⟨S₁, S₂, hS₁, hS₂, hOn⟩ := hX
  obtain ⟨J₁, hSJ, hJ₁⟩ := Finset.exists_superset_card_eq (hS₁.symm ▸ hs₁') (by simpa using hd₁)
  have hsub : {Y : Matrix (Fin d₁) (Fin d₂) ℝ | maxLinTest₁ s₁' h Y = 0} ⊆
      {Y | submatrixLinearStat J₁ Y ≤ h} := fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxLinTest₁_eq_zero_iff] at hY ⊢
    exact (submatrixLinearStat_le_maxLinStat₁ hJ₁ Y).trans hY
  refine (measureReal_mono hsub).trans ?_
  simpa [hJ₁] using prob_submatrixLinearStat_alt_le hs₁ (hs₂.trans hd₂) hμ hS₁ hS₂ hOn hSJ
    (by simpa [hJ₁] using hh)

/-- Superset-compatible `1 / h ^ 2` Type II bound for `maxLinTest₁ s₁' h`. -/
theorem prob_maxLinTest₁_alt_le_inv_sq_of_superset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hs₁' : s₁ ≤ s₁') (hd₁ : s₁' ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh_pos : 0 < h) (hh : 2 * h ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁' : ℝ) * d₂)) :
    (obsLaw X).real {Y | maxLinTest₁ s₁' h Y = 0} ≤ 1 / h ^ 2 :=
  (prob_maxLinTest₁_alt_le_of_superset hs₁ hs₁' hd₁ hs₂ hd₂ hμ hX (by linarith)).trans
    (one_div_le_one_div_of_le (sq_pos_of_pos hh_pos) (by nlinarith))

/-- Alternative Type II error bound for `maxLinTest₁ s₁ h`. -/
theorem prob_maxLinTest₁_alt_le {s₁ s₂ d₁ d₂ : ℕ} {μ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂)
    (hμ : 0 < μ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hh_pos : 0 < h) (hh : 2 * h ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁ : ℝ) * d₂)) :
    (obsLaw X).real {Y | maxLinTest₁ s₁ h Y = 0} ≤ 1 / h ^ 2 :=
  prob_maxLinTest₁_alt_le_inv_sq_of_superset hs₁ le_rfl hd₁ hs₂ hd₂ hμ hX hh_pos hh

private lemma prob_sum_truncSqTerm_null_le {d₁ d₂ : ℕ} {J₁ : Finset (Fin d₁)} (hJ₁ : J₁.Nonempty)
    {τ u h : ℝ} (hτ : 1 ≤ τ) (hu : 0 ≤ u)
    (hh : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | h ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y)} ≤ Real.exp (-u) :=
  (measureReal_mono fun _ hY ↦ hh.trans hY).trans (lgs_lemma5_le (iIndepFun_submatrixColMean 0 J₁)
    (fun j ↦ by simpa using hasLaw_submatrixColMean (0 : Matrix (Fin d₁) (Fin d₂) ℝ) hJ₁ j) hτ hu)

/-- Null Type I error bound for `truncChiSqTest₁Ge τ h`. -/
theorem prob_truncChiSqTest₁_ge_null_le {d₁ d₂ : ℕ} {τ u h : ℝ} (hd₁ : 1 ≤ d₁) (hτ : 1 ≤ τ)
    (hu : 0 ≤ u) (hh : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | truncChiSqTest₁Ge τ h Y = 1} ≤
      Real.exp (-u) := by
  rw [show {Y : Matrix (Fin d₁) (Fin d₂) ℝ | truncChiSqTest₁Ge τ h Y = 1} =
      {Y | h ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean Finset.univ j Y)}
    from by ext Y; simp [truncChiSqStat₁_def]]
  exact prob_sum_truncSqTerm_null_le
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd₁)) hτ hu hh

/-- Null Type I error bound for `truncChiSqTest₁ τ h`. -/
theorem prob_truncChiSqTest₁_null_le {d₁ d₂ : ℕ} {τ u h : ℝ} (hd₁ : 1 ≤ d₁) (hτ : 1 ≤ τ)
    (hu : 0 ≤ u) (hh : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | truncChiSqTest₁ τ h Y = 1} ≤
      Real.exp (-u) :=
  (measureReal_mono fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, truncChiSqTest₁_eq_one_iff,
      truncChiSqTest₁Ge_eq_one_iff] at hY ⊢; exact hY.le).trans
    (prob_truncChiSqTest₁_ge_null_le hd₁ hτ hu hh)

/-- Null Type I error bound for `maxTruncChiSqTest₁Ge s₁ τ h`. -/
theorem prob_maxTruncChiSqTest₁_ge_null_le {s₁ d₁ d₂ : ℕ} {τ u h : ℝ} (hs₁ : 1 ≤ s₁)
    (hd₁ : s₁ ≤ d₁) (hτ : 1 ≤ τ) (hu : 0 ≤ u)
    (hh : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | maxTruncChiSqTest₁Ge s₁ τ h Y = 1} ≤ (d₁.choose s₁ : ℝ) * Real.exp (-u) := by
  rw [show {Y : Matrix (Fin d₁) (Fin d₂) ℝ | maxTruncChiSqTest₁Ge s₁ τ h Y = 1} =
      ⋃ J₁ ∈ (Finset.univ : Finset (Fin d₁)).powersetCard s₁,
        {Y | h ≤ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y)}
    from by ext Y; simp [le_maxTruncChiSqStat₁_iff hd₁]]
  exact union_powersetCard_null_le _ fun J₁ hJ₁ ↦ prob_sum_truncSqTerm_null_le
    (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hJ₁).2]; exact hs₁)) hτ hu hh

/-- Null Type I error bound for `maxTruncChiSqTest₁ s₁ τ h`. -/
theorem prob_maxTruncChiSqTest₁_null_le {s₁ d₁ d₂ : ℕ} {τ u h : ℝ} (hs₁ : 1 ≤ s₁)
    (hd₁ : s₁ ≤ d₁) (hτ : 1 ≤ τ) (hu : 0 ≤ u)
    (hh : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h) :
    (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
        {Y | maxTruncChiSqTest₁ s₁ τ h Y = 1} ≤ (d₁.choose s₁ : ℝ) * Real.exp (-u) :=
  (measureReal_mono fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxTruncChiSqTest₁_eq_one_iff,
      maxTruncChiSqTest₁Ge_eq_one_iff] at hY ⊢; exact hY.le).trans
    (prob_maxTruncChiSqTest₁_ge_null_le hs₁ hd₁ hτ hu hh)

private lemma prob_sum_truncSqTerm_alt_le {d₁ d₂ s₁ s₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} {S₁ J₁ : Finset (Fin d₁)} {S₂ : Finset (Fin d₂)}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂d₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hτ : 1 ≤ τ)
    (hS₁ : S₁.card = s₁) (hS₂ : S₂.card = s₂) (hX : X ∈ submatrixClassOn S₁ S₂ μ)
    (hSJ : S₁ ⊆ J₁) (hm_τ : 3 * τ ≤ μ * ((s₁ : ℝ) / √(J₁.card : ℝ)))
    (hh : 2 * h ≤ (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(J₁.card : ℝ))) ^ 2 / 2) :
    (obsLaw X).real {Y | ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) ≤ h} ≤
      576 / ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(J₁.card : ℝ))) ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
          ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(J₁.card : ℝ))) ^ 2) ^ 2 := by
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (Nat.le_trans hs₁ (hS₁ ▸ Finset.card_le_card hSJ))
  let m : Fin d₂ → ℝ := fun j ↦ submatrixColMean J₁ j X
  let q : ℝ := μ * ((s₁ : ℝ) / √(J₁.card : ℝ))
  have hZ : ∀ j, HasLaw (fun Y ↦ submatrixColMean J₁ j Y) (gaussianReal (m j) 1) (obsLaw X) :=
    fun j ↦ hasLaw_submatrixColMean X hJ₁_ne j
  have hmq : ∀ j ∈ S₂, q ≤ m j := fun j hj ↦ submatrixColMean_ge_of_subset hS₁ hμ.le hX hSJ hj
  have hmτ : ∀ j ∈ S₂, 3 * τ ≤ |m j| := fun j hj ↦ (hm_τ.trans (hmq j hj)).trans (le_abs_self _)
  have hm0 : ∀ j ∉ S₂, m j = 0 := fun j hj ↦ submatrixColMean_eq_zero_of_notMem hX J₁ hj
  let T : Matrix (Fin d₁) (Fin d₂) ℝ → ℝ :=
    fun Y ↦ ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y)
  let A : ℝ := ∑ j ∈ S₂, m j ^ 2
  let A₀ : ℝ := (s₂ : ℝ) * q ^ 2
  have hA₀p : 0 < A₀ := by positivity
  have hA₀A : A₀ ≤ A := (by simp [A₀, hS₂] : A₀ = ∑ _j ∈ S₂, q ^ 2).trans_le
    (Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (by positivity) (hmq j hj) 2)
  have hAp : 0 < A := hA₀p.trans_le hA₀A
  have hE : A / 2 ≤ (obsLaw X)[T] := lgs_lemma6 hZ hτ S₂ hmτ hm0
  have hE_half : 0 < (obsLaw X)[T] / 2 := by linarith
  have hτn : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) := by positivity [zero_le_one.trans hτ]
  have hV : variance T (obsLaw X) ≤ 36 * A + 36 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) :=
    have h7 := lgs_lemma7 (iIndepFun_submatrixColMean X J₁) hZ hτ S₂ hmτ hm0
    have hs₂_le : (S₂.card : ℝ) ≤ d₂ := by exact_mod_cast hS₂ ▸ hs₂d₂
    have : (d₂ : ℝ) - S₂.card ≤ d₂ := by linarith [show (0 : ℝ) ≤ S₂.card by positivity]
    by nlinarith
  have hsub : {Y | T Y ≤ h} ⊆ {Y | (obsLaw X)[T] / 2 ≤ |T Y - (obsLaw X)[T]|} := fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq] at hY ⊢; rw [abs_sub_comm]
    exact (by linarith : (obsLaw X)[T] / 2 ≤ (obsLaw X)[T] - h).trans
      ((by linarith : (obsLaw X)[T] - h ≤ (obsLaw X)[T] - T Y).trans (le_abs_self _))
  have hT_mem : MemLp T 2 (obsLaw X) :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_truncSqTerm (hZ j) τ
  have hch := ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    (meas_ge_le_variance_div_sq hT_mem hE_half)
  refine (measureReal_mono hsub).trans (hch.trans ?_)
  have : 0 ≤ τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) := by positivity
  calc variance T (obsLaw X) / ((obsLaw X)[T] / 2) ^ 2
      ≤ (36 * A + 36 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ)) / (A ^ 2 / 16) :=
        div_le_div₀ (by positivity) hV (by positivity) (by nlinarith)
    _ = 576 / A + 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / A ^ 2 := by
        field_simp [hAp.ne']; ring
    _ ≤ 576 / A₀ + 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / A₀ ^ 2 := by gcongr

/-- Alternative Type II error bound for `truncChiSqTest₁ τ h`. -/
theorem prob_truncChiSqTest₁_alt_le {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (_hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂)
    (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hτ : 1 ≤ τ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hm_τ : 3 * τ ≤ μ * ((s₁ : ℝ) / √(d₁ : ℝ)))
    (hh : 2 * h ≤ (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2 / 2) :
    (obsLaw X).real {Y | truncChiSqTest₁ τ h Y = 0} ≤
      576 / ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
          ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2) ^ 2 := by
  rw [mem_submatrixClass_iff] at hX; obtain ⟨S₁, S₂, hS₁, hS₂, hOn⟩ := hX
  rw [show {Y : Matrix (Fin d₁) (Fin d₂) ℝ | truncChiSqTest₁ τ h Y = 0} =
      {Y | ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean Finset.univ j Y) ≤ h}
    from by ext Y; simp [truncChiSqStat₁_def]]
  simpa using prob_sum_truncSqTerm_alt_le hs₁ hs₂ hd₂ hμ hτ hS₁ hS₂ hOn (Finset.subset_univ S₁)
    (by simpa using hm_τ) (by simpa using hh)

/-- Alternative Type II error bound for `truncChiSqTest₁Ge τ h`. -/
theorem prob_truncChiSqTest₁_ge_alt_le {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂)
    (hμ : 0 < μ) (hτ : 1 ≤ τ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hm_τ : 3 * τ ≤ μ * ((s₁ : ℝ) / √(d₁ : ℝ)))
    (hh : 2 * h ≤ (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2 / 2) :
    (obsLaw X).real {Y | truncChiSqTest₁Ge τ h Y = 0} ≤
      576 / ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
          ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2) ^ 2 :=
  (measureReal_mono fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, truncChiSqTest₁Ge_eq_zero_iff,
      truncChiSqTest₁_eq_zero_iff] at hY ⊢; exact hY.le).trans
    (prob_truncChiSqTest₁_alt_le hs₁ hd₁ hs₂ hd₂ hμ hτ hX hm_τ hh)

/-- Superset-compatible Type II error bound for `maxTruncChiSqTest₁ s₁' τ h`. -/
theorem prob_maxTruncChiSqTest₁_alt_le_of_superset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hs₁' : s₁ ≤ s₁') (hd₁ : s₁' ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hτ : 1 ≤ τ)
    (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) (hm_τ : 3 * τ ≤ μ * ((s₁ : ℝ) / √(s₁' : ℝ)))
    (hh : 2 * h ≤ (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁' : ℝ))) ^ 2 / 2) :
    (obsLaw X).real {Y | maxTruncChiSqTest₁ s₁' τ h Y = 0} ≤
      576 / ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁' : ℝ))) ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
          ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁' : ℝ))) ^ 2) ^ 2 := by
  rw [mem_submatrixClass_iff] at hX; obtain ⟨S₁, S₂, hS₁, hS₂, hOn⟩ := hX
  obtain ⟨J₁, hSJ, hJ₁⟩ := Finset.exists_superset_card_eq (hS₁.symm ▸ hs₁') (by simpa using hd₁)
  have hsub : {Y : Matrix (Fin d₁) (Fin d₂) ℝ | maxTruncChiSqTest₁ s₁' τ h Y = 0} ⊆
      {Y | ∑ j : Fin d₂, truncSqTerm τ (submatrixColMean J₁ j Y) ≤ h} := fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxTruncChiSqTest₁_eq_zero_iff] at hY ⊢
    exact (sum_truncSqTerm_le_maxTruncChiSqStat₁ hJ₁ τ Y).trans hY
  refine (measureReal_mono hsub).trans ?_
  simpa [hJ₁] using prob_sum_truncSqTerm_alt_le hs₁ hs₂ hd₂ hμ hτ hS₁ hS₂ hOn hSJ
    (by simpa [hJ₁] using hm_τ) (by simpa [hJ₁] using hh)

/-- Superset-compatible Type II error bound for `maxTruncChiSqTest₁Ge s₁' τ h`. -/
theorem prob_maxTruncChiSqTest₁_ge_alt_le_of_superset {s₁ s₁' s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hs₁' : s₁ ≤ s₁') (hd₁ : s₁' ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ) (hτ : 1 ≤ τ)
    (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ) (hm_τ : 3 * τ ≤ μ * ((s₁ : ℝ) / √(s₁' : ℝ)))
    (hh : 2 * h ≤ (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁' : ℝ))) ^ 2 / 2) :
    (obsLaw X).real {Y | maxTruncChiSqTest₁Ge s₁' τ h Y = 0} ≤
      576 / ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁' : ℝ))) ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
          ((s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁' : ℝ))) ^ 2) ^ 2 :=
  (measureReal_mono fun Y hY ↦ by
    simp only [Set.mem_ofPred_eq, maxTruncChiSqTest₁Ge_eq_zero_iff,
      maxTruncChiSqTest₁_eq_zero_iff] at hY ⊢; exact hY.le).trans
    (prob_maxTruncChiSqTest₁_alt_le_of_superset hs₁ hs₁' hd₁ hs₂ hd₂ hμ hτ hX hm_τ hh)

/-- Alternative Type II error bound for `maxTruncChiSqTest₁ s₁ τ h`. -/
theorem prob_maxTruncChiSqTest₁_alt_le {s₁ s₂ d₁ d₂ : ℕ} {μ τ h : ℝ}
    {X : Matrix (Fin d₁) (Fin d₂) ℝ} (hs₁ : 1 ≤ s₁) (hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂)
    (hμ : 0 < μ) (hτ : 1 ≤ τ) (hX : X ∈ submatrixClass s₁ s₂ d₁ d₂ μ)
    (hm_τ : 3 * τ ≤ μ * √(s₁ : ℝ)) (hh : 2 * h ≤ (s₁ : ℝ) * s₂ * μ ^ 2 / 2) :
    (obsLaw X).real {Y | maxTruncChiSqTest₁ s₁ τ h Y = 0} ≤
      576 / ((s₁ : ℝ) * s₂ * μ ^ 2) +
        576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₁ : ℝ) * s₂ * μ ^ 2) ^ 2 := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hdiv : (s₁ : ℝ) / √(s₁ : ℝ) = √(s₁ : ℝ) :=
    (div_eq_iff (Real.sqrt_ne_zero'.mpr hs₁p)).mpr (Real.mul_self_sqrt hs₁p.le).symm
  have hA : (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(s₁ : ℝ))) ^ 2 = (s₁ : ℝ) * s₂ * μ ^ 2 := by
    rw [hdiv, mul_pow, Real.sq_sqrt hs₁p.le]; ring
  rw [← hA]; exact prob_maxTruncChiSqTest₁_alt_le_of_superset hs₁ le_rfl hd₁ hs₂ hd₂ hμ hτ hX
    (by rwa [hdiv]) (by rwa [hA])

end ErrorBounds

/-! ### Appendix B Testing Risk Lemmas -/
section AppendixB

/-- **Linear Test Risk Bound** (`\ref{lem:linear-test}`). -/
theorem lem_linear_test {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      C_μ * ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (linTest C_h) ≤ α := by
  have hlog2α : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  let C_h := √(2 * Real.log (2 / α)); let C_μ := max (4 * C_h ^ 2) (8 / α)
  have hCh_pos : 0 < C_h := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C_μ, lt_of_lt_of_le (by positivity) (le_max_left _ _), C_h, hCh_pos,
    fun {s₁ s₂ d₁ d₂ μ} hs₁ hd₁ hs₂ hd₂ hμ hcond ↦ testRisk_le_of_sum_le hd₁ hd₂ fun X hX ↦ ?_⟩
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | linTest C_h Y = 1} ≤ α / 2 :=
    (prob_linTest_null_le (hs₁.trans hd₁) (hs₂.trans hd₂) hCh_pos.le).trans_eq <| by
      rw [Real.sq_sqrt (by positivity), show -(2 * Real.log (2 / α)) / 2 = -Real.log (2 / α) by
        ring, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁; have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hd₁)
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hd₂)
  let m := μ * ((s₁ : ℝ) * s₂) / √((d₁ : ℝ) * d₂)
  have hm_pos : 0 < m := by positivity
  have hm_sq : C_μ ≤ m ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcond
      (by positivity : 0 ≤ (s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((d₁ : ℝ) * d₂))
    rw [show C_μ * ((d₁ : ℝ) * d₂ / ((s₁ : ℝ) ^ 2 * s₂ ^ 2)) *
        ((s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((d₁ : ℝ) * d₂)) = C_μ from by
          field_simp [hs₁p.ne', hs₂p.ne', hd₁p.ne', hd₂p.ne'],
      show μ ^ 2 * ((s₁ : ℝ) ^ 2 * s₂ ^ 2 / ((d₁ : ℝ) * d₂)) = m ^ 2 from by
        dsimp [m]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring] at hmul
    exact hmul
  have hm_ge : 2 * C_h ≤ m := by
    have : (2 * C_h) ^ 2 ≤ m ^ 2 := by linarith [le_max_left (4 * C_h ^ 2) (8 / α)]
    nlinarith
  have halt : (obsLaw X).real {Y | linTest C_h Y = 0} ≤ α / 2 := by
    refine (prob_linTest_alt_le hs₁ hd₁ hs₂ hd₂ hμ hX hm_ge).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    have hmul := mul_le_mul_of_nonneg_left ((le_max_right (4 * C_h ^ 2) (8 / α)).trans hm_sq)
      (by positivity : 0 ≤ α / 2)
    rw [show α / 2 * (8 / α) = 4 from by field_simp [hα0.ne']; norm_num] at hmul; linarith
  linarith

private lemma testRisk_maxLinTest₁_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {s₁ s₂ d₁ d₂ : ℕ}
    {μ h : ℝ} (hs₁ : 1 ≤ s₁) (hd₁ : s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hd₂ : s₂ ≤ d₂) (hμ : 0 < μ)
    (hh_lo : √(2 / α) ≤ h)
    (hh_log : √(2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁)) ≤ h)
    (hh_mu : 2 * h ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁ : ℝ) * d₂)) :
    testRisk s₁ s₂ d₁ d₂ μ (maxLinTest₁ s₁ h) ≤ α := by
  have hh_pos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hh_lo
  refine testRisk_le_of_sum_le hd₁ hd₂ fun X hX ↦ ?_
  have hch_pos : (0 : ℝ) < d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hd₁
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real {Y | maxLinTest₁ s₁ h Y = 1} ≤
      α / 2 := by
    refine (prob_maxLinTest₁_null_le hs₁ hd₁ (hs₂.trans hd₂) hh_pos.le).trans ?_
    have h2α : (1 : ℝ) ≤ 2 / α := (one_le_div hα0).mpr (by linarith)
    have hch1 : (1 : ℝ) ≤ d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hd₁
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have harg : 1 ≤ 2 * Real.exp 1 / α * d₁.choose s₁ := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (2 / α) * Real.exp 1 * d₁.choose s₁ := by gcongr
        _ = _ := by ring
    have hsq : 2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁) ≤ h ^ 2 := by
      have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh_log 2
      rwa [Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg harg))] at hm
    have hexp_le : Real.exp (-h ^ 2 / 2) ≤ (2 * Real.exp 1 / α * d₁.choose s₁)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * Real.exp 1 / α * d₁.choose s₁),
        ← Real.exp_neg, Real.exp_le_exp]; linarith
    calc (d₁.choose s₁ : ℝ) * Real.exp (-h ^ 2 / 2)
        ≤ (d₁.choose s₁ : ℝ) * (2 * Real.exp 1 / α * d₁.choose s₁)⁻¹ := by gcongr
      _ = α / (2 * Real.exp 1) := by field_simp [hch_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ α / 2 := div_le_div_of_nonneg_left hα0.le zero_lt_two (by linarith)
  have halt : (obsLaw X).real {Y | maxLinTest₁ s₁ h Y = 0} ≤ α / 2 := by
    refine (prob_maxLinTest₁_alt_le hs₁ hd₁ hs₂ hd₂ hμ hX hh_pos hh_mu).trans ?_
    have hsq : 2 / α ≤ h ^ 2 := by
      have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh_lo 2
      rwa [Real.sq_sqrt (by positivity)] at hm
    rw [div_le_div_iff₀ (sq_pos_of_pos hh_pos) zero_lt_two]
    have := mul_le_mul_of_nonneg_left hsq hα0.le; rw [mul_div_cancel₀ 2 hα0.ne'] at this; linarith
  linarith

private lemma maxLin_mu_bound {s₁ s₂ d₂ : ℕ} {μ C_μ L h : ℝ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hd₂ : 1 ≤ d₂) (hμ : 0 ≤ μ)
    (hcond : C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * L) ≤ μ ^ 2) (hsq : (2 * h) ^ 2 ≤ C_μ * L) :
    2 * h ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁ : ℝ) * d₂) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁; have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hmul := mul_le_mul_of_nonneg_right hcond (by positivity : 0 ≤ (s₁ : ℝ) * s₂ ^ 2 / d₂)
  rw [show C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * L) * ((s₁ : ℝ) * s₂ ^ 2 / d₂) = C_μ * L from by
      field_simp [hs₁p.ne', hs₂p.ne', hd₂p.ne'],
    show μ ^ 2 * ((s₁ : ℝ) * s₂ ^ 2 / d₂) = (μ * ((s₁ : ℝ) * s₂) / √((s₁ : ℝ) * d₂)) ^ 2 from by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hs₁p.ne', hd₂p.ne']]
    at hmul
  nlinarith [show 0 ≤ μ * ((s₁ : ℝ) * s₂) / √((s₁ : ℝ) * d₂) by positivity]

private lemma log_two_exp_mul_choose {α : ℝ} {s₁ d₁ : ℕ} (hα0 : 0 < α) (hd₁ : s₁ ≤ d₁) :
    Real.log (2 * Real.exp 1 / α * d₁.choose s₁) =
      Real.log (2 / α) + Real.log (Real.exp 1 * d₁.choose s₁) := by
  have hch_pos : (0 : ℝ) < d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hd₁
  rw [show 2 * Real.exp 1 / α * d₁.choose s₁ = (2 / α) * (Real.exp 1 * d₁.choose s₁) by ring,
    Real.log_mul (by positivity) (by positivity)]

/-- **Bonferroni Linear Test Risk Bound** (`\ref{lem_maxlinear_test}`). -/
theorem lem_maxlinear_test {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_h > 0, ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * Real.log (Real.exp 1 * d₁.choose s₁)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (maxLinTest₁ s₁ (C_h * √(Real.log (Real.exp 1 * d₁.choose s₁)))) ≤ α := by
  have hlog2α : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  let C_h := max √(2 / α) √(2 * (Real.log (2 / α) + 1)); let C_μ := 4 * C_h ^ 2
  have hCh_pos : 0 < C_h := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  refine ⟨C_h, hCh_pos, C_μ, by positivity, fun {s₁ s₂ d₁ d₂ μ} hs₁ hd₁ hs₂ hd₂ hμ hcond ↦ ?_⟩
  let L := Real.log (Real.exp 1 * d₁.choose s₁); have hL : 1 ≤ L := log_exp_mul_choose_ge_one hd₁
  have hh_lo : √(2 / α) ≤ C_h * √L :=
    (le_max_left _ _).trans (le_mul_of_one_le_right hCh_pos.le (Real.one_le_sqrt.mpr hL))
  have hh_log : √(2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁)) ≤ C_h * √L := by
    have h2 : 2 * (Real.log (2 / α) + 1) ≤ C_h ^ 2 := by
      have hm := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_max_right √(2 / α) √(2 * (Real.log (2 / α) + 1))) 2
      rwa [Real.sq_sqrt (by positivity)] at hm
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [log_two_exp_mul_choose hα0 hd₁, mul_pow, Real.sq_sqrt (by linarith)]; nlinarith [hlog2α.le]
  have hsq : (2 * (C_h * √L)) ^ 2 ≤ C_μ * L := by
    dsimp [C_μ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring_nf; exact le_rfl
  exact testRisk_maxLinTest₁_le hα0 hα1 hs₁ hd₁ hs₂ hd₂ hμ hh_lo hh_log
    (maxLin_mu_bound hs₁ hs₂ (hs₂.trans hd₂) hμ.le hcond hsq)

/-- **Bonferroni Linear Test Risk Bound** (explicit paper threshold). -/
theorem lem_maxlinear_test_paper {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      C_μ * ((d₂ : ℝ) / ((s₁ : ℝ) * s₂ ^ 2) * Real.log (Real.exp 1 * d₁.choose s₁)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ (maxLinTest₁ s₁
        (max √(2 / α) √(2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁)))) ≤ α := by
  have hlog2α : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  let C_μ := 4 * max (2 / α) (2 * (Real.log (2 / α) + 1))
  refine ⟨C_μ, by positivity, fun {s₁ s₂ d₁ d₂ μ} hs₁ hd₁ hs₂ hd₂ hμ hcond ↦ ?_⟩
  let L := Real.log (Real.exp 1 * d₁.choose s₁); have hL : 1 ≤ L := log_exp_mul_choose_ge_one hd₁
  have hlog_eq := log_two_exp_mul_choose hα0 hd₁
  let h := max √(2 / α) √(2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁))
  have hh_sq : (2 * h) ^ 2 ≤ C_μ * L := by
    have h1 : 2 / α ≤ max (2 / α) (2 * (Real.log (2 / α) + 1)) * L :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hL)
    have h2 : 2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁) ≤
        max (2 / α) (2 * (Real.log (2 / α) + 1)) * L := by
      rw [hlog_eq]; have := le_max_right (2 / α) (2 * (Real.log (2 / α) + 1)); nlinarith [hlog2α.le]
    have hm : h ^ 2 ≤ max (2 / α) (2 * (Real.log (2 / α) + 1)) * L := by
      dsimp [h]; rcases max_cases √(2 / α) √(2 * Real.log (2 * Real.exp 1 / α * d₁.choose s₁))
        with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq, Real.sq_sqrt (by positivity)]; exact h1
      · rw [heq, Real.sq_sqrt (by rw [hlog_eq]; positivity)]; exact h2
    dsimp [C_μ]; linarith
  exact testRisk_maxLinTest₁_le hα0 hα1 hs₁ hd₁ hs₂ hd₂ hμ (le_max_left _ _) (le_max_right _ _)
    (maxLin_mu_bound hs₁ hs₂ (hs₂.trans hd₂) hμ.le hcond hh_sq)

/-- **Transpose-Dual Bonferroni Linear Test Risk Bound** (`maxLinTest₂`). -/
theorem lem_maxlinear_test₂ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_h > 0, ∃ C_μ > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      C_μ * ((d₁ : ℝ) / ((s₂ : ℝ) * s₁ ^ 2) * Real.log (Real.exp 1 * d₂.choose s₂)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (maxLinTest₂ s₂ (C_h * √(Real.log (Real.exp 1 * d₂.choose s₂)))) ≤ α := by
  obtain ⟨C_h, hCh, C_μ, hCμ, hmain⟩ := lem_maxlinear_test hα0 hα1
  refine ⟨C_h, hCh, C_μ, hCμ, fun hs₁ hd₁ hs₂ hd₂ hμ hcond ↦ ?_⟩
  rw [testRisk_maxLinTest₂]; exact hmain hs₂ hd₂ hs₁ hd₁ hμ hcond

private lemma truncChiSq_null_sqrt_le {d₂ s₂ : ℕ} {τ r u B : ℝ} (hs₂ : 0 < (s₂ : ℝ))
    (hr : 0 ≤ r) (hexp : Real.exp (-τ ^ 2 / 2) ≤ (1 + r)⁻¹)
    (hdru : (d₂ : ℝ) * u ≤ (s₂ : ℝ) ^ 2 * B * r) (hB : 0 ≤ B) :
    √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) ≤ (s₂ : ℝ) * √B := by
  have h1 : (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u ≤ (s₂ : ℝ) ^ 2 * B :=
    calc (d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u = ((d₂ : ℝ) * u) * Real.exp (-τ ^ 2 / 2) := by ring
      _ ≤ ((s₂ : ℝ) ^ 2 * B * r) * (1 + r)⁻¹ := by gcongr
      _ = ((s₂ : ℝ) ^ 2 * B) * (r / (1 + r)) := by ring
      _ ≤ ((s₂ : ℝ) ^ 2 * B) * 1 := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      _ = _ := mul_one _
  exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs₂.le])

private lemma truncChiSq_alt_half_le {α K Lmin C C_h C_μ L₀ r M τ h q : ℝ} {s₂ d₂ : ℕ}
    (hα0 : 0 < α) (hK : 0 < K) (hLmin : 0 < Lmin) (hKM : K ≤ M) (hr : 0 ≤ r) (hs₂ : 1 ≤ s₂)
    (hd₂_le : (d₂ : ℝ) ≤ (r / Lmin) * (s₂ : ℝ) ^ 2) (hC : 2 ≤ C)
    (hCμ_max : max (max 1 (max (9 * C) (4 * C_h)))
      (max (2304 / (α * K)) (2304 * (C * √C) / (α * Lmin * √K))) ≤ C_μ)
    (hτ_eq : τ = √(C * M)) (hexp : Real.exp (-τ ^ 2 / 2) ≤ (1 + r)⁻¹) (hq_nn : 0 ≤ q)
    (hL₀ : 0 ≤ L₀) (hh_le : h ≤ C_h * ((s₂ : ℝ) * M + L₀))
    (hA₀ : C_μ * ((s₂ : ℝ) * M + L₀) ≤ (s₂ : ℝ) * q ^ 2) :
    3 * τ ≤ q ∧ 2 * h ≤ (s₂ : ℝ) * q ^ 2 / 2 ∧
      576 / ((s₂ : ℝ) * q ^ 2) + 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) /
        ((s₂ : ℝ) * q ^ 2) ^ 2 ≤ α / 2 := by
  simp only [max_le_iff] at hCμ_max; obtain ⟨⟨hCμ_one, h9C, h4Ch⟩, hCμ_1, hCμ_2⟩ := hCμ_max
  have hs₂_ge : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hs₂p : (0 : ℝ) < s₂ := by linarith
  have hCμp : 0 < C_μ := by linarith
  have hMp : 0 < M := hK.trans_le hKM
  have hCp : 0 < C := by linarith
  have hτn : 0 ≤ τ := by rw [hτ_eq]; exact Real.sqrt_nonneg _
  have hA₀_M : C_μ * (s₂ : ℝ) * M ≤ (s₂ : ℝ) * q ^ 2 := by nlinarith
  have hm_τ : 3 * τ ≤ q := by
    have h1 : C_μ * M ≤ q ^ 2 := (mul_le_mul_iff_right₀ hs₂p).mp (by linarith)
    have : (3 * τ) ^ 2 ≤ q ^ 2 := by rw [hτ_eq, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    nlinarith
  have hh_alt : 2 * h ≤ (s₂ : ℝ) * q ^ 2 / 2 := by
    have : 0 ≤ (s₂ : ℝ) * M + L₀ := by positivity
    nlinarith
  have hterm1 : 576 / ((s₂ : ℝ) * q ^ 2) ≤ α / 4 := by
    have h1 : C_μ * K ≤ (s₂ : ℝ) * q ^ 2 :=
      calc C_μ * K = C_μ * 1 * K := by ring
        _ ≤ C_μ * (s₂ : ℝ) * M := by gcongr
        _ ≤ _ := hA₀_M
    refine (div_le_div_of_nonneg_left (by norm_num) (mul_pos hCμp hK) h1).trans ?_
    rw [div_le_div_iff₀ (mul_pos hCμp hK) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hCμ_1 (mul_pos hα0 hK).le
    rw [mul_div_cancel₀ _ (mul_pos hα0 hK).ne'] at this; linarith
  have hterm2 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
      α / 4 := by
    have hτ3 : τ ^ 3 = (C * √C) * (M * √M) := by
      rw [hτ_eq, pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul hCp.le]; ring
    have h1rp : 0 < 1 + r := by linarith
    have hsqM : √M ≠ 0 := (Real.sqrt_pos.mpr hMp).ne'
    have hsqKp : 0 < √K := Real.sqrt_pos.mpr hK
    have hstep1 : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) / ((s₂ : ℝ) * q ^ 2) ^ 2 ≤
        (576 * (C * √C) / (C_μ ^ 2 * Lmin * √M)) * (r / (1 + r)) := by
      have hnum : 576 * τ ^ 3 * Real.exp (-τ ^ 2 / 2) * (d₂ : ℝ) ≤
          576 * (C * √C * (M * √M)) * (1 + r)⁻¹ * ((r / Lmin) * (s₂ : ℝ) ^ 2) := by
        rw [hτ3]; gcongr
      have hden : (C_μ * (s₂ : ℝ) * M) ^ 2 ≤ ((s₂ : ℝ) * q ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hA₀_M 2
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
      field_simp [hMp.ne', hsqM, hs₂p.ne', hCμp.ne', h1rp.ne', hLmin.ne']
      simp only [Real.sq_sqrt hMp.le]
    have hden : C_μ * Lmin * √K ≤ C_μ ^ 2 * Lmin * √M := by
      have hC_sq : C_μ ≤ C_μ ^ 2 := le_self_pow₀ hCμ_one (by norm_num)
      have hKM_sq : √K ≤ √M := Real.sqrt_le_sqrt hKM
      gcongr
    have hstep2 : (576 * (C * √C) / (C_μ ^ 2 * Lmin * √M)) * (r / (1 + r)) ≤
        576 * (C * √C) / (C_μ * Lmin * √K) :=
      (mul_le_mul_of_nonneg_left ((div_le_one h1rp).mpr (by linarith)) (by positivity)).trans
        (by rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hstep3 : 576 * (C * √C) / (C_μ * Lmin * √K) ≤ α / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hCμ_2 (by positivity : 0 ≤ α * Lmin * √K)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith
    exact hstep1.trans (hstep2.trans hstep3)
  exact ⟨hm_τ, hh_alt, by linarith⟩

/-- **Truncated $\chi^2$ Test Risk Bound** (`\ref{lem:linear-trunc-test}`). -/
theorem lem_linear_trunc_test {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ → c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 →
      C_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (truncChiSqTest₁ (tauTruncChiSq₁ (max (Real.log (1 + c))⁻¹ 2) s₂ d₂)
          (C_h * s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2))) ≤ α := by
  have hK : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  let K := Real.log (1 + c); let C := max K⁻¹ 2; let u := Real.log (2 / α)
  have hu_pos : 0 < u := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  let C_h := 9 * (√u + u) / K
  let C_μ :=
    max (max 1 (max (9 * C) (4 * C_h))) (max (2304 / (α * K)) (2304 * (C * √C) / (α * 1 * √K)))
  refine ⟨C_μ, zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)), C_h,
    by positivity, fun {s₁ s₂ d₁ d₂ μ} hs₁ hd₁ hs₂ hd₂ hμ hcd hcond ↦
      testRisk_le_of_sum_le hd₁ hd₂ fun X hX ↦ ?_⟩
  let r := (d₂ : ℝ) / (s₂ : ℝ) ^ 2; let M := Real.log (1 + r)
  let τ := tauTruncChiSq₁ C s₂ d₂; let h := C_h * (s₂ : ℝ) * M
  have hKM : K ≤ M := Real.log_le_log (by linarith) (by linarith)
  have hτ_ge1 : 1 ≤ τ := one_le_tauTruncChiSq₁ hc hcd (le_max_left _ _)
  have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r)⁻¹ :=
    exp_neg_half_sq_tauTruncChiSq₁_le (le_max_right _ _) s₂ d₂
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁; have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_ge : 1 ≤ d₁ := hs₁.trans hd₁; have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_ge
  have hs₂_ge : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | truncChiSqTest₁ τ h Y = 1} ≤ α / 2 := by
    have hsqrt_le : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) ≤ (s₂ : ℝ) * √u :=
      truncChiSq_null_sqrt_le hs₂p (by positivity) hexp_τ
        (by dsimp [r]; field_simp [hs₂p.ne']; exact le_rfl) hu_pos.le
    have hh_null : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h := by
      have hu_s2 : u ≤ (s₂ : ℝ) * u := le_mul_of_one_le_left hu_pos.le hs₂_ge
      have hCh_eq : 9 * (√u + u) = C_h * K := by dsimp [C_h]; rw [div_mul_cancel₀ _ hK.ne']
      calc 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u)
          ≤ 9 * ((s₂ : ℝ) * √u + (s₂ : ℝ) * u) := by gcongr
        _ = (s₂ : ℝ) * (C_h * K) := by rw [← hCh_eq]; ring
        _ = C_h * (s₂ : ℝ) * K := by ring
        _ ≤ C_h * (s₂ : ℝ) * M := by gcongr
    have hexp_u : Real.exp (-u) = α / 2 := by
      dsimp [u]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    exact hexp_u ▸ prob_truncChiSqTest₁_null_le hd₁_ge hτ_ge1 hu_pos.le hh_null
  have hm_sq : C_μ * ((s₂ : ℝ) * M + 0) ≤ (s₂ : ℝ) * (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcond (by positivity : 0 ≤ (s₁ : ℝ) ^ 2 / d₁)
    rw [show C_μ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * M) * ((s₁ : ℝ) ^ 2 / d₁) = C_μ * M from by
        field_simp [hs₁p.ne', hd₁p.ne'],
      show μ ^ 2 * ((s₁ : ℝ) ^ 2 / d₁) = (μ * ((s₁ : ℝ) / √(d₁ : ℝ))) ^ 2 from by
        rw [mul_pow, div_pow, Real.sq_sqrt hd₁p.le]] at hmul
    nlinarith [hs₂p.le]
  obtain ⟨hm_τ, hh_alt, halt_le⟩ := truncChiSq_alt_half_le (h := h) hα0 hK zero_lt_one hKM
    (by positivity) hs₂ (by dsimp [r]; rw [div_one, div_mul_cancel₀ _ (sq_pos_of_pos hs₂p).ne'])
    (le_max_right _ _) le_rfl (tauTruncChiSq₁_def C s₂ d₂) hexp_τ (by positivity) le_rfl
    (by dsimp [h]; rw [add_zero, mul_assoc]) hm_sq
  have halt : (obsLaw X).real {Y | truncChiSqTest₁ τ h Y = 0} ≤ α / 2 :=
    (prob_truncChiSqTest₁_alt_le hs₁ hd₁ hs₂ hd₂ hμ hτ_ge1 hX hm_τ hh_alt).trans halt_le
  linarith

/-- **Transpose-Dual Truncated $\chi^2$ Test Risk Bound** (`truncChiSqTest₂`). -/
theorem lem_linear_trunc_test₂ {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ → c ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 →
      C_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (truncChiSqTest₂ (tauTruncChiSq₂ (max (Real.log (1 + c))⁻¹ 2) s₁ d₁)
          (C_h * s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2))) ≤ α := by
  obtain ⟨C_μ, hCμ, C_h, hCh, hmain⟩ := lem_linear_trunc_test hα0 hα1 hc
  refine ⟨C_μ, hCμ, C_h, hCh, fun hs₁ hd₁ hs₂ hd₂ hμ hcd hcond ↦ ?_⟩
  rw [testRisk_truncChiSqTest₂, tauTruncChiSq₂_def]; exact hmain hs₂ hd₂ hs₁ hd₁ hμ hcd hcond

private lemma lem_max_trunc_test_core {α c Lmin : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hLmin : 0 < Lmin) (L : ℕ → ℕ → ℝ)
    (hL_lb : ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ →
      c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L s₁ d₁ → Lmin ≤ L s₁ d₁)
    (hL_log : ∀ {s₁ d₁ : ℕ}, s₁ ≤ d₁ → Real.log (d₁.choose s₁ : ℝ) ≤ L s₁ d₁) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L s₁ d₁ →
      C_μ * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L s₁ d₁) +
        ((s₁ : ℝ) * s₂)⁻¹ * L s₁ d₁) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (maxTruncChiSqTest₁ s₁
          (√(max (Real.log (1 + c))⁻¹ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L s₁ d₁)))
          (C_h * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * L s₁ d₁) + L s₁ d₁))) ≤ α := by
  have hK : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
  let K := Real.log (1 + c); let C := max K⁻¹ 2
  have hlog2α : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  let B := Real.log (2 / α) / Lmin + 1; let C_h := 9 * max (√B / K) B
  let C_μ :=
    max (max 1 (max (9 * C) (4 * C_h))) (max (2304 / (α * K)) (2304 * (C * √C) / (α * Lmin * √K)))
  refine ⟨C_μ, zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)), C_h,
    by positivity, fun {s₁ s₂ d₁ d₂ μ} hs₁ hd₁ hs₂ hd₂ hμ hcd hcond ↦
      testRisk_le_of_sum_le hd₁ hd₂ fun X hX ↦ ?_⟩
  let Lv := L s₁ d₁; let r := (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Lv
  let M := Real.log (1 + r); let τ := √(C * M); let h := C_h * ((s₂ : ℝ) * M + Lv)
  have hL : Lmin ≤ Lv := hL_lb hs₁ hd₁ hs₂ hd₂ hcd
  have hKM : K ≤ M := Real.log_le_log (by linarith) (by linarith)
  have hτ_ge1 : 1 ≤ τ := one_le_sqrt_mul_log_one_add hc hcd (le_max_left _ _)
  have hexp_τ : Real.exp (-τ ^ 2 / 2) ≤ (1 + r)⁻¹ :=
    exp_neg_half_sq_sqrt_mul_log_le (le_max_right _ _)
      (mul_nonneg (by positivity) (hLmin.le.trans hL))
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁; have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hch_pos : (0 : ℝ) < d₁.choose s₁ := by exact_mod_cast Nat.choose_pos hd₁
  have hnull : (obsLaw (0 : Matrix (Fin d₁) (Fin d₂) ℝ)).real
      {Y | maxTruncChiSqTest₁ s₁ τ h Y = 1} ≤ α / 2 := by
    let u := Real.log (2 / α) + Real.log (d₁.choose s₁)
    have hlog_ch : 0 ≤ Real.log (d₁.choose s₁) :=
      Real.log_nonneg (by exact_mod_cast Nat.choose_pos hd₁)
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hlog_2α_le : Real.log (2 / α) ≤ (Real.log (2 / α) / Lmin) * Lv := by
      calc Real.log (2 / α) = (Real.log (2 / α) / Lmin) * Lmin := (div_mul_cancel₀ _ hLmin.ne').symm
        _ ≤ (Real.log (2 / α) / Lmin) * Lv := by gcongr
    have hu_le_BL : u ≤ B * Lv := by dsimp [u, B]; linarith [hL_log hd₁]
    have hdru : (d₂ : ℝ) * u ≤ (s₂ : ℝ) ^ 2 * B * r :=
      calc (d₂ : ℝ) * u ≤ (d₂ : ℝ) * (B * Lv) := by gcongr
        _ = (s₂ : ℝ) ^ 2 * B * r := by dsimp [r]; field_simp [hs₂p.ne']
    have hsqrt_le : √((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) ≤ (s₂ : ℝ) * √B :=
      truncChiSq_null_sqrt_le hs₂p (mul_nonneg (by positivity) (hLmin.le.trans hL)) hexp_τ hdru
        (by dsimp [B]; positivity)
    have hh_null : 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u) ≤ h := by
      have h9sB : 9 * √B ≤ C_h * K := by
        have h1 : √B / K ≤ C_h / 9 := by dsimp [C_h]; linarith [le_max_left (√B / K) B]
        calc 9 * √B = 9 * (√B / K * K) := by rw [div_mul_cancel₀ _ hK.ne']
          _ ≤ 9 * (C_h / 9 * K) := by gcongr
          _ = C_h * K := by ring
      have h9B : 9 * B ≤ C_h := by dsimp [C_h]; linarith [le_max_right (√B / K) B]
      have hLv_nn : 0 ≤ Lv := hLmin.le.trans hL
      calc 9 * (√((d₂ : ℝ) * Real.exp (-τ ^ 2 / 2) * u) + u)
          ≤ 9 * ((s₂ : ℝ) * √B + B * Lv) := by gcongr
        _ = (s₂ : ℝ) * (9 * √B) + (9 * B) * Lv := by ring
        _ ≤ (s₂ : ℝ) * (C_h * K) + C_h * Lv := by gcongr
        _ ≤ (s₂ : ℝ) * (C_h * M) + C_h * Lv := by gcongr
        _ = h := by dsimp [h]; ring
    have hexp_u : (d₁.choose s₁ : ℝ) * Real.exp (-u) = α / 2 := by
      dsimp [u]; rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity),
        Real.exp_neg, Real.exp_log hch_pos]; field_simp [hch_pos.ne']
    exact hexp_u ▸ prob_maxTruncChiSqTest₁_null_le hs₁ hd₁ hτ_ge1 hu_pos.le hh_null
  have hA₀ : C_μ * ((s₂ : ℝ) * M + Lv) ≤ (s₂ : ℝ) * (μ * √(s₁ : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcond (by positivity : 0 ≤ (s₁ : ℝ) * s₂)
    rw [show C_μ * ((s₁ : ℝ)⁻¹ * M + ((s₁ : ℝ) * s₂)⁻¹ * Lv) * ((s₁ : ℝ) * s₂) =
        C_μ * ((s₂ : ℝ) * M + Lv) from by field_simp [hs₁p.ne', hs₂p.ne']] at hmul
    rw [mul_pow, Real.sq_sqrt hs₁p.le]; linarith
  have hd₂_le : (d₂ : ℝ) ≤ (r / Lmin) * (s₂ : ℝ) ^ 2 :=
    calc (d₂ : ℝ) = ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Lmin) / Lmin * (s₂ : ℝ) ^ 2 := by
          field_simp [hs₂p.ne', hLmin.ne']
      _ ≤ ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Lv) / Lmin * (s₂ : ℝ) ^ 2 := by gcongr
      _ = (r / Lmin) * (s₂ : ℝ) ^ 2 := rfl
  obtain ⟨hm_τ, hh_alt, halt_le⟩ := truncChiSq_alt_half_le (h := h) hα0 hK hLmin hKM
    (mul_nonneg (by positivity) (hLmin.le.trans hL)) hs₂ hd₂_le (le_max_right _ _) le_rfl rfl
    hexp_τ (by positivity) (hLmin.le.trans hL) le_rfl hA₀
  have hh_alt' : 2 * h ≤ (s₁ : ℝ) * s₂ * μ ^ 2 / 2 := by
    rwa [mul_pow, Real.sq_sqrt hs₁p.le, show (s₂ : ℝ) * (μ ^ 2 * s₁) = s₁ * s₂ * μ ^ 2 by ring]
      at hh_alt
  have halt : (obsLaw X).real {Y | maxTruncChiSqTest₁ s₁ τ h Y = 0} ≤ α / 2 := by
    refine (prob_maxTruncChiSqTest₁_alt_le hs₁ hd₁ hs₂ hd₂ hμ hτ_ge1 hX hm_τ hh_alt').trans ?_
    rwa [mul_pow, Real.sq_sqrt hs₁p.le, show (s₂ : ℝ) * (μ ^ 2 * s₁) = s₁ * s₂ * μ ^ 2 by ring]
      at halt_le
  linarith

/-- **Bonferroni Truncated $\chi^2$ Test Risk Bound** (`\ref{lem:max-trunc-test}` in `e * choose`
form used in `deltaC`). -/
theorem lem_max_trunc_test {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) →
      C_μ * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₁.choose s₁)) +
        ((s₁ : ℝ) * s₂)⁻¹ * Real.log (Real.exp 1 * d₁.choose s₁)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (maxTruncChiSqTest₁ s₁
          (tauMaxTruncChiSq₁ (max (Real.log (1 + c))⁻¹ 2) s₁ s₂ d₁ d₂)
          (C_h * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
              Real.log (Real.exp 1 * d₁.choose s₁)) +
            Real.log (Real.exp 1 * d₁.choose s₁)))) ≤ α := by
  simpa only [← tauMaxTruncChiSq₁_def] using lem_max_trunc_test_core hα0 hα1 hc zero_lt_one
    (fun s₁ d₁ ↦ Real.log (Real.exp 1 * d₁.choose s₁))
    (fun _ hd₁ _ _ _ ↦ log_exp_mul_choose_ge_one hd₁) fun {s₁ d₁} hd₁ ↦ Real.log_le_log
      (by exact_mod_cast Nat.choose_pos hd₁)
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one))

/-- **Bonferroni Truncated $\chi^2$ Test Risk Bound** (exact `\ref{lem:max-trunc-test}` form
using $\log \binom{d_1}{s_1}$). -/
theorem lem_max_trunc_test_choose {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      c ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ) →
      C_μ * ((s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
        ((s₁ : ℝ) * s₂)⁻¹ * Real.log (d₁.choose s₁ : ℝ)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (maxTruncChiSqTest₁ s₁
          (√(max (Real.log (1 + c))⁻¹ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 *
            Real.log (d₁.choose s₁ : ℝ))))
          (C_h * (s₂ * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (d₁.choose s₁ : ℝ)) +
            Real.log (d₁.choose s₁ : ℝ)))) ≤ α :=
  lem_max_trunc_test_core hα0 hα1 hc (Real.log_pos one_lt_two)
    (fun s₁ d₁ ↦ Real.log (d₁.choose s₁ : ℝ))
    (fun {s₁ s₂ d₁ d₂} _ _ _ _ hcd ↦ by
      have hlog_pos : 0 < Real.log (d₁.choose s₁ : ℝ) :=
        pos_of_mul_pos_right (hc.trans_le hcd) (by positivity)
      have h1 : 1 < d₁.choose s₁ := by exact_mod_cast (Real.log_pos_iff (by positivity)).mp hlog_pos
      exact Real.log_le_log two_pos (by exact_mod_cast h1))
    fun _ ↦ le_rfl

/-- **Transpose-Dual Bonferroni Truncated $\chi^2$ Test Risk Bound** (`maxTruncChiSqTest₂`). -/
theorem lem_max_trunc_test₂ {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    ∃ C_μ > 0, ∃ C_h > 0, ∀ {s₁ s₂ d₁ d₂ : ℕ} {μ : ℝ},
      1 ≤ s₁ → s₁ ≤ d₁ → 1 ≤ s₂ → s₂ ≤ d₂ → 0 < μ →
      c ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₂.choose s₂) →
      C_μ * ((s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
          Real.log (Real.exp 1 * d₂.choose s₂)) +
        ((s₂ : ℝ) * s₁)⁻¹ * Real.log (Real.exp 1 * d₂.choose s₂)) ≤ μ ^ 2 →
      testRisk s₁ s₂ d₁ d₂ μ
        (maxTruncChiSqTest₂ s₂
          (tauMaxTruncChiSq₂ (max (Real.log (1 + c))⁻¹ 2) s₁ s₂ d₁ d₂)
          (C_h * (s₁ * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2 *
              Real.log (Real.exp 1 * d₂.choose s₂)) +
            Real.log (Real.exp 1 * d₂.choose s₂)))) ≤ α := by
  obtain ⟨C_μ, hCμ, C_h, hCh, hmain⟩ := lem_max_trunc_test hα0 hα1 hc
  refine ⟨C_μ, hCμ, C_h, hCh, fun hs₁ hd₁ hs₂ hd₂ hμ hcd hcond ↦ ?_⟩
  rw [testRisk_maxTruncChiSqTest₂, tauMaxTruncChiSq₂_def]; exact hmain hs₂ hd₂ hs₁ hd₁ hμ hcd hcond

end AppendixB

end Papers.arxiv_2605_09569

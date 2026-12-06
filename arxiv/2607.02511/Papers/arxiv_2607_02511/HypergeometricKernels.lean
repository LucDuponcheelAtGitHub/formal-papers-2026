module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "A Probabilistic Sign Rule
   for Quotients of Positive Series and Integral Transforms", arXiv:2607.02511,
   https://arxiv.org/abs/2607.02511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2607_02511.PowerSeriesWeights
public import Papers.arxiv_2607_02511.VarianceRule
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution

/-!
# Parameter Kernels and Regularity for Generalized Hypergeometric Series

This module formalizes the convergence domain, upper and lower parameter kernels, digamma/trigamma
derivatives, and dominated differentiation infrastructure for Subsection 3.1 of
`arXiv:2607.02511` in Lean with standard axioms.

## Source correspondence

* Subsection 3.1: `HypergeomConverges`, `hypergeomDomain`,
  `hypergeomUpperKernel`, `hypergeomLowerKernel`, `strictMonoOn_hypergeomUpperKernel`,
  `strictAntiOn_hypergeomLowerKernel`, `monotonicitySign_hypergeomUpperKernel`,
  `monotonicitySign_hypergeomLowerKernel`, `hasDerivAt_ascPochhammer`,
  `hasDerivAt_inv_ascPochhammer`, `hasDerivAt_hypergeomUpperKernel`,
  `deriv_hypergeomLowerKernel_eq_polygamma_sub`, `deriv_hypergeomLowerKernel_eq_sum_sq`.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Generalized Hypergeometric Series Convergence and Positivity -/

/-- Standard convergence regime for ${}_pF_q(\mathbf{a}; \mathbf{b}; x)$: either $p \le q$
(entire convergence on $\mathbb{R}$) or $p = q + 1$ with $|x| < 1$. -/
@[expose, nolint defsWithUnderscore]
def HypergeomConverges (p q : ℕ) (x : ℝ) : Prop :=
  p ≤ q ∨ (p = q + 1 ∧ |x| < 1)

/-- Unfolding identity for `HypergeomConverges`. -/
theorem hypergeomConverges_def (p q : ℕ) (x : ℝ) :
    HypergeomConverges p q x ↔ p ≤ q ∨ (p = q + 1 ∧ |x| < 1) :=
  Iff.rfl

/-- Evaluation simp lemma for `HypergeomConverges`. -/
@[simp, grind =]
theorem hypergeomConverges_iff (p q : ℕ) (x : ℝ) :
    HypergeomConverges p q x ↔ p ≤ q ∨ (p = q + 1 ∧ |x| < 1) :=
  Iff.rfl

/-- Positive real convergence domain $\{x > 0 \mid \mathrm{HypergeomConverges}\ p\ q\ x\}$ of
${}_pF_q(\mathbf{a}; \mathbf{b}; x)$. -/
@[expose, nolint defsWithUnderscore]
def hypergeomDomain (p q : ℕ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ HypergeomConverges p q x}

/-- Unfolding identity for `hypergeomDomain`. -/
theorem hypergeomDomain_def (p q : ℕ) :
    hypergeomDomain p q = {x : ℝ | 0 < x ∧ HypergeomConverges p q x} :=
  rfl

/-- Membership characterization for `hypergeomDomain`. -/
@[simp, grind =]
theorem mem_hypergeomDomain_iff {p q : ℕ} {x : ℝ} :
    x ∈ hypergeomDomain p q ↔ 0 < x ∧ HypergeomConverges p q x :=
  Iff.rfl

/-- `hypergeomDomain p q` is a subset of $(0, \infty)$. -/
theorem hypergeomDomain_subset_Ioi (p q : ℕ) : hypergeomDomain p q ⊆ Set.Ioi 0 :=
  fun _ hx ↦ hx.1

private lemma hypergeomDomain_eq_cases (p q : ℕ) :
    (p ≤ q ∧ hypergeomDomain p q = Set.Ioi 0) ∨
      (¬ p ≤ q ∧ p = q + 1 ∧ hypergeomDomain p q = Set.Ioo 0 1) ∨
      (¬ p ≤ q ∧ p ≠ q + 1 ∧ hypergeomDomain p q = ∅) := by
  by_cases hpq : p ≤ q
  · exact Or.inl ⟨hpq, by ext x; simp [hpq]⟩
  · by_cases hpq1 : p = q + 1
    · refine Or.inr (Or.inl ⟨hpq, hpq1, ?_⟩); ext x
      simp only [mem_hypergeomDomain_iff, hypergeomConverges_iff, hpq1, Nat.not_succ_le_self,
        false_or, true_and, mem_Ioo, abs_lt]
      exact ⟨fun ⟨hx0, _, hx1⟩ ↦ ⟨hx0, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, by linarith, hx1⟩⟩
    · exact Or.inr (Or.inr ⟨hpq, hpq1, by ext x; simp [hpq, hpq1]⟩)

/-- `hypergeomDomain p q` is open in $\mathbb{R}$. -/
theorem isOpen_hypergeomDomain (p q : ℕ) : IsOpen (hypergeomDomain p q) := by
  rcases hypergeomDomain_eq_cases p q with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
  exacts [isOpen_Ioi, isOpen_Ioo, isOpen_empty]

/-- `hypergeomDomain p q` is convex. -/
theorem convex_hypergeomDomain (p q : ℕ) : Convex ℝ (hypergeomDomain p q) := by
  rcases hypergeomDomain_eq_cases p q with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
  exacts [convex_Ioi 0, convex_Ioo 0 1, convex_empty]

/-- Every point in `hypergeomDomain p q` is strictly dominated by another point in
`hypergeomDomain p q`. -/
theorem exists_gt_mem_hypergeomDomain {p q : ℕ} {b : ℝ} (hb : b ∈ hypergeomDomain p q) :
    ∃ r ∈ hypergeomDomain p q, b < r := by
  rcases hb with ⟨hb_pos, hpq | ⟨hpq1, hba⟩⟩
  · exact ⟨b + 1, ⟨by linarith, Or.inl hpq⟩, by linarith⟩
  · have hb1 : b < 1 := (abs_lt.mp hba).2
    exact ⟨(b + 1) / 2, ⟨by linarith, Or.inr ⟨hpq1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩⟩,
      by linarith⟩

private lemma ascPochhammer_eval_eq_prod_range_real (t : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval t = ∏ i ∈ Finset.range n, (t + i) :=
  Nat.rec (by simp) (fun k ih ↦ by rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]) n

private lemma ascPochhammer_eval_pos_of_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval t := by
  rw [ascPochhammer_eval_eq_prod_range_real]
  exact Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg i)

/-- Termwise summability of ${}_pF_q(\mathbf{a}; \mathbf{b}; x)$ for $p \le q$, all
$x \in \mathbb{R}$, and $b_j > 0$. -/
theorem summable_generalized_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℝ) {b : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) (x : ℝ) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b x k) := by
  let M : ℝ := ∑ i : Fin p, |a i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (M + 2 * (2 ^ q * |x|) + 1)
  have hxq_nn : 0 ≤ 2 * (2 ^ q * |x|) := by positivity
  have hstep : ∀ k : ℕ, K ≤ k →
      ‖Hypergeometric.generalizedCoeff a b x (k + 1)‖ ≤
        (1 / 2 : ℝ) * ‖Hypergeometric.generalizedCoeff a b x k‖ := by
    intro k hKk
    have hKk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hprod_le : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ),
        (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → ∏ i, f i ≤ ∏ i, g i := by
      intro ι _ _ f g hf0 hfg
      refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hfg i) ih (Finset.prod_nonneg fun j _ ↦ hf0 j) ((hf0 i).trans (hfg i))
    have hnum_prod : ∏ i : Fin p, |a i + (k : ℝ)| ≤ (2 * (k : ℝ)) ^ q := by
      refine (hprod_le _ _ (fun _ ↦ abs_nonneg _) fun i ↦ ?_).trans
        ((by simp : ∏ _i : Fin p, (2 * (k : ℝ)) = (2 * (k : ℝ)) ^ p).trans_le
          (pow_le_pow_right₀ (by linarith) hpq))
      have hiM := Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)
      linarith [abs_add_le (a i) (k : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    have hden_prod : (k : ℝ) ^ q ≤ ∏ j : Fin q, (b j + (k : ℝ)) :=
      (by simp : (k : ℝ) ^ q = ∏ _j : Fin q, (k : ℝ)).trans_le
        (hprod_le _ _ (fun _ ↦ Nat.cast_nonneg k) fun j ↦ by linarith [hb j])
    have hden_pos : 0 < ∏ j : Fin q, (b j + (k : ℝ)) := Finset.prod_pos fun j _ ↦ by linarith [hb j]
    have hcoeff_succ : ‖Hypergeometric.generalizedCoeff a b x (k + 1)‖ =
        ‖Hypergeometric.generalizedCoeff a b x k‖ *
          (((∏ i : Fin p, |a i + (k : ℝ)|) * |x|) /
            (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ)))) := by
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
      simp only [ascPochhammer_succ_eval, Finset.prod_mul_distrib, pow_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, abs_div, abs_mul,
        Finset.abs_prod]
      have hprod_b_ne : (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)|) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ abs_pos.mpr (ascPochhammer_eval_pos_of_pos (hb j) k).ne').ne'
      have hden_abs : ∏ j : Fin q, |b j + (k : ℝ)| = ∏ j : Fin q, (b j + (k : ℝ)) :=
        Finset.prod_congr rfl fun j _ ↦ abs_of_pos (by linarith [hb j])
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
      rw [abs_of_pos hk1_pos, abs_of_pos hfact_pos, hden_abs]
      field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, hprod_b_ne, hden_pos.ne', hk1_pos.ne']
    have hrat_le : ((∏ i : Fin p, |a i + (k : ℝ)|) * |x|) /
        (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ))) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      calc (∏ i : Fin p, |a i + (k : ℝ)|) * |x| * 2
          ≤ ((2 * (k : ℝ)) ^ q) * |x| * 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_prod (abs_nonneg x))
              (by norm_num)
        _ = (2 * (2 ^ q * |x|)) * (k : ℝ) ^ q := by rw [mul_pow]; ring
        _ ≤ ((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ)) :=
            mul_le_mul (by linarith) hden_prod (by positivity) (by positivity)
        _ = 1 * (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ))) := (one_mul _).symm
    rw [hcoeff_succ]
    exact (mul_le_mul_of_nonneg_left hrat_le (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hgeom : ∀ m : ℕ, ‖Hypergeometric.generalizedCoeff a b x (m + K)‖ ≤
      ‖Hypergeometric.generalizedCoeff a b x K‖ * (1 / 2 : ℝ) ^ m := Nat.rec (by simp) fun d ih ↦ by
    rw [Nat.succ_add]; exact (hstep _ (Nat.le_add_left K d)).trans
      ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring))
  exact (summable_nat_add_iff K).mp <| Summable.of_norm <|
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgeom

/-- Termwise summability of ${}_pF_q(\mathbf{a}; \mathbf{b}; x)$ for $p = q + 1$, $|x| < 1$,
and $b_j > 0$. -/
theorem summable_generalized_of_eq_add_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℝ)
    {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b x k) := by
  have hnr : Hypergeometric.NonResonantLower (fun j : Fin q ↦ (b j : ℂ)) := by
    rw [Hypergeometric.nonResonantLower_iff]; intro j m hzero
    exact (add_pos_of_pos_of_nonneg (hb j) (Nat.cast_nonneg m)).ne'
      (Complex.ofReal_eq_zero.mp (by simpa using hzero))
  have hsumC := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one
    (le_of_eq hpq) (fun i : Fin p ↦ (a i : ℂ)) hnr (z := (x : ℂ)) (by simpa using hx)
  exact Complex.summable_ofReal.mp
    (hsumC.congr fun k ↦ (Hypergeometric.map_generalizedCoeff (algebraMap ℝ ℂ) a b x k).symm)

/-- Termwise summability of ${}_pF_q(\mathbf{a}; \mathbf{b}; x)$ across
`HypergeomConverges p q x`. -/
theorem summable_generalized_of_converges {p q : ℕ} (a : Fin p → ℝ) {b : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) {x : ℝ} (hx : HypergeomConverges p q x) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b x k) := by
  rcases hx with hpq | ⟨hpq1, hxa⟩
  exacts [summable_generalized_of_le hpq a hb x, summable_generalized_of_eq_add_one hpq1 a hb hxa]

/-- Every hypergeometric series coefficient is strictly positive when $a_i > 0$, $b_j > 0$, and
$x > 0$. -/
theorem generalizedCoeff_pos {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < Hypergeometric.generalizedCoeff a b x k := by
  rw [Hypergeometric.generalizedCoeff_def]
  exact div_pos
    (mul_pos (Finset.prod_pos fun i _ ↦ ascPochhammer_eval_pos_of_pos (ha i) k) (pow_pos hx k))
    (mul_pos (Nat.cast_pos.mpr k.factorial_pos)
      (Finset.prod_pos fun j _ ↦ ascPochhammer_eval_pos_of_pos (hb j) k))

/-- Every hypergeometric series coefficient is nonnegative when $a_i > 0$, $b_j > 0$, and
$x \ge 0$. -/
theorem generalizedCoeff_nonneg {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ Hypergeometric.generalizedCoeff a b x k := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · cases k <;> simp
  · exact (generalizedCoeff_pos ha hb hx_pos k).le

/-- Strict positivity ${}_pF_q(\mathbf{a}; \mathbf{b}; x) > 0$ for $a_i, b_j > 0$ and $x \ge 0$ in
the convergence domain. -/
theorem generalized_pos {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) {x : ℝ} (hx0 : 0 ≤ x) (hx : HypergeomConverges p q x) :
    0 < Hypergeometric.generalized a b x := by
  rw [Hypergeometric.generalized_def]
  exact (by simp : 0 < Hypergeometric.generalizedCoeff a b x 0).trans_le
    ((summable_generalized_of_converges a hb hx).le_tsum 0
      fun k _ ↦ generalizedCoeff_nonneg ha hb hx0 k)

/-! ### 2. Upper and Lower Parameter Kernels and Pochhammer Derivatives -/

/-- Upper parameter kernel $K_\lambda^{\mathrm{up}}(n) = \psi(\lambda + n) - \psi(\lambda)$ of
${}_pF_q$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hypergeomUpperKernel (l : ℝ) (n : ℕ) : ℝ :=
  Real.digamma (l + n) - Real.digamma l

/-- Unfolding identity for `hypergeomUpperKernel`. -/
theorem hypergeomUpperKernel_def (l : ℝ) (n : ℕ) :
    hypergeomUpperKernel l n = Real.digamma (l + n) - Real.digamma l := rfl

/-- Evaluation simp lemma for `hypergeomUpperKernel`. -/
@[simp, grind =]
theorem hypergeomUpperKernel_apply (l : ℝ) (n : ℕ) :
    hypergeomUpperKernel l n = Real.digamma (l + n) - Real.digamma l := rfl

/-- Lower parameter kernel $K_\lambda^{\mathrm{low}}(n) = -(\psi(\lambda + n) - \psi(\lambda))$
of ${}_pF_q$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hypergeomLowerKernel (l : ℝ) (n : ℕ) : ℝ :=
  -(Real.digamma (l + n) - Real.digamma l)

/-- Unfolding identity for `hypergeomLowerKernel`. -/
theorem hypergeomLowerKernel_def (l : ℝ) (n : ℕ) :
    hypergeomLowerKernel l n = -(Real.digamma (l + n) - Real.digamma l) := rfl

/-- Evaluation simp lemma for `hypergeomLowerKernel`. -/
@[simp, grind =]
theorem hypergeomLowerKernel_apply (l : ℝ) (n : ℕ) :
    hypergeomLowerKernel l n = -(Real.digamma (l + n) - Real.digamma l) := rfl

/-- `hypergeomLowerKernel` is the negation of `hypergeomUpperKernel`. -/
theorem hypergeomLowerKernel_eq_neg_upper (l : ℝ) (n : ℕ) :
    hypergeomLowerKernel l n = -hypergeomUpperKernel l n := rfl

/-- At $n = 0$, the upper parameter kernel vanishes. -/
theorem hypergeomUpperKernel_zero (l : ℝ) : hypergeomUpperKernel l 0 = 0 := by simp

/-- At $n = 0$, the lower parameter kernel vanishes. -/
theorem hypergeomLowerKernel_zero (l : ℝ) : hypergeomLowerKernel l 0 = 0 := by simp

/-- For $\lambda > 0$, $n \mapsto K_\lambda^{\mathrm{up}}(n)$ is strictly increasing on
$\mathbb{N}$. -/
theorem strictMonoOn_hypergeomUpperKernel {l : ℝ} (hl : 0 < l) :
    StrictMonoOn (hypergeomUpperKernel l) Set.univ := fun m _ n _ hmn ↦
  sub_lt_sub_right (Real.strictMonoOn_digamma_Ioi
    (add_pos_of_pos_of_nonneg hl (Nat.cast_nonneg m))
    (add_pos_of_pos_of_nonneg hl (Nat.cast_nonneg n))
    (by linarith [Nat.cast_lt (α := ℝ).mpr hmn])) _

/-- For $\lambda > 0$, $n \mapsto K_\lambda^{\mathrm{low}}(n)$ is strictly decreasing on
$\mathbb{N}$. -/
theorem strictAntiOn_hypergeomLowerKernel {l : ℝ} (hl : 0 < l) :
    StrictAntiOn (hypergeomLowerKernel l) Set.univ :=
  fun _ _ _ _ hmn ↦ neg_lt_neg (strictMonoOn_hypergeomUpperKernel hl trivial trivial hmn)

/-- For $\lambda > 0$, the upper parameter kernel has monotonicity sign $+1$. -/
theorem monotonicitySign_hypergeomUpperKernel {l : ℝ} (hl : 0 < l) :
    monotonicitySignOn Set.univ (hypergeomUpperKernel l) = 1 :=
  monotonicitySignOn_of_strictMonoOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
    (strictMonoOn_hypergeomUpperKernel hl)

/-- For $\lambda > 0$, the lower parameter kernel has monotonicity sign $-1$. -/
theorem monotonicitySign_hypergeomLowerKernel {l : ℝ} (hl : 0 < l) :
    monotonicitySignOn Set.univ (hypergeomLowerKernel l) = -1 :=
  monotonicitySignOn_of_strictAntiOn ⟨0, trivial, 1, trivial, Nat.zero_ne_one⟩
    (strictAntiOn_hypergeomLowerKernel hl)

private lemma ascPochhammer_eval_eq_Gamma_div {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (ascPochhammer ℝ n).eval t = Real.Gamma (t + n) / Real.Gamma t := by
  rw [ascPochhammer_eval_eq_prod_range_real, Real.Gamma_add_nat_div ht n]

private lemma hasDerivAt_log_Gamma_of_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ Real.log (Real.Gamma r)) (Real.digamma s) s := by
  have hne : ∀ m : ℕ, s ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Real.digamma_eq_deriv_log_Gamma hne]
  exact ((Real.differentiableAt_Gamma hne).log (Real.Gamma_pos_of_pos hs).ne').hasDerivAt

/-- Parameter derivative of $\Gamma(t + n) / \Gamma(t)$ at $t = \lambda > 0$:
$\partial_\lambda (\Gamma(\lambda + n) / \Gamma(\lambda)) =
(\Gamma(\lambda + n) / \Gamma(\lambda))\,K_\lambda^{\mathrm{up}}(n)$. -/
theorem hasDerivAt_Gamma_add_nat_div {l : ℝ} (hl : 0 < l) (n : ℕ) :
    HasDerivAt (fun t ↦ Real.Gamma (t + n) / Real.Gamma t)
      ((Real.Gamma (l + n) / Real.Gamma l) * hypergeomUpperKernel l n) l := by
  have hln : 0 < l + n := add_pos_of_pos_of_nonneg hl (Nat.cast_nonneg n)
  have hd1 : HasDerivAt (fun t ↦ Real.log (Real.Gamma (t + n))) (Real.digamma (l + n)) l := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma_of_pos hln).comp l ((hasDerivAt_id' l).add_const (n : ℝ))
  have hexp := (hd1.fun_sub (hasDerivAt_log_Gamma_of_pos hl)).exp
  rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hln),
    Real.exp_log (Real.Gamma_pos_of_pos hl)] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hl] with t ht
  rw [Real.exp_sub,
    Real.exp_log (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n))),
    Real.exp_log (Real.Gamma_pos_of_pos ht)]

/-- Parameter derivative of the ascending Pochhammer symbol $(t)_n$ at $t = \lambda > 0$. -/
theorem hasDerivAt_ascPochhammer {l : ℝ} (hl : 0 < l) (n : ℕ) :
    HasDerivAt (fun t ↦ (ascPochhammer ℝ n).eval t)
      ((ascPochhammer ℝ n).eval l * hypergeomUpperKernel l n) l := by
  rw [ascPochhammer_eval_eq_Gamma_div hl n]
  refine (hasDerivAt_Gamma_add_nat_div hl n).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hl] with t ht using ascPochhammer_eval_eq_Gamma_div ht n

/-- Parameter derivative of $((t)_n)^{-1}$ at $t = \lambda > 0$. -/
theorem hasDerivAt_inv_ascPochhammer {l : ℝ} (hl : 0 < l) (n : ℕ) :
    HasDerivAt (fun t ↦ ((ascPochhammer ℝ n).eval t)⁻¹)
      (((ascPochhammer ℝ n).eval l)⁻¹ * hypergeomLowerKernel l n) l :=
  ((hasDerivAt_ascPochhammer hl n).inv (ascPochhammer_eval_pos_of_pos hl n).ne').congr_deriv
    (by rw [hypergeomLowerKernel_apply, hypergeomUpperKernel_apply]
        field_simp [(ascPochhammer_eval_pos_of_pos hl n).ne'])

/-- Digamma kernel representation as a finite harmonic sum: for $\lambda > 0$,
$K_\lambda^{\mathrm{up}}(n) = \sum_{k=0}^{n-1} (\lambda + k)^{-1}$. -/
theorem hypergeomUpperKernel_eq_sum_inv {l : ℝ} (hl : 0 < l) (n : ℕ) :
    hypergeomUpperKernel l n = ∑ k ∈ Finset.range n, 1 / (l + k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hd1 := hasDerivAt_ascPochhammer hl (m + 1)
    rw [show (fun t ↦ (ascPochhammer ℝ (m + 1)).eval t) =
      fun t ↦ (ascPochhammer ℝ m).eval t * (t + m) from funext (ascPochhammer_succ_eval m)] at hd1
    have heq := hd1.unique ((hasDerivAt_ascPochhammer hl m).fun_mul
      ((hasDerivAt_id' l).add_const (m : ℝ)))
    rw [ascPochhammer_succ_eval] at heq
    have hstep : hypergeomUpperKernel l (m + 1) = hypergeomUpperKernel l m + 1 / (l + m) := by
      field_simp [(ascPochhammer_eval_pos_of_pos hl m).ne', (by positivity : l + (m : ℝ) ≠ 0)]
        at heq ⊢
      linarith
    rw [hstep, ih, Finset.sum_range_succ]

/-- Derivative of $t \mapsto K_t^{\mathrm{up}}(n)$ at $t = \lambda > 0$ expressed via trigamma. -/
theorem hasDerivAt_hypergeomUpperKernel {l : ℝ} (hl : 0 < l) (n : ℕ) :
    HasDerivAt (fun t ↦ hypergeomUpperKernel t n)
      (Real.polygamma 1 (l + n) - Real.polygamma 1 l) l := by
  have hd_dig : ∀ s > 0, HasDerivAt Real.digamma (Real.polygamma 1 s) s := fun s _ ↦ by
    have hcd := Real.contDiffAt_polygamma 0
      (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) (x := s)
    rw [funext Real.polygamma_zero] at hcd; rw [Real.polygamma_one]
    exact (hcd.differentiableAt (by simp)).hasDerivAt
  exact (by simpa [Function.comp_def] using
    (hd_dig (l + n) (by positivity)).comp l ((hasDerivAt_id' l).add_const (n : ℝ)) :
    HasDerivAt (fun t ↦ Real.digamma (t + n)) (Real.polygamma 1 (l + n)) l).fun_sub (hd_dig l hl)

/-- Derivative of $t \mapsto K_t^{\mathrm{low}}(n)$ at $t = \lambda > 0$ is
$\psi^{(1)}(\lambda) - \psi^{(1)}(\lambda + n) = \sum_{k=0}^{n-1} (\lambda + k)^{-2} \ge 0$. -/
theorem deriv_hypergeomLowerKernel_eq_polygamma_sub {l : ℝ} (hl : 0 < l) (n : ℕ) :
    deriv (fun t ↦ hypergeomLowerKernel t n) l =
      Real.polygamma 1 l - Real.polygamma 1 (l + n) := by
  simpa [hypergeomLowerKernel_def] using (hasDerivAt_hypergeomUpperKernel hl n).fun_neg.deriv

/-- Exact sum-of-squares formula for $\partial_\lambda K_\lambda^{\mathrm{low}}(n)$ at
$\lambda > 0$. -/
theorem deriv_hypergeomLowerKernel_eq_sum_sq {l : ℝ} (hl : 0 < l) (n : ℕ) :
    deriv (fun t ↦ hypergeomLowerKernel t n) l = ∑ k ∈ Finset.range n, 1 / (l + k) ^ 2 := by
  rw [deriv_hypergeomLowerKernel_eq_polygamma_sub hl n, Real.polygamma_add_nat_of_pos le_rfl hl n]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, neg_mul, one_mul, neg_div,
    Finset.sum_neg_distrib, sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg]

/-- Nonnegativity $\partial_\lambda K_\lambda^{\mathrm{low}}(n) \ge 0$ for $\lambda > 0$. -/
theorem deriv_hypergeomLowerKernel_nonneg {l : ℝ} (hl : 0 < l) (n : ℕ) :
    0 ≤ deriv (fun t ↦ hypergeomLowerKernel t n) l :=
  (deriv_hypergeomLowerKernel_eq_sum_sq hl n).symm ▸ Finset.sum_nonneg fun k _ ↦ by positivity

/-- Nonpositivity $\partial_\lambda K_\lambda^{\mathrm{up}}(n) \le 0$ for $\lambda > 0$. -/
theorem deriv_hypergeomUpperKernel_nonpos {l : ℝ} (hl : 0 < l) (n : ℕ) :
    deriv (fun t ↦ hypergeomUpperKernel t n) l ≤ 0 := by
  rw [(hasDerivAt_hypergeomUpperKernel hl n).deriv, ← neg_sub,
    ← deriv_hypergeomLowerKernel_eq_polygamma_sub hl n]
  exact neg_nonpos.mpr (deriv_hypergeomLowerKernel_nonneg hl n)

/-! ### 3. Regularity Infrastructure for Hypergeometric Parameter Slots -/

private lemma contDiffOn_ascPochhammer (n : ℕ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ (ascPochhammer ℝ n).eval t) Set.univ :=
  Nat.rec (by simp [contDiffOn_const]) (fun _ ih ↦ by
    simpa [ascPochhammer_succ_eval] using ih.mul (contDiffOn_id.add contDiffOn_const)) n

private lemma ascPochhammer_eval_mono_of_pos {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (n : ℕ) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity)
      (ascPochhammer_eval_pos_of_pos (hu.trans_le huv) k).le

private lemma hypergeomUpperKernel_le_div {u l : ℝ} (hu : 0 < u) (hul : u ≤ l) (n : ℕ) :
    hypergeomUpperKernel l n ≤ (n : ℝ) / u :=
  (hypergeomUpperKernel_eq_sum_inv (hu.trans_le hul) n).trans_le <|
    (Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le hu
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans_eq (by simp [div_eq_mul_inv])

private lemma deriv_hypergeomLowerKernel_le_div_sq {u l : ℝ} (hu : 0 < u) (hul : u ≤ l) (n : ℕ) :
    deriv (fun t ↦ hypergeomLowerKernel t n) l ≤ (n : ℝ) / u ^ 2 :=
  (deriv_hypergeomLowerKernel_eq_sum_sq (hu.trans_le hul) n).trans_le <|
    (Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le (sq_pos_of_pos hu)
      (pow_le_pow_left₀ hu.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) 2)).trans_eq
      (by simp [div_eq_mul_inv])

private lemma exists_nat_mul_pow_le {x r : ℝ} (hx : 0 < x) (hxr : x < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) * x ^ n ≤ C * r ^ n := by
  let q := x / r
  have hq0 : 0 ≤ q := div_nonneg hx.le (hx.trans hxr).le
  have hq1 : q < 1 := (div_lt_one (hx.trans hxr)).mpr hxr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - q))
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm; linarith [one_div_pos.mpr h1q]
  have hm1 : 1 ≤ (m : ℝ) * (1 - q) := by linarith [(div_lt_iff₀ h1q).mp hm]
  have hq_bd : ∀ n : ℕ, (n : ℝ) * q ^ n ≤ (m : ℝ) := Nat.rec (by simp) fun k ih ↦ by
    rcases lt_or_ge k m with hlt | hge
    · exact (mul_le_mul (by exact_mod_cast hlt) (pow_le_one₀ hq0 hq1.le)
        (pow_nonneg hq0 _) (Nat.cast_nonneg m)).trans_eq (mul_one _)
    · have hk1 : 1 ≤ (k : ℝ) * (1 - q) :=
        hm1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) h1q.le)
      have hstep : ((k + 1 : ℕ) : ℝ) * q ≤ (k : ℝ) := by push_cast; nlinarith [hq1.le]
      exact ((by rw [pow_succ', mul_assoc] :
          ((k + 1 : ℕ) : ℝ) * q ^ (k + 1) = (((k + 1 : ℕ) : ℝ) * q) * q ^ k).trans_le
        (mul_le_mul_of_nonneg_right hstep (pow_nonneg hq0 k))).trans ih
  refine ⟨(m : ℝ), Nat.cast_pos.mpr hm_pos, fun n ↦ ?_⟩
  have hqn := hq_bd n; dsimp [q] at hqn
  rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (hx.trans hxr) n)] at hqn

private lemma exists_nat_sq_mul_pow_le {x r : ℝ} (hx : 0 < x) (hxr : x < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * x ^ n ≤ C * r ^ n := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_nat_mul_pow_le hx (by linarith : x < (x + r) / 2)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_nat_mul_pow_le (by linarith : 0 < (x + r) / 2)
    (by linarith : (x + r) / 2 < r)
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun n ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hC₁ n) (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left (hC₂ n) hC₁_pos.le
  nlinarith [sq_nonneg (n : ℝ), pow_nonneg hx.le n]

/-- Signed Pochhammer factor: $(l)_n$ when `isUpper = true`, and $((l)_n)^{-1}$ when
`isUpper = false`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pochFactor (isUpper : Bool) (l : ℝ) (n : ℕ) : ℝ :=
  if isUpper then (ascPochhammer ℝ n).eval l else ((ascPochhammer ℝ n).eval l)⁻¹

/-- Evaluation identity for `pochFactor`. -/
theorem pochFactor_apply (isUpper : Bool) (l : ℝ) (n : ℕ) :
    pochFactor isUpper l n =
      if isUpper then (ascPochhammer ℝ n).eval l else ((ascPochhammer ℝ n).eval l)⁻¹ := rfl

/-- Evaluation of `pochFactor true l n` as `(ascPochhammer ℝ n).eval l`. -/
@[simp, grind =]
theorem pochFactor_true (l : ℝ) (n : ℕ) :
    pochFactor true l n = (ascPochhammer ℝ n).eval l := rfl

/-- Evaluation of `pochFactor false l n` as `((ascPochhammer ℝ n).eval l)⁻¹`. -/
@[simp, grind =]
theorem pochFactor_false (l : ℝ) (n : ℕ) :
    pochFactor false l n = ((ascPochhammer ℝ n).eval l)⁻¹ := rfl

/-- Signed hypergeometric parameter kernel: $K_l^{\mathrm{up}}(n)$ when `isUpper = true`, and
$K_l^{\mathrm{low}}(n)$ when `isUpper = false`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def signedHypergeomKernel (isUpper : Bool) (l : ℝ) (n : ℕ) : ℝ :=
  if isUpper then hypergeomUpperKernel l n else hypergeomLowerKernel l n

/-- Positivity of `pochFactor isUpper l n` for `l > 0`. -/
theorem pochFactor_pos (isUpper : Bool) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    0 < pochFactor isUpper l n := by
  cases isUpper <;> simp [pochFactor, ascPochhammer_eval_pos_of_pos hl n]

private lemma log_const_mul_poch_mul_pow {c l x : ℝ} (hc : 0 < c) (hl : 0 < l) (hx : 0 < x)
    (isUpper : Bool) (n : ℕ) :
    Real.log (c * pochFactor isUpper l n * x ^ n) =
      Real.log (c * x ^ n) + Real.log (pochFactor isUpper l n) := by
  rw [show c * pochFactor isUpper l n * x ^ n = (c * x ^ n) * pochFactor isUpper l n by ring,
    Real.log_mul (mul_pos hc (pow_pos hx n)).ne' (pochFactor_pos isUpper hl n).ne']

private lemma hasDerivAt_pochFactor (isUpper : Bool) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    HasDerivAt (fun t ↦ pochFactor isUpper t n)
      (pochFactor isUpper l n * signedHypergeomKernel isUpper l n) l := by
  cases isUpper
  · simpa [pochFactor, signedHypergeomKernel] using hasDerivAt_inv_ascPochhammer hl n
  · simpa [pochFactor, signedHypergeomKernel] using hasDerivAt_ascPochhammer hl n

private lemma contDiffOn_log_pochFactor (isUpper : Bool) (n : ℕ) :
    ContDiffOn ℝ 2 (fun t ↦ Real.log (pochFactor isUpper t n)) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.log ((ascPochhammer ℝ n).eval t)) (Set.Ioi 0) :=
    Real.contDiffOn_log.comp ((contDiffOn_ascPochhammer n).mono (Set.subset_univ _))
      fun t ht ↦ (ascPochhammer_eval_pos_of_pos ht n).ne'
  cases isUpper
  exacts [hlog.neg.congr fun t _ ↦ by simp [pochFactor, Real.log_inv], hlog]

private lemma pochFactor_le_on_Icc (isUpper : Bool) {u v l : ℝ} (hu : 0 < u) (hl : l ∈ Set.Icc u v)
    (n : ℕ) :
    pochFactor isUpper l n ≤ pochFactor isUpper (if isUpper then v else u) n := by
  cases isUpper
  · simpa [pochFactor] using
      inv_anti₀ (ascPochhammer_eval_pos_of_pos hu n) (ascPochhammer_eval_mono_of_pos hu hl.1 n)
  · simpa [pochFactor] using ascPochhammer_eval_mono_of_pos (hu.trans_le hl.1) hl.2 n

private lemma abs_signedHypergeomKernel_le {u l : ℝ} (hu : 0 < u) (hul : u ≤ l) (isUpper : Bool)
    (n : ℕ) :
    |signedHypergeomKernel isUpper l n| ≤ (n : ℝ) / u := by
  have hnn : 0 ≤ hypergeomUpperKernel l n := by
    rw [hypergeomUpperKernel_eq_sum_inv (hu.trans_le hul) n]
    exact Finset.sum_nonneg fun k _ ↦
      one_div_nonneg.mpr (add_nonneg (hu.trans_le hul).le (Nat.cast_nonneg k))
  cases isUpper <;>
    simp only [signedHypergeomKernel, Bool.false_eq_true, ↓reduceIte,
      hypergeomLowerKernel_eq_neg_upper, abs_neg, abs_of_nonneg hnn] <;>
    exact hypergeomUpperKernel_le_div hu hul n

private lemma pochFactor_mul_abs_kernel_le {u v l : ℝ} (hu : 0 < u) (hl : l ∈ Set.Icc u v)
    (isUpper : Bool) (n : ℕ) :
    pochFactor isUpper l n * |signedHypergeomKernel isUpper l n| ≤
      pochFactor isUpper (if isUpper then v else u) n * ((n : ℝ) / u) :=
  mul_le_mul (pochFactor_le_on_Icc isUpper hu hl n)
    (abs_signedHypergeomKernel_le hu hl.1 isUpper n) (abs_nonneg _)
    (pochFactor_pos isUpper (by split_ifs <;> linarith [hl.1, hl.2]) n).le

private lemma integrableOn_count_of_le_summable {f g : ℕ → ℝ} (hg : Summable g)
    (hf0 : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n) :
    IntegrableOn f Set.univ Measure.count :=
  (integrable_count_iff.mpr (summable_norm_iff.mpr (hg.of_nonneg_of_le hf0 hfg))).integrableOn

private lemma integrableOn_count_mul_left {g : ℕ → ℝ} (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n)
    {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun n ↦ c * g n) Set.univ Measure.count :=
  integrableOn_count_of_le_summable (hg.mul_left c) (fun n ↦ mul_nonneg hc (hg0 n))
    (fun _ ↦ le_rfl)

/-- Single-slot parameter kernel identity for a Pochhammer weight family. -/
theorem oneParamKernel_poch_one_eq {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n) (isUpper : Bool)
    {x : ℝ} (hx : 0 < x) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    oneParamKernel (fun r k ↦ C₀ k * pochFactor isUpper r k * x ^ k) l n =
      signedHypergeomKernel isUpper l n := by
  have hp := pochFactor_pos isUpper hl n
  have hlog : (fun r ↦ Real.log (C₀ n * pochFactor isUpper r n * x ^ n)) =ᶠ[𝓝 l]
      fun r ↦ Real.log (C₀ n * x ^ n) + Real.log (pochFactor isUpper r n) := by
    filter_upwards [isOpen_Ioi.mem_nhds hl] with r hr using
      log_const_mul_poch_mul_pow (hC₀ n) hr hx isUpper n
  have hd_poch : HasDerivAt (fun r ↦ Real.log (pochFactor isUpper r n))
      (signedHypergeomKernel isUpper l n) l :=
    ((hasDerivAt_pochFactor isUpper hl n).log hp.ne').congr_deriv (by field_simp [hp.ne'])
  rw [oneParamKernel_def, hlog.deriv_eq]
  simpa using ((hasDerivAt_const l (Real.log (C₀ n * x ^ n))).fun_add hd_poch).deriv

/-- `HasParamRegularity` on `(0, ∞)` for a single Pochhammer parameter slot. -/
theorem hasParamRegularity_poch_one {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n) (isUpper : Bool)
    {x r : ℝ} (hx : 0 < x) (hxr : x < r)
    (hsum : ∀ s > 0, Summable (fun n : ℕ ↦ C₀ n * pochFactor isUpper s n * r ^ n)) :
    HasParamRegularity Measure.count Set.univ (Set.Ioi 0)
      (fun l n ↦ C₀ n * pochFactor isUpper l n * x ^ n) := by
  refine ⟨fun l hl n _ ↦ mul_pos (mul_pos (hC₀ n) (pochFactor_pos isUpper hl n)) (pow_pos hx n),
    fun n _ ↦ ((contDiffOn_const (c := Real.log (C₀ n * x ^ n))).add
      ((contDiffOn_log_pochFactor isUpper n).of_le one_le_two)).congr fun l hl ↦
        log_const_mul_poch_mul_pow (hC₀ n) hl hx isUpper n,
    fun l hl ↦ integrableOn_count_of_le_summable (hsum l hl)
      (fun n ↦ by have := hC₀ n; have := pochFactor_pos isUpper hl n; positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxr.le n)
        (mul_nonneg (hC₀ n).le (pochFactor_pos isUpper hl n).le)),
    fun u v huv hsub ↦ ?_⟩
  have hu : 0 < u := hsub ⟨le_rfl, huv⟩
  have hr0 : 0 ≤ r := (hx.trans hxr).le
  have hs₀ : 0 < if isUpper then v else u := by split_ifs <;> linarith
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_nat_mul_pow_le hx hxr
  refine ⟨fun n ↦ (C / u) * (C₀ n * pochFactor isUpper (if isUpper then v else u) n * r ^ n),
    integrableOn_count_mul_left (hsum _ hs₀)
      (fun n ↦ mul_nonneg (mul_nonneg (hC₀ n).le (pochFactor_pos isUpper hs₀ n).le) (by positivity))
      (div_nonneg hC_pos.le hu.le),
    ae_of_all _ fun n l hl ↦ ?_⟩
  have hl_pos : 0 < l := hu.trans_le hl.1
  have hp := pochFactor_pos isUpper hl_pos n
  have hd : deriv (fun t ↦ C₀ n * pochFactor isUpper t n * x ^ n) l =
      C₀ n * x ^ n * (pochFactor isUpper l n * signedHypergeomKernel isUpper l n) :=
    (((hasDerivAt_pochFactor isUpper hl_pos n).const_mul (C₀ n * x ^ n)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by ring)).deriv
  rw [hd, abs_mul, abs_mul, abs_of_pos (hC₀ n), abs_of_pos (pow_pos hx n), abs_mul, abs_of_pos hp]
  have h1 := mul_le_mul_of_nonneg_left (pochFactor_mul_abs_kernel_le hu hl isUpper n)
    (mul_nonneg (hC₀ n).le (pow_nonneg hx.le n))
  have h2 := mul_le_mul_of_nonneg_left (hC_bd n)
    (div_nonneg (mul_nonneg (hC₀ n).le (pochFactor_pos isUpper hs₀ n).le) hu.le)
  linarith [show C₀ n * x ^ n * (pochFactor isUpper (if isUpper then v else u) n * ((n : ℝ) / u)) =
      (C₀ n * pochFactor isUpper (if isUpper then v else u) n / u) * ((n : ℝ) * x ^ n) by ring,
    show (C₀ n * pochFactor isUpper (if isUpper then v else u) n / u) * (C * r ^ n) =
      (C / u) * (C₀ n * pochFactor isUpper (if isUpper then v else u) n * r ^ n) by ring]

/-- `HasDerivDomination` on `(0, ∞)` for `oneParamKernel w * w` on a single Pochhammer slot. -/
theorem hasDerivDomination_kernel_mul_poch_one {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n)
    (isUpper : Bool) {x r : ℝ} (hx : 0 < x) (hxr : x < r)
    (hsum : ∀ s > 0, Summable (fun n : ℕ ↦ C₀ n * pochFactor isUpper s n * r ^ n)) :
    HasDerivDomination Measure.count Set.univ (Set.Ioi 0)
      (fun l n ↦
        oneParamKernel (fun s k ↦ C₀ k * pochFactor isUpper s k * x ^ k) l n *
          (C₀ n * pochFactor isUpper l n * x ^ n)) := by
  let w₁ : ℝ → ℕ → ℝ := fun s k ↦ C₀ k * pochFactor isUpper s k * x ^ k
  have hw := hasParamRegularity_poch_one hC₀ isUpper hx hxr hsum
  have hdiff_w : ∀ l ∈ Set.Ioi (0 : ℝ), ∀ n : ℕ, DifferentiableAt ℝ (fun s ↦ w₁ s n) l :=
    fun l hl n ↦ ((hw.hasDerivDomination.contDiffOn n trivial).differentiableOn one_ne_zero l
      hl).differentiableAt (isOpen_Ioi.mem_nhds hl)
  refine ⟨fun n _ ↦ ?_, fun l hl ↦ ?_, fun u v huv hsub ↦ ?_⟩
  · have hcd2 : ContDiffOn ℝ 2 (fun l ↦ w₁ l n) (Set.Ioi 0) :=
      (((contDiffOn_const (c := Real.log (C₀ n * x ^ n))).add
        (contDiffOn_log_pochFactor isUpper n)).congr fun l hl ↦
          log_const_mul_poch_mul_pow (hC₀ n) hl hx isUpper n).exp.congr fun l hl ↦
            (Real.exp_log (hw.pos l hl n trivial)).symm
    exact (hcd2.deriv_of_isOpen isOpen_Ioi le_rfl).congr fun l hl ↦
      (deriv_oneParamWeight_eq_oneParamKernel_mul (w := w₁) (hw.pos l hl n trivial)
        (hdiff_w l hl n)).symm
  · exact (hw.hasDerivAt_weightIntegral MeasurableSet.univ isOpen_Ioi hl).1.congr_fun
      (fun n _ ↦ deriv_oneParamWeight_eq_oneParamKernel_mul (w := w₁) (hw.pos l hl n trivial)
        (hdiff_w l hl n)) MeasurableSet.univ
  · have hu : 0 < u := hsub ⟨le_rfl, huv⟩
    have hr0 : 0 ≤ r := (hx.trans hxr).le
    have hs₀ : 0 < if isUpper then v else u := by split_ifs <;> linarith
    obtain ⟨C, hC_pos, hC⟩ := exists_nat_sq_mul_pow_le hx hxr
    refine ⟨fun n ↦ (2 * C / u ^ 2) *
        (C₀ n * pochFactor isUpper (if isUpper then v else u) n * r ^ n),
      integrableOn_count_mul_left (hsum _ hs₀)
        (fun n ↦ mul_nonneg (mul_nonneg (hC₀ n).le (pochFactor_pos isUpper hs₀ n).le)
          (by positivity))
        (div_nonneg (mul_nonneg zero_le_two hC_pos.le) (sq_nonneg u)),
      ae_of_all _ fun n l hl ↦ ?_⟩
    have hl_pos : 0 < l := hu.trans_le hl.1
    have hev : (fun t ↦ oneParamKernel w₁ t n * w₁ t n) =ᶠ[𝓝 l]
        fun t ↦ (C₀ n * x ^ n) * (signedHypergeomKernel isUpper t n * pochFactor isUpper t n) := by
      filter_upwards [isOpen_Ioi.mem_nhds hl_pos] with t ht
      change oneParamKernel (fun s k ↦ C₀ k * pochFactor isUpper s k * x ^ k) t n *
        (C₀ n * pochFactor isUpper t n * x ^ n) = _
      rw [oneParamKernel_poch_one_eq hC₀ isUpper hx ht n]; ring
    let sg : ℝ := if isUpper then -1 else 1
    let dL := deriv (fun t ↦ hypergeomLowerKernel t n) l
    have hd_ker : HasDerivAt (fun t ↦ signedHypergeomKernel isUpper t n) (sg * dL) l := by
      cases isUpper
      · simpa [signedHypergeomKernel, sg, dL, deriv_hypergeomLowerKernel_eq_polygamma_sub hl_pos n]
          using (hasDerivAt_hypergeomUpperKernel hl_pos n).fun_neg
      · refine (hasDerivAt_hypergeomUpperKernel hl_pos n).congr_deriv ?_
        simp [sg, dL, deriv_hypergeomLowerKernel_eq_polygamma_sub hl_pos n]
    rw [hev.deriv_eq,
      ((hd_ker.fun_mul (hasDerivAt_pochFactor isUpper hl_pos n)).const_mul (C₀ n * x ^ n)).deriv,
      abs_mul, abs_of_pos (mul_pos (hC₀ n) (pow_pos hx n))]
    have h1 : |sg * dL * pochFactor isUpper l n| ≤
        ((n : ℝ) ^ 2 / u ^ 2) * pochFactor isUpper (if isUpper then v else u) n := by
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with | zero => simp | succ k =>
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
      rw [abs_mul, abs_mul, abs_of_pos (pochFactor_pos isUpper hl_pos n),
        abs_of_nonneg (deriv_hypergeomLowerKernel_nonneg hl_pos n),
        show |sg| = 1 by dsimp [sg]; cases isUpper <;> norm_num, one_mul]
      exact (mul_le_mul (deriv_hypergeomLowerKernel_le_div_sq hu hl.1 n)
        (pochFactor_le_on_Icc isUpper hu hl n) (pochFactor_pos isUpper hl_pos n).le
        (by positivity)).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hn2 (sq_nonneg u)) (pochFactor_pos isUpper hs₀ n).le)
    have h2 : |signedHypergeomKernel isUpper l n *
        (pochFactor isUpper l n * signedHypergeomKernel isUpper l n)| ≤
        ((n : ℝ) ^ 2 / u ^ 2) * pochFactor isUpper (if isUpper then v else u) n := by
      rw [abs_mul, abs_mul, abs_of_pos (pochFactor_pos isUpper hl_pos n)]
      exact (mul_le_mul (abs_signedHypergeomKernel_le hu hl.1 isUpper n)
        (pochFactor_mul_abs_kernel_le hu hl isUpper n)
        (mul_nonneg (pochFactor_pos isUpper hl_pos n).le (abs_nonneg _)) (by positivity)).trans_eq
        (by ring)
    have hker_abs : |sg * dL * pochFactor isUpper l n +
        signedHypergeomKernel isUpper l n *
          (pochFactor isUpper l n * signedHypergeomKernel isUpper l n)| ≤
        ((2 / u ^ 2) * (n : ℝ) ^ 2) * pochFactor isUpper (if isUpper then v else u) n := by
      linarith [abs_add_le (sg * dL * pochFactor isUpper l n)
        (signedHypergeomKernel isUpper l n *
          (pochFactor isUpper l n * signedHypergeomKernel isUpper l n)),
        show ((n : ℝ) ^ 2 / u ^ 2) * pochFactor isUpper (if isUpper then v else u) n +
          ((n : ℝ) ^ 2 / u ^ 2) * pochFactor isUpper (if isUpper then v else u) n =
          ((2 / u ^ 2) * (n : ℝ) ^ 2) * pochFactor isUpper (if isUpper then v else u) n by ring]
    have hstep1 := mul_le_mul_of_nonneg_left hker_abs (mul_nonneg (hC₀ n).le (pow_nonneg hx.le n))
    have hstep2 := mul_le_mul_of_nonneg_left
      (a := (2 / u ^ 2) * C₀ n * pochFactor isUpper (if isUpper then v else u) n) (hC n)
      (mul_nonneg (mul_nonneg (by positivity) (hC₀ n).le) (pochFactor_pos isUpper hs₀ n).le)
    linarith [show C₀ n * x ^ n *
          (((2 / u ^ 2) * (n : ℝ) ^ 2) * pochFactor isUpper (if isUpper then v else u) n) =
        ((2 / u ^ 2) * C₀ n * pochFactor isUpper (if isUpper then v else u) n) *
          ((n : ℝ) ^ 2 * x ^ n) by ring,
      show ((2 / u ^ 2) * C₀ n * pochFactor isUpper (if isUpper then v else u) n) * (C * r ^ n) =
        (2 * C / u ^ 2) * (C₀ n * pochFactor isUpper (if isUpper then v else u) n * r ^ n) by ring]

private lemma hasParamRegularity_congr {v₁ v₂ : ℝ → ℕ → ℝ}
    (hv : HasParamRegularity Measure.count Set.univ (Set.Ioi 0) v₁)
    (heq : ∀ r > 0, ∀ n : ℕ, v₁ r n = v₂ r n) :
    HasParamRegularity Measure.count Set.univ (Set.Ioi 0) v₂ where
  pos r hr n _ := by rw [← heq r hr n]; exact hv.pos r hr n trivial
  contDiffOn_log n _ := (hv.contDiffOn_log n trivial).congr fun r hr ↦ by rw [heq r hr n]
  integrableOn r hr := (hv.integrableOn r hr).congr_fun (fun n _ ↦ heq r hr n) MeasurableSet.univ
  exists_majorant a b hab hsub := by
    obtain ⟨m, hm_int, hm_bd⟩ := hv.exists_majorant a b hab hsub
    refine ⟨m, hm_int, ?_⟩
    filter_upwards [hm_bd] with n hn r hr
    have hfun : (fun s ↦ v₁ s n) =ᶠ[𝓝 r] fun s ↦ v₂ s n := by
      filter_upwards [isOpen_Ioi.mem_nhds (hsub hr)] with s hs using heq s hs n
    rw [← hfun.deriv_eq]; exact hn r hr

/-- `HasMixedRegularity` on `(0, ∞) × (0, ∞)` for two Pochhammer parameter slots. -/
theorem hasMixedRegularity_poch_two {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n)
    (isUpper₁ isUpper₂ : Bool) {x r : ℝ} (hx : 0 < x) (hxr : x < r)
    (hsum : ∀ s₁ > 0, ∀ s₂ > 0,
      Summable (fun n : ℕ ↦ C₀ n * pochFactor isUpper₁ s₁ n * pochFactor isUpper₂ s₂ n * r ^ n)) :
    HasMixedRegularity Measure.count Set.univ (Set.Ioi 0) (Set.Ioi 0)
      (fun l θ n ↦ C₀ n * pochFactor isUpper₁ l n * pochFactor isUpper₂ θ n * x ^ n) where
  pos l hl θ hθ n _ := mul_pos (mul_pos (mul_pos (hC₀ n) (pochFactor_pos isUpper₁ hl n))
    (pochFactor_pos isUpper₂ hθ n)) (pow_pos hx n)
  regularity_lambda θ hθ := hasParamRegularity_congr
    (hasParamRegularity_poch_one (fun n ↦ mul_pos (hC₀ n) (pochFactor_pos isUpper₂ hθ n))
      isUpper₁ hx hxr fun s₁ hs₁ ↦ (hsum s₁ hs₁ θ hθ).congr fun n ↦ by ring) (fun l _ n ↦ by ring)
  regularity_theta l hl := hasParamRegularity_congr
    (hasParamRegularity_poch_one (fun n ↦ mul_pos (hC₀ n) (pochFactor_pos isUpper₁ hl n))
      isUpper₂ hx hxr fun s₂ hs₂ ↦ (hsum l hl s₂ hs₂).congr fun n ↦ by ring) (fun θ _ n ↦ by ring)
  contDiffOn_log n _ := by
    refine (((contDiffOn_const (c := Real.log (C₀ n * x ^ n))).add
      ((contDiffOn_log_pochFactor isUpper₁ n).comp contDiffOn_fst
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.1)).add
      ((contDiffOn_log_pochFactor isUpper₂ n).comp contDiffOn_snd
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.2)).congr ?_
    rintro ⟨l, θ⟩ ⟨hl, hθ⟩
    dsimp only [Function.uncurry_def, Function.comp_def]
    rw [show C₀ n * pochFactor isUpper₁ l n * pochFactor isUpper₂ θ n * x ^ n =
        (C₀ n * x ^ n) * (pochFactor isUpper₁ l n * pochFactor isUpper₂ θ n) by ring,
      Real.log_mul (mul_pos (hC₀ n) (pow_pos hx n)).ne'
        (mul_pos (pochFactor_pos isUpper₁ hl n) (pochFactor_pos isUpper₂ hθ n)).ne',
      Real.log_mul (pochFactor_pos isUpper₁ hl n).ne' (pochFactor_pos isUpper₂ hθ n).ne',
      ← add_assoc]
  exists_mixed_majorant a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ hsub₁ hsub₂ := by
    have ha₁ : 0 < a₁ := hsub₁ ⟨le_rfl, ha₁b₁⟩
    have ha₂ : 0 < a₂ := hsub₂ ⟨le_rfl, ha₂b₂⟩
    have hr0 : 0 ≤ r := (hx.trans hxr).le
    have hs₁ : 0 < if isUpper₁ then b₁ else a₁ := by split_ifs <;> linarith
    have hs₂ : 0 < if isUpper₂ then b₂ else a₂ := by split_ifs <;> linarith
    obtain ⟨C, hC_pos, hC⟩ := exists_nat_sq_mul_pow_le hx hxr
    refine ⟨fun n ↦ (C / (a₁ * a₂)) *
        (C₀ n * pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n *
          pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n * r ^ n),
      integrableOn_count_mul_left (hsum _ hs₁ _ hs₂)
        (fun n ↦ mul_nonneg (mul_nonneg (mul_nonneg (hC₀ n).le
          (pochFactor_pos isUpper₁ hs₁ n).le) (pochFactor_pos isUpper₂ hs₂ n).le) (by positivity))
        (div_nonneg hC_pos.le (mul_pos ha₁ ha₂).le),
      ae_of_all _ fun n l hl θ hθ ↦ ?_⟩
    have hl_pos : 0 < l := ha₁.trans_le hl.1
    have hθ_pos : 0 < θ := ha₂.trans_le hθ.1
    have hd_inner : ∀ r₁ : ℝ,
        deriv (fun r₂ ↦ C₀ n * pochFactor isUpper₁ r₁ n * pochFactor isUpper₂ r₂ n * x ^ n) θ =
          (C₀ n * x ^ n * (pochFactor isUpper₂ θ n * signedHypergeomKernel isUpper₂ θ n)) *
            pochFactor isUpper₁ r₁ n := fun r₁ ↦
      ((((hasDerivAt_pochFactor isUpper₂ hθ_pos n).const_mul
        (C₀ n * x ^ n * pochFactor isUpper₁ r₁ n)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r₂ ↦ by ring)).congr_deriv (by ring)).deriv
    simp_rw [hd_inner]
    have hd_outer :
        deriv (fun r₁ ↦ (C₀ n * x ^ n *
          (pochFactor isUpper₂ θ n * signedHypergeomKernel isUpper₂ θ n)) *
          pochFactor isUpper₁ r₁ n) l =
        C₀ n * x ^ n *
          ((pochFactor isUpper₁ l n * signedHypergeomKernel isUpper₁ l n) *
            (pochFactor isUpper₂ θ n * signedHypergeomKernel isUpper₂ θ n)) := by
      have hd1 := ((hasDerivAt_pochFactor isUpper₁ hl_pos n).const_mul
        (C₀ n * x ^ n * (pochFactor isUpper₂ θ n * signedHypergeomKernel isUpper₂ θ n))).deriv
      linarith [show (C₀ n * x ^ n *
            (pochFactor isUpper₂ θ n * signedHypergeomKernel isUpper₂ θ n)) *
          (pochFactor isUpper₁ l n * signedHypergeomKernel isUpper₁ l n) =
        C₀ n * x ^ n * ((pochFactor isUpper₁ l n * signedHypergeomKernel isUpper₁ l n) *
          (pochFactor isUpper₂ θ n * signedHypergeomKernel isUpper₂ θ n)) by ring]
    rw [hd_outer, abs_mul, abs_of_pos (mul_pos (hC₀ n) (pow_pos hx n)), abs_mul,
      abs_mul, abs_of_pos (pochFactor_pos isUpper₁ hl_pos n),
      abs_mul, abs_of_pos (pochFactor_pos isUpper₂ hθ_pos n)]
    have hm1 := pochFactor_mul_abs_kernel_le ha₁ hl isUpper₁ n
    have hm2 := pochFactor_mul_abs_kernel_le ha₂ hθ isUpper₂ n
    have hprod_le :
        (pochFactor isUpper₁ l n * |signedHypergeomKernel isUpper₁ l n|) *
          (pochFactor isUpper₂ θ n * |signedHypergeomKernel isUpper₂ θ n|) ≤
        (pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n * ((n : ℝ) / a₁)) *
          (pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n * ((n : ℝ) / a₂)) :=
      mul_le_mul hm1 hm2 (mul_nonneg (pochFactor_pos isUpper₂ hθ_pos n).le (abs_nonneg _))
        (mul_nonneg (pochFactor_pos isUpper₁ hs₁ n).le (div_nonneg (Nat.cast_nonneg n) ha₁.le))
    have hstep1 := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (hC₀ n).le (pow_nonneg hx.le n))
    have hstep2 := mul_le_mul_of_nonneg_left
      (a := C₀ n * pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n *
        pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n / (a₁ * a₂)) (hC n)
      (div_nonneg (mul_nonneg (mul_nonneg (hC₀ n).le (pochFactor_pos isUpper₁ hs₁ n).le)
        (pochFactor_pos isUpper₂ hs₂ n).le) (mul_pos ha₁ ha₂).le)
    linarith [show C₀ n * x ^ n *
          ((pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n * ((n : ℝ) / a₁)) *
            (pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n * ((n : ℝ) / a₂))) =
        (C₀ n * pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n *
          pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n / (a₁ * a₂)) *
          ((n : ℝ) ^ 2 * x ^ n) by ring,
      show (C₀ n * pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n *
          pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n / (a₁ * a₂)) * (C * r ^ n) =
        (C / (a₁ * a₂)) * (C₀ n * pochFactor isUpper₁ (if isUpper₁ then b₁ else a₁) n *
          pochFactor isUpper₂ (if isUpper₂ then b₂ else a₂) n * r ^ n) by ring]

/-- Monotonicity or antitonicity in $n$ of the ratio
`pochFactor isUpper θ₁ n / pochFactor isUpper θ₂ n`. -/
theorem pochFactor_ratio_mono_of_pos (isUpper : Bool) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    Monotone (fun n : ℕ ↦ pochFactor isUpper θ₁ n / pochFactor isUpper θ₂ n) ∨
      Antitone (fun n : ℕ ↦ pochFactor isUpper θ₁ n / pochFactor isUpper θ₂ n) := by
  have hstep : ∀ {α β : ℝ}, 0 < α → 0 < β → α ≤ β →
      Monotone (fun n : ℕ ↦ (ascPochhammer ℝ n).eval β / (ascPochhammer ℝ n).eval α) := by
    intro α β hα hβ hαβ
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      div_le_div_iff₀ (ascPochhammer_eval_pos_of_pos hα n)
        (mul_pos (ascPochhammer_eval_pos_of_pos hα n)
          (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg n)))]
    have hnn := mul_nonneg (ascPochhammer_eval_pos_of_pos hβ n).le
      (ascPochhammer_eval_pos_of_pos hα n).le
    nlinarith
  have hanti : ∀ {α β : ℝ}, 0 < α → 0 < β → α ≤ β →
      Antitone (fun n : ℕ ↦ (ascPochhammer ℝ n).eval α / (ascPochhammer ℝ n).eval β) := by
    intro α β hα hβ hαβ m n hmn
    dsimp only
    rw [← inv_div ((ascPochhammer ℝ n).eval β) ((ascPochhammer ℝ n).eval α),
      ← inv_div ((ascPochhammer ℝ m).eval β) ((ascPochhammer ℝ m).eval α)]
    exact inv_anti₀ (div_pos (ascPochhammer_eval_pos_of_pos hβ m)
      (ascPochhammer_eval_pos_of_pos hα m)) (hstep hα hβ hαβ hmn)
  cases isUpper
  · simp only [pochFactor, Bool.false_eq_true, ↓reduceIte, inv_div_inv]
    exact (le_total θ₁ θ₂).imp (hstep hθ₁ hθ₂) (hanti hθ₂ hθ₁)
  · simp only [pochFactor, ↓reduceIte]
    exact (le_total θ₂ θ₁).imp (hstep hθ₂ hθ₁) (hanti hθ₁ hθ₂)

private lemma monotonicitySignOn_nat_of_mono_or_anti {f : ℕ → ℝ}
    (h : Monotone f ∨ Antitone f) (h01 : f 0 ≠ f 1) :
    monotonicitySignOn Set.univ f = if f 0 < f 1 then 1 else -1 := by
  split_ifs with hlt
  · have hm : Monotone f := h.resolve_right fun ha ↦ not_le_of_gt hlt (ha (Nat.zero_le 1))
    exact (monotonicitySignOn_eq_one_or_zero_of_monotoneOn (hm.monotoneOn Set.univ)).resolve_right
      fun ⟨_, ha⟩ ↦ not_le_of_gt hlt (ha trivial trivial (Nat.zero_le 1))
  · have hgt : f 1 < f 0 := lt_of_le_of_ne (not_lt.mp hlt) h01.symm
    have ha : Antitone f := h.resolve_left fun hm ↦ not_le_of_gt hgt (hm (Nat.zero_le 1))
    exact (monotonicitySignOn_eq_neg_one_or_zero_of_antitoneOn
      (ha.antitoneOn Set.univ)).resolve_right
      fun ⟨_, hm⟩ ↦ not_le_of_gt hgt (hm trivial trivial (Nat.zero_le 1))

/-- Monotonicity sign of the Pochhammer ratio
`pochFactor isUpper θ₁ n / pochFactor isUpper θ₂ n`. -/
theorem sign_pochFactor_ratio_eq (isUpper : Bool) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    monotonicitySignOn Set.univ
        (fun n : ℕ ↦ pochFactor isUpper θ₁ n / pochFactor isUpper θ₂ n) =
      (if isUpper then 1 else -1) * sgn (θ₁ - θ₂) := by
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · have hf0 : pochFactor isUpper θ₁ 0 / pochFactor isUpper θ₂ 0 = 1 := by
      cases isUpper <;> simp [pochFactor]
    have hf1 : pochFactor isUpper θ₁ 1 / pochFactor isUpper θ₂ 1 =
        if isUpper then θ₁ / θ₂ else θ₂ / θ₁ := by
      cases isUpper <;> simp [pochFactor, ascPochhammer_one, div_eq_inv_mul, mul_comm]
    rw [monotonicitySignOn_nat_of_mono_or_anti (pochFactor_ratio_mono_of_pos isUpper hθ₁ hθ₂)
      (by rw [hf0, hf1]; intro h; cases isUpper <;> simp at h
          · exact hlt.ne' ((div_eq_one_iff_eq hθ₁.ne').mp h.symm)
          · exact hlt.ne ((div_eq_one_iff_eq hθ₂.ne').mp h.symm)),
      hf0, hf1, sgn_of_neg (sub_neg.mpr hlt)]
    cases isUpper <;> simp [one_lt_div, hθ₁, hθ₂, hlt, not_lt_of_gt hlt]
  · simp [div_self (pochFactor_pos isUpper hθ₁ _).ne']
  · have hf0 : pochFactor isUpper θ₁ 0 / pochFactor isUpper θ₂ 0 = 1 := by
      cases isUpper <;> simp [pochFactor]
    have hf1 : pochFactor isUpper θ₁ 1 / pochFactor isUpper θ₂ 1 =
        if isUpper then θ₁ / θ₂ else θ₂ / θ₁ := by
      cases isUpper <;> simp [pochFactor, ascPochhammer_one, div_eq_inv_mul, mul_comm]
    rw [monotonicitySignOn_nat_of_mono_or_anti (pochFactor_ratio_mono_of_pos isUpper hθ₁ hθ₂)
      (by rw [hf0, hf1]; intro h; cases isUpper <;> simp at h
          · exact hgt.ne ((div_eq_one_iff_eq hθ₁.ne').mp h.symm)
          · exact hgt.ne' ((div_eq_one_iff_eq hθ₂.ne').mp h.symm)),
      hf0, hf1, sgn_of_pos (sub_pos.mpr hgt)]
    cases isUpper <;> simp [one_lt_div, hθ₁, hθ₂, hgt, not_lt_of_gt hgt]

private lemma sign_signedHypergeomKernel_eq (isUpper : Bool) {l : ℝ} (hl : 0 < l) :
    monotonicitySignOn Set.univ (signedHypergeomKernel isUpper l) =
      if isUpper then 1 else -1 := by
  cases isUpper
  exacts [monotonicitySign_hypergeomLowerKernel hl, monotonicitySign_hypergeomUpperKernel hl]

private lemma signedHypergeomKernel_mono (isUpper : Bool) {l : ℝ} (hl : 0 < l) :
    MonotoneOn (signedHypergeomKernel isUpper l) Set.univ ∨
      AntitoneOn (signedHypergeomKernel isUpper l) Set.univ := by
  cases isUpper
  exacts [Or.inr (strictAntiOn_hypergeomLowerKernel hl).antitoneOn,
    Or.inl (strictMonoOn_hypergeomUpperKernel hl).monotoneOn]

private lemma lambdaKernel_poch_two_eq {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n)
    (isUpper₁ isUpper₂ : Bool) {x r s : ℝ} (hx : 0 < x) (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    lambdaKernel (fun u v k ↦ C₀ k * pochFactor isUpper₁ u k * pochFactor isUpper₂ v k * x ^ k)
        r s n = signedHypergeomKernel isUpper₁ r n := by
  have h1 := oneParamKernel_poch_one_eq (fun k ↦ mul_pos (hC₀ k) (pochFactor_pos isUpper₂ hs k))
    isUpper₁ hx hr n
  rw [lambdaKernel_def]; rw [oneParamKernel_def] at h1
  rwa [show (fun u ↦ Real.log (C₀ n * pochFactor isUpper₁ u n * pochFactor isUpper₂ s n * x ^ n)) =
    fun u ↦ Real.log ((C₀ n * pochFactor isUpper₂ s n) * pochFactor isUpper₁ u n * x ^ n) from
    funext fun u ↦ by congr 1; ring]

/-- Combined quotient-monotonicity, mixed-derivative, and $2 \times 2$ determinant sign property
with sign factor `sg` for a two-parameter positive kernel family. -/
@[expose, nolint defsWithUnderscore]
def TwoSlotSignProps (sg : ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ {l θ₁ θ₂ : ℝ}, 0 < l → 0 < θ₁ → 0 < θ₂ →
    0 ≤ sg * sgn (θ₁ - θ₂) * deriv (fun r ↦ Φ r θ₁ / Φ r θ₂) l) ∧
  (∀ l > 0, ∀ θ > 0,
    0 ≤ sg * deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (Φ l' θ')) l) θ) ∧
  (∀ l₁ > 0, ∀ l₂ > 0, ∀ θ₁ > 0, ∀ θ₂ > 0, l₁ ≤ l₂ → θ₁ ≤ θ₂ →
    0 ≤ sg * (Φ l₂ θ₂ * Φ l₁ θ₁ - Φ l₁ θ₂ * Φ l₂ θ₁))

/-- Characterization of `TwoSlotSignProps`. -/
theorem twoSlotSignProps_iff (sg : ℝ) (Φ : ℝ → ℝ → ℝ) :
    TwoSlotSignProps sg Φ ↔
      (∀ {l θ₁ θ₂ : ℝ}, 0 < l → 0 < θ₁ → 0 < θ₂ →
        0 ≤ sg * sgn (θ₁ - θ₂) * deriv (fun r ↦ Φ r θ₁ / Φ r θ₂) l) ∧
      (∀ l > 0, ∀ θ > 0,
        0 ≤ sg * deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (Φ l' θ')) l) θ) ∧
      (∀ l₁ > 0, ∀ l₂ > 0, ∀ θ₁ > 0, ∀ θ₂ > 0, l₁ ≤ l₂ → θ₁ ≤ θ₂ →
        0 ≤ sg * (Φ l₂ θ₂ * Φ l₁ θ₁ - Φ l₁ θ₂ * Φ l₂ θ₁)) :=
  Iff.rfl

/-- Quotient monotonicity projection from `TwoSlotSignProps`. -/
theorem TwoSlotSignProps.quotient_sign {sg : ℝ} {Φ : ℝ → ℝ → ℝ}
    (h : TwoSlotSignProps sg Φ) {l θ₁ θ₂ : ℝ} (hl : 0 < l) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 ≤ sg * sgn (θ₁ - θ₂) * deriv (fun r ↦ Φ r θ₁ / Φ r θ₂) l :=
  h.1 hl hθ₁ hθ₂

/-- Mixed derivative and determinant sign projections from `TwoSlotSignProps`. -/
theorem TwoSlotSignProps.mixed_and_determinant {sg : ℝ} {Φ : ℝ → ℝ → ℝ}
    (h : TwoSlotSignProps sg Φ) :
    (∀ l > 0, ∀ θ > 0,
      0 ≤ sg * deriv (fun θ' ↦ deriv (fun l' ↦ Real.log (Φ l' θ')) l) θ) ∧
    (∀ l₁ > 0, ∀ l₂ > 0, ∀ θ₁ > 0, ∀ θ₂ > 0, l₁ ≤ l₂ → θ₁ ≤ θ₂ →
      0 ≤ sg * (Φ l₂ θ₂ * Φ l₁ θ₁ - Φ l₁ θ₂ * Φ l₂ θ₁)) :=
  h.2

/-- General two-slot Pochhammer sign rule package for series with two Pochhammer parameter slots. -/
theorem two_slot_props {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 0 < C₀ n)
    (isUpper₁ isUpper₂ : Bool) {x : ℝ} (hx : 0 < x)
    (hw : HasMixedRegularity Measure.count Set.univ (Set.Ioi 0) (Set.Ioi 0)
      (fun l θ n ↦ C₀ n * pochFactor isUpper₁ l n * pochFactor isUpper₂ θ n * x ^ n))
    (Φ : ℝ → ℝ → ℝ)
    (hΦ : ∀ l > 0, ∀ θ > 0,
      Φ l θ = ∑' n : ℕ, C₀ n * pochFactor isUpper₁ l n * pochFactor isUpper₂ θ n * x ^ n) :
    TwoSlotSignProps ((if isUpper₁ then 1 else -1) * (if isUpper₂ then 1 else -1)) Φ := by
  let w : ℝ → ℝ → ℕ → ℝ :=
    fun r s n ↦ C₀ n * pochFactor isUpper₁ r n * pochFactor isUpper₂ s n * x ^ n
  have hk_fun : ∀ r > 0, ∀ s > 0, lambdaKernel w r s = signedHypergeomKernel isUpper₁ r :=
    fun r hr s hs ↦ funext (lambdaKernel_poch_two_eq hC₀ isUpper₁ isUpper₂ hx hr hs)
  have hl_fun : ∀ r > 0, ∀ s > 0, thetaKernel w r s = signedHypergeomKernel isUpper₂ s :=
    fun r hr s hs ↦ funext fun n ↦ by
      have h1 := oneParamKernel_poch_one_eq (fun k ↦ mul_pos (hC₀ k) (pochFactor_pos isUpper₁ hr k))
        isUpper₂ hx hs n
      rwa [thetaKernel_def, ← oneParamKernel_def]
  refine ⟨fun {l θ₁ θ₂} hl hθ₁ hθ₂ ↦ ?_, fun l hl θ hθ ↦ ?_,
    fun l₁ hl₁ l₂ hl₂ θ₁ hθ₁ θ₂ hθ₂ hl_le hθ_le ↦ ?_⟩
  · have hwr_eq : weightRatio w l θ₁ θ₂ =
        fun n : ℕ ↦ pochFactor isUpper₂ θ₁ n / pochFactor isUpper₂ θ₂ n := by
      ext n; rw [weightRatio_apply]; dsimp [w]
      field_simp [(hC₀ n).ne', (pochFactor_pos isUpper₁ hl n).ne',
        (pochFactor_pos isUpper₂ hθ₂ n).ne', (pow_pos hx n).ne']
    have hres := oneKernel_quotient_sign_rule (w := w) MeasurableSet.univ (by simp) isOpen_Ioi
      (hw.regularity_lambda θ₁ hθ₁) (hw.regularity_lambda θ₂ hθ₂) hl
      (fun n _ ↦ by rw [hk_fun l hl θ₁ hθ₁, hk_fun l hl θ₂ hθ₂])
      (hk_fun l hl θ₁ hθ₁ ▸ signedHypergeomKernel_mono isUpper₁ hl)
      (hwr_eq ▸ (pochFactor_ratio_mono_of_pos isUpper₂ hθ₁ hθ₂).imp
        (fun h ↦ h.monotoneOn _) (fun h ↦ h.antitoneOn _))
    rw [hk_fun l hl θ₁ hθ₁, sign_signedHypergeomKernel_eq isUpper₁ hl, hwr_eq,
      sign_pochFactor_ratio_eq isUpper₂ hθ₁ hθ₂] at hres
    have hquot_ev : (fun r ↦ weightIntegral Measure.count Set.univ w r θ₁ /
        weightIntegral Measure.count Set.univ w r θ₂) =ᶠ[𝓝 l] fun r ↦ Φ r θ₁ / Φ r θ₂ := by
      filter_upwards [isOpen_Ioi.mem_nhds hl] with r hr
      simp only [weightIntegral_count_univ, w, hΦ r hr _ hθ₁, hΦ r hr _ hθ₂]
    rw [hquot_ev.deriv_eq] at hres
    linarith [mul_assoc (if isUpper₁ then (1 : ℝ) else -1) (if isUpper₂ then (1 : ℝ) else -1)
      (sgn (θ₁ - θ₂))]
  · have hmix := twoKernel_sign_rule (w := w) MeasurableSet.univ (by simp) isOpen_Ioi isOpen_Ioi hw
      hl hθ (fun s' hs' n _ ↦ by rw [hk_fun l hl s' hs', hk_fun l hl θ hθ])
      (hk_fun l hl θ hθ ▸ signedHypergeomKernel_mono isUpper₁ hl)
      (hl_fun l hl θ hθ ▸ signedHypergeomKernel_mono isUpper₂ hθ)
    rw [hk_fun l hl θ hθ, hl_fun l hl θ hθ, sign_signedHypergeomKernel_eq isUpper₁ hl,
      sign_signedHypergeomKernel_eq isUpper₂ hθ] at hmix
    have hderiv_ev :
        (fun θ' ↦ deriv (fun l' ↦ Real.log (weightIntegral Measure.count Set.univ w l' θ')) l)
          =ᶠ[𝓝 θ] fun θ' ↦ deriv (fun l' ↦ Real.log (Φ l' θ')) l := by
      filter_upwards [isOpen_Ioi.mem_nhds hθ] with θ' hθ'
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hl] with l' hl'
        simp only [weightIntegral_count_univ, w, hΦ l' hl' θ' hθ'])
    rwa [hderiv_ev.deriv_eq] at hmix
  · have hdet := twoKernel_determinant_sign (w := w) MeasurableSet.univ (by simp) isOpen_Ioi
      (convex_Ioi 0) isOpen_Ioi (convex_Ioi 0) hw
      (fun r hr s₁ hs₁ s₂ hs₂ n _ ↦ by rw [hk_fun r hr s₁ hs₁, hk_fun r hr s₂ hs₂])
      (fun r hr s hs ↦ hk_fun r hr s hs ▸ signedHypergeomKernel_mono isUpper₁ hr)
      (fun r hr s hs ↦ hl_fun r hr s hs ▸ signedHypergeomKernel_mono isUpper₂ hs)
      (fun r hr s hs ↦ hk_fun r hr s hs ▸ sign_signedHypergeomKernel_eq isUpper₁ hr)
      (fun r hr s hs ↦ hl_fun r hr s hs ▸ sign_signedHypergeomKernel_eq isUpper₂ hs)
      hl₁ hl₂ hθ₁ hθ₂ hl_le hθ_le
    simpa only [weightIntegral_count_univ, w, ← hΦ l₂ hl₂ θ₂ hθ₂, ← hΦ l₁ hl₁ θ₁ hθ₁,
      ← hΦ l₁ hl₁ θ₂ hθ₂, ← hΦ l₂ hl₂ θ₁ hθ₁] using hdet

end Papers.arxiv_2607_02511

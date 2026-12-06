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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2607_02511.VarianceRule
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Shifted Hypergeometric Transform Criterion (Kalmykov–Karp Type)

This module formalizes Subsection 3.5 of `arXiv:2607.02511` in Lean with
standard axioms: the rank-uniform positive Laplace transform criterion (Proposition 3.7) for
log-convexity and Turán inequalities of the shifted
hypergeometric series $f(\mu; x)$, together with its balanced ($p = q$) Mellin-density
specialization and unbalanced ($p > q$) additive-convolution preservation corollaries.

## Main declarations

* `Papers.arxiv_2607_02511.shiftedGammaRatio`,
  `Papers.arxiv_2607_02511.shiftedHypergeomSeries`,
  `Papers.arxiv_2607_02511.shiftedHypergeomTuran`,
  `Papers.arxiv_2607_02511.shiftedHypergeomSeries_eq_mul_generalized`,
  `Papers.arxiv_2607_02511.summable_shiftedHypergeomSeries_of_le`,
  `Papers.arxiv_2607_02511.summable_shiftedHypergeomSeries_of_eq_add_one`:
  shifted gamma ratio $\Gamma(\mathbf{a} + z) / \Gamma(\mathbf{b} + z)$, shifted hypergeometric
  series $f(\mu; x)$, Turán difference $\Delta_f(\mu; \alpha, \beta; x)$, bridge to
  `Hypergeometric.generalized`, and termwise summability for $p \le q$ and $p = q + 1$.
* `Papers.arxiv_2607_02511.shiftedHypergeomLaplaceDensity`,
  `Papers.arxiv_2607_02511.shiftedGammaRatio_add_nat_eq_laplace`,
  `Papers.arxiv_2607_02511.shiftedHypergeomSeries_eq_laplace`,
  `Papers.arxiv_2607_02511.convexOn_log_shiftedHypergeomSeries_of_laplace`,
  `Papers.arxiv_2607_02511.shiftedHypergeomTuran_nonpos_of_laplace`:
  Proposition 3.7, representing $f(\mu; x)$ as a
  positive Laplace transform with kernel $H_x(t) = g_0(t) \exp(x e^{-t})$ and deducing
  log-convexity in $\mu > 0$ and $\Delta_f(\mu; \alpha, \beta; x) \le 0$.
* `Papers.arxiv_2607_02511.mellinToLaplaceDensity`,
  `Papers.arxiv_2607_02511.convexOn_log_shiftedHypergeomSeries_of_mellinDensity`,
  `Papers.arxiv_2607_02511.shiftedHypergeomTuran_nonpos_of_mellinDensity`:
  balanced ($p = q$) Mellin-density corollary via $s = e^{-t}$.
* `Papers.arxiv_2607_02511.additiveConv`,
  `Papers.arxiv_2607_02511.gammaLaplaceDensity`,
  `Papers.arxiv_2607_02511.shiftedGammaRatio_snoc_eq_laplace_additiveConv`,
  `Papers.arxiv_2607_02511.shiftedHypergeomTuran_snoc_nonpos_of_laplace`,
  `Papers.arxiv_2607_02511.shiftedHypergeomTuran_nonpos_of_subvector`:
  additive convolution preservation of positive Laplace representations and unbalanced ($p > q$)
  subvector corollaries.

## Source correspondence

* Subsection 3.5, A shifted hypergeometric transform criterion:
  Proposition 3.7, Eq. (11), and balanced/unbalanced corollaries (lines 1009–1058).

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_02511

/-! ### 1. Shifted Hypergeometric Series and Turán Difference -/

/-- Shifted gamma parameter ratio
$\Gamma(\mathbf{a} + z) / \Gamma(\mathbf{b} + z) =
(\prod_i \Gamma(a_i + z)) / (\prod_j \Gamma(b_j + z))$. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedGammaRatio (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) : ℝ :=
  (∏ i : Fin p, Real.Gamma (a i + z)) / (∏ j : Fin q, Real.Gamma (b j + z))

/-- Unfolding identity for `shiftedGammaRatio`. -/
theorem shiftedGammaRatio_def (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) :
    shiftedGammaRatio p q a b z =
      (∏ i : Fin p, Real.Gamma (a i + z)) / (∏ j : Fin q, Real.Gamma (b j + z)) := by
  unfold shiftedGammaRatio; rfl

/-- Evaluation simp lemma for `shiftedGammaRatio`. -/
@[simp, grind =]
theorem shiftedGammaRatio_apply (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) :
    shiftedGammaRatio p q a b z =
      (∏ i : Fin p, Real.Gamma (a i + z)) / (∏ j : Fin q, Real.Gamma (b j + z)) :=
  shiftedGammaRatio_def p q a b z

/-- Strict positivity of `shiftedGammaRatio p q a b z` when $a_i + z > 0$ and $b_j + z > 0$. -/
theorem shiftedGammaRatio_pos {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {z : ℝ}
    (ha : ∀ i, 0 < a i + z) (hb : ∀ j, 0 < b j + z) :
    0 < shiftedGammaRatio p q a b z := by
  rw [shiftedGammaRatio_apply]
  exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (ha i))
    (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (hb j))

/-- Nonnegativity of `shiftedGammaRatio p q a b z` when $a_i + z > 0$ and $b_j + z > 0$. -/
theorem shiftedGammaRatio_nonneg {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {z : ℝ}
    (ha : ∀ i, 0 < a i + z) (hb : ∀ j, 0 < b j + z) :
    0 ≤ shiftedGammaRatio p q a b z :=
  (shiftedGammaRatio_pos ha hb).le

private theorem gamma_add_nat_eq_mul_ascPochhammer {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.Gamma (u + n) = Real.Gamma u * (_root_.ascPochhammer ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity), ih]
    ring

private theorem ascPochhammer_eval_eq_prod_range_real (t : ℝ) (n : ℕ) :
    (_root_.ascPochhammer ℝ n).eval t = ∏ i ∈ Finset.range n, (t + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [_root_.ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private theorem ascPochhammer_eval_pos_of_pos_real {u : ℝ} (hu : 0 < u) (n : ℕ) :
    0 < (_root_.ascPochhammer ℝ n).eval u := by
  rw [ascPochhammer_eval_eq_prod_range_real]
  exact Finset.prod_pos fun i _ ↦ add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg i)

private theorem summable_generalized_of_le_aux {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℝ)
    {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) (x : ℝ) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b x k) := by
  let M : ℝ := ∑ i : Fin p, |a i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (M + 2 * (2 ^ q * |x|) + 1)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    have hq_nn : 0 ≤ 2 * (2 ^ q * |x|) := by positivity
    linarith
  have hstep : ∀ k : ℕ, K ≤ k →
      ‖Hypergeometric.generalizedCoeff a b x (k + 1)‖ ≤
        (1 / 2 : ℝ) * ‖Hypergeometric.generalizedCoeff a b x k‖ := by
    intro k hKk
    have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hKk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := hK1.trans hkK
    have hprod_le : ∀ {m : ℕ} (s : Finset (Fin m)) (f g : Fin m → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro m s
      induction s using Finset.induction_on with
      | empty => intro _ _ _ _; simp
      | @insert x s hx ih =>
        intro f g hf hfg
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
          (ih f g (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          ((hf x (Finset.mem_insert_self x s)).trans (hfg x (Finset.mem_insert_self x s)))
    have hnum_prod : ∏ i : Fin p, |a i + (k : ℝ)| ≤ (2 * (k : ℝ)) ^ q := by
      calc ∏ i : Fin p, |a i + (k : ℝ)|
          ≤ ∏ _i : Fin p, (2 * (k : ℝ)) :=
            hprod_le Finset.univ _ _ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
              have hiM : |a i| ≤ M :=
                Finset.single_le_sum (f := fun j : Fin p ↦ |a j|)
                  (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)
              have hq_nn : 0 ≤ 2 * (2 ^ q * |x|) := by positivity
              calc |a i + (k : ℝ)| ≤ |a i| + |(k : ℝ)| := abs_add_le _ _
                _ = |a i| + (k : ℝ) := by rw [abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
                _ ≤ 2 * (k : ℝ) := by linarith
        _ = (2 * (k : ℝ)) ^ p := by simp
        _ ≤ (2 * (k : ℝ)) ^ q := pow_le_pow_right₀ (by linarith) hpq
    have hden_prod : (k : ℝ) ^ q ≤ ∏ j : Fin q, (b j + (k : ℝ)) := by
      calc (k : ℝ) ^ q = ∏ _j : Fin q, (k : ℝ) := by simp
        _ ≤ ∏ j : Fin q, (b j + (k : ℝ)) :=
            hprod_le Finset.univ _ _ (fun _ _ ↦ Nat.cast_nonneg k) fun j _ ↦ by linarith [hb j]
    have hden_pos : 0 < ∏ j : Fin q, (b j + (k : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by linarith [hb j]
    have hcoeff_succ : ‖Hypergeometric.generalizedCoeff a b x (k + 1)‖ =
        ‖Hypergeometric.generalizedCoeff a b x k‖ *
          (((∏ i : Fin p, |a i + (k : ℝ)|) * |x|) /
            (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ)))) := by
      rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def]
      simp only [_root_.ascPochhammer_succ_eval, Finset.prod_mul_distrib, pow_succ,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, abs_div,
        abs_mul, Finset.abs_prod]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hprod_b_ne : (∏ j : Fin q, |(_root_.ascPochhammer ℝ k).eval (b j)|) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦
          abs_pos.mpr (ascPochhammer_eval_pos_of_pos_real (hb j) k).ne').ne'
      have hden_abs : ∏ j : Fin q, |b j + (k : ℝ)| = ∏ j : Fin q, (b j + (k : ℝ)) :=
        Finset.prod_congr rfl fun j _ ↦ abs_of_pos (by linarith [hb j])
      rw [abs_of_pos (a := (k : ℝ) + 1)
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one),
        abs_of_pos (a := (k.factorial : ℝ)) (Nat.cast_pos.mpr k.factorial_pos), hden_abs]
      field_simp [hfac_ne, hprod_b_ne, hden_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
    have hrat_le : ((∏ i : Fin p, |a i + (k : ℝ)|) * |x|) /
        (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ))) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (∏ i : Fin p, |a i + (k : ℝ)|) * |x| * 2 ≤ ((2 * (k : ℝ)) ^ q) * |x| * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_prod (abs_nonneg x))
          (by norm_num)
      have h2 : (2 * (2 ^ q * |x|)) * (k : ℝ) ^ q ≤
          ((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ)) :=
        mul_le_mul (by linarith) hden_prod (by positivity) (by positivity)
      calc (∏ i : Fin p, |a i + (k : ℝ)|) * |x| * 2 ≤ ((2 * (k : ℝ)) ^ q) * |x| * 2 := h1
        _ = (2 * (2 ^ q * |x|)) * (k : ℝ) ^ q := by rw [mul_pow]; ring
        _ ≤ ((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ)) := h2
        _ = 1 * (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ))) := (one_mul _).symm
    rw [hcoeff_succ]
    exact (mul_le_mul_of_nonneg_left hrat_le (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hgeom : ∀ m : ℕ,
      ‖Hypergeometric.generalizedCoeff a b x (m + K)‖ ≤
        ‖Hypergeometric.generalizedCoeff a b x K‖ * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add]
      calc ‖Hypergeometric.generalizedCoeff a b x (d + K + 1)‖
          ≤ (1 / 2 : ℝ) * ‖Hypergeometric.generalizedCoeff a b x (d + K)‖ :=
            hstep (d + K) (Nat.le_add_left K d)
        _ ≤ (1 / 2 : ℝ) * (‖Hypergeometric.generalizedCoeff a b x K‖ * (1 / 2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ‖Hypergeometric.generalizedCoeff a b x K‖ * (1 / 2 : ℝ) ^ (d + 1) := by
            rw [pow_succ']; ring
  have hsum_shift : Summable (fun m : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b x (m + K)‖) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).of_nonneg_of_le
      (fun _ : ℕ ↦ norm_nonneg _) hgeom
  exact ((summable_nat_add_iff K).mp hsum_shift).of_norm

private theorem summable_generalized_of_eq_add_one_aux {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℝ)
    {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b x k) := by
  let aC : Fin p → ℂ := fun i ↦ (a i : ℂ)
  let bC : Fin q → ℂ := fun j ↦ (b j : ℂ)
  have hnr : Hypergeometric.NonResonantLower bC := by
    rw [Hypergeometric.nonResonantLower_iff]
    intro j m hzero
    have hpos : 0 < b j + (m : ℝ) := add_pos_of_pos_of_nonneg (hb j) (Nat.cast_nonneg m)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp (by simpa [bC] using hzero))
  have hsumC := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one
    (le_of_eq hpq) aC hnr (z := (x : ℂ)) (by simpa using hx)
  have hsumR : Summable (fun k : ℕ ↦ ((Hypergeometric.generalizedCoeff a b x k : ℝ) : ℂ)) :=
    hsumC.congr fun k ↦ (Hypergeometric.map_generalizedCoeff (algebraMap ℝ ℂ) a b x k).symm
  exact Complex.summable_ofReal.mp hsumR

private theorem generalized_pos_aux {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1)) :
    0 < Hypergeometric.generalized a b x := by
  rcases hx with rfl | hx
  · rw [Hypergeometric.generalized_zero]
    exact one_pos
  rw [Hypergeometric.generalized_def]
  have hsum : Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b x k) := by
    rcases hx with hpq | ⟨hpq1, hxa⟩
    · exact summable_generalized_of_le_aux hpq a hb x
    · exact summable_generalized_of_eq_add_one_aux hpq1 a hb hxa
  have hnn : ∀ k : ℕ, 0 ≤ Hypergeometric.generalizedCoeff a b x k := by
    intro k
    rw [Hypergeometric.generalizedCoeff_def]
    exact div_nonneg
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ (ascPochhammer_eval_pos_of_pos_real (ha i) k).le)
        (pow_nonneg hx0 k))
      (mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun j _ ↦ (ascPochhammer_eval_pos_of_pos_real (hb j) k).le))
  have h0 : 0 < Hypergeometric.generalizedCoeff a b x 0 := by simp
  exact h0.trans_le (hsum.le_tsum 0 fun k _ ↦ hnn k)

/-- Termwise identity relating the $n$-th summand of `shiftedHypergeomSeries` to
`Hypergeometric.generalizedCoeff` at shifted parameters $\mathbf{a} + \mu$ and
$\mathbf{b} + \mu$. -/
theorem shiftedGammaRatio_add_nat_mul_div_factorial_eq {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {μ : ℝ} (ha : ∀ i, 0 < a i + μ) (hb : ∀ j, 0 < b j + μ) (x : ℝ) (n : ℕ) :
    shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ)) =
      shiftedGammaRatio p q a b μ *
        Hypergeometric.generalizedCoeff (fun i ↦ a i + μ) (fun j ↦ b j + μ) x n := by
  rw [shiftedGammaRatio_apply, shiftedGammaRatio_apply, Hypergeometric.generalizedCoeff_def]
  have hnum : (∏ i : Fin p, Real.Gamma (a i + (μ + n))) =
      (∏ i : Fin p, Real.Gamma (a i + μ)) *
        (∏ i : Fin p, (_root_.ascPochhammer ℝ n).eval (a i + μ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← add_assoc, gamma_add_nat_eq_mul_ascPochhammer (ha i) n]
  have hden : (∏ j : Fin q, Real.Gamma (b j + (μ + n))) =
      (∏ j : Fin q, Real.Gamma (b j + μ)) *
        (∏ j : Fin q, (_root_.ascPochhammer ℝ n).eval (b j + μ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← add_assoc, gamma_add_nat_eq_mul_ascPochhammer (hb j) n]
  rw [hnum, hden]
  have hΓb : (∏ j : Fin q, Real.Gamma (b j + μ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Real.Gamma_pos_of_pos (hb j)).ne'
  have hPb : (∏ j : Fin q, (_root_.ascPochhammer ℝ n).eval (b j + μ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ascPochhammer_eval_pos_of_pos_real (hb j) n).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hΓb, hPb, hfac]

/-- Shifted hypergeometric series
$f(\mu; x) = \sum_{n \ge 0} \frac{\Gamma(\mathbf{a} + \mu + n)}{\Gamma(\mathbf{b} + \mu + n)}
\frac{x^n}{n!}$. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedHypergeomSeries (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (μ x : ℝ) : ℝ :=
  ∑' n : ℕ, shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))

/-- Unfolding identity for `shiftedHypergeomSeries`. -/
theorem shiftedHypergeomSeries_def (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (μ x : ℝ) :
    shiftedHypergeomSeries p q a b μ x =
      ∑' n : ℕ, shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ)) := by
  unfold shiftedHypergeomSeries; rfl

/-- Evaluation simp lemma for `shiftedHypergeomSeries`. -/
@[simp, grind =]
theorem shiftedHypergeomSeries_apply (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (μ x : ℝ) :
    shiftedHypergeomSeries p q a b μ x =
      ∑' n : ℕ, shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ)) :=
  shiftedHypergeomSeries_def p q a b μ x

/-- Factorization of `shiftedHypergeomSeries` into `shiftedGammaRatio` times
`Hypergeometric.generalized` whenever $a_i + \mu > 0$ and $b_j + \mu > 0$. -/
theorem shiftedHypergeomSeries_eq_mul_generalized {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {μ : ℝ} (ha : ∀ i, 0 < a i + μ) (hb : ∀ j, 0 < b j + μ) (x : ℝ) :
    shiftedHypergeomSeries p q a b μ x =
      shiftedGammaRatio p q a b μ *
        Hypergeometric.generalized (fun i ↦ a i + μ) (fun j ↦ b j + μ) x := by
  rw [shiftedHypergeomSeries_apply, Hypergeometric.generalized_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ shiftedGammaRatio_add_nat_mul_div_factorial_eq ha hb x n

private theorem summable_shiftedHypergeomSeries_of_pos_params {p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} {μ : ℝ} (ha : ∀ i, 0 < a i + μ) (hb : ∀ j, 0 < b j + μ) {x : ℝ}
    (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1)) :
    Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))) := by
  rcases hx with rfl | hx
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [hn]
  have hsum_gen :
      Summable (fun n : ℕ ↦
        Hypergeometric.generalizedCoeff (fun i ↦ a i + μ) (fun j ↦ b j + μ) x n) := by
    rcases hx with hpq | ⟨hpq1, hxa⟩
    · exact summable_generalized_of_le_aux hpq (fun i ↦ a i + μ) hb x
    · exact summable_generalized_of_eq_add_one_aux hpq1 (fun i ↦ a i + μ) hb hxa
  exact (hsum_gen.mul_left (shiftedGammaRatio p q a b μ)).congr fun n ↦
    (shiftedGammaRatio_add_nat_mul_div_factorial_eq ha hb x n).symm

/-- Termwise summability of `shiftedHypergeomSeries` across the convergence regime
$x = 0$, $p \le q$ (for all $x \in \mathbb{R}$), or $p = q + 1$ with $|x| < 1$. -/
theorem summable_shiftedHypergeomSeries_of_converges {p q : ℕ} (a : Fin p → ℝ) {b : Fin q → ℝ}
    {μ : ℝ} (hb : ∀ j, 0 < b j + μ) {x : ℝ}
    (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1)) :
    Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))) := by
  rcases hx with rfl | hx'
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [hn]
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑ i : Fin p, |a i + μ|) + 1)
  have haK : ∀ i : Fin p, 0 < a i + (μ + K) := by
    intro i
    have hi : |a i + μ| ≤ ∑ l : Fin p, |a l + μ| :=
      Finset.single_le_sum (f := fun l : Fin p ↦ |a l + μ|)
        (fun l _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [neg_abs_le (a i + μ)]
  have hbK : ∀ j : Fin q, 0 < b j + (μ + K) := fun j ↦ by
    linarith [hb j, Nat.cast_nonneg (α := ℝ) K]
  have hsumK :=
    (summable_shiftedHypergeomSeries_of_pos_params haK hbK (Or.inr hx')).norm.mul_left (|x| ^ K)
  refine ((summable_nat_add_iff K).mp
    (hsumK.of_nonneg_of_le (fun m ↦ norm_nonneg
      (shiftedGammaRatio p q a b (μ + ((m + K : ℕ) : ℝ)) *
        (x ^ (m + K) / ((m + K).factorial : ℝ)))) ?_)).of_norm
  intro m
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    show μ + ((m + K : ℕ) : ℝ) = (μ + K) + (m : ℝ) by push_cast; ring]
  have hfac_le : (m.factorial : ℝ) ≤ ((m + K).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m K))
  have hfac_m_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have hfac_mK_pos : (0 : ℝ) < (m + K).factorial := Nat.cast_pos.mpr (m + K).factorial_pos
  have hpow : |x ^ (m + K) / ((m + K).factorial : ℝ)| ≤
      |x| ^ K * |x ^ m / (m.factorial : ℝ)| := by
    rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos hfac_mK_pos, abs_of_pos hfac_m_pos,
      pow_add, mul_comm (|x| ^ m) (|x| ^ K), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) m) hfac_m_pos hfac_le)
      (pow_nonneg (abs_nonneg x) K)
  calc
    |shiftedGammaRatio p q a b ((μ + K) + m)| * |x ^ (m + K) / ((m + K).factorial : ℝ)| ≤
        |shiftedGammaRatio p q a b ((μ + K) + m)| * (|x| ^ K * |x ^ m / (m.factorial : ℝ)|) :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = |x| ^ K * (|shiftedGammaRatio p q a b ((μ + K) + m)| * |x ^ m / (m.factorial : ℝ)|) := by
      ring

/-- Termwise summability of `shiftedHypergeomSeries` for $p \le q$ and all $x \in \mathbb{R}$. -/
theorem summable_shiftedHypergeomSeries_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℝ)
    {b : Fin q → ℝ} {μ : ℝ} (hb : ∀ j, 0 < b j + μ) (x : ℝ) :
    Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))) :=
  summable_shiftedHypergeomSeries_of_converges a hb (Or.inr (Or.inl hpq))

/-- Termwise summability of `shiftedHypergeomSeries` for $p = q + 1$ and $|x| < 1$. -/
theorem summable_shiftedHypergeomSeries_of_eq_add_one {p q : ℕ} (hpq : p = q + 1) (a : Fin p → ℝ)
    {b : Fin q → ℝ} {μ : ℝ} (hb : ∀ j, 0 < b j + μ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))) :=
  summable_shiftedHypergeomSeries_of_converges a hb (Or.inr (Or.inr ⟨hpq, hx⟩))

/-- Strict positivity $f(\mu; x) > 0$ when $a_i + \mu > 0$, $b_j + \mu > 0$, and $x \ge 0$ in the
convergence domain. -/
theorem shiftedHypergeomSeries_pos {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {μ : ℝ}
    (ha : ∀ i, 0 < a i + μ) (hb : ∀ j, 0 < b j + μ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1)) :
    0 < shiftedHypergeomSeries p q a b μ x := by
  rw [shiftedHypergeomSeries_eq_mul_generalized ha hb x]
  exact mul_pos (shiftedGammaRatio_pos ha hb) (generalized_pos_aux ha hb hx0 hx)

/-- Turán determinant difference
$\Delta_f(\mu; \alpha, \beta; x) = f(\mu + \alpha; x) f(\mu + \beta; x) -
f(\mu; x) f(\mu + \alpha + \beta; x)$. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedHypergeomTuran (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ)
    (μ α β x : ℝ) : ℝ :=
  shiftedHypergeomSeries p q a b (μ + α) x * shiftedHypergeomSeries p q a b (μ + β) x -
    shiftedHypergeomSeries p q a b μ x * shiftedHypergeomSeries p q a b (μ + α + β) x

/-- Unfolding identity for `shiftedHypergeomTuran`. -/
theorem shiftedHypergeomTuran_def (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (μ α β x : ℝ) :
    shiftedHypergeomTuran p q a b μ α β x =
      shiftedHypergeomSeries p q a b (μ + α) x * shiftedHypergeomSeries p q a b (μ + β) x -
        shiftedHypergeomSeries p q a b μ x * shiftedHypergeomSeries p q a b (μ + α + β) x := by
  unfold shiftedHypergeomTuran; rfl

/-- Evaluation simp lemma for `shiftedHypergeomTuran`. -/
@[simp, grind =]
theorem shiftedHypergeomTuran_apply (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) (μ α β x : ℝ) :
    shiftedHypergeomTuran p q a b μ α β x =
      shiftedHypergeomSeries p q a b (μ + α) x * shiftedHypergeomSeries p q a b (μ + β) x -
        shiftedHypergeomSeries p q a b μ x * shiftedHypergeomSeries p q a b (μ + α + β) x :=
  shiftedHypergeomTuran_def p q a b μ α β x

/-- Log-convexity of $\mu \mapsto f(\mu; x)$ on $(0, \infty)$ implies the Turán inequality
$\Delta_f(\mu; \alpha, \beta; x) \le 0$ for all $\mu > 0$ and $\alpha, \beta \ge 0$. -/
theorem shiftedHypergeomTuran_nonpos_of_convexOn_log {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {x : ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) (fun r ↦ Real.log (shiftedHypergeomSeries p q a b r x)))
    (hpos : ∀ r > 0, 0 < shiftedHypergeomSeries p q a b r x) {μ α β : ℝ} (hμ : 0 < μ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran p q a b μ α β x ≤ 0 := by
  rw [shiftedHypergeomTuran_apply]
  exact sub_nonpos.mpr
    (mul_le_mul_of_convexOn_log hconv (fun r hr ↦ hpos r hr) hμ hα hβ
      (Set.mem_Ioi.mpr (by linarith [hμ, hα, hβ])))

/-! ### 2. Positive Laplace Transform Criterion (Proposition 3.7) -/

/-- Laplace representing kernel $H_x(t) = g_0(t) \exp(x e^{-t}) =
\sum_{n \ge 0} e^{-nt} g_0(t) x^n / n!$ associated to a Laplace density $g_0$. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedHypergeomLaplaceDensity (g₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  g₀ t * Real.exp (x * Real.exp (-t))

/-- Unfolding identity for `shiftedHypergeomLaplaceDensity`. -/
theorem shiftedHypergeomLaplaceDensity_def (g₀ : ℝ → ℝ) (x t : ℝ) :
    shiftedHypergeomLaplaceDensity g₀ x t = g₀ t * Real.exp (x * Real.exp (-t)) := by
  unfold shiftedHypergeomLaplaceDensity; rfl

/-- Evaluation simp lemma for `shiftedHypergeomLaplaceDensity`. -/
@[simp, grind =]
theorem shiftedHypergeomLaplaceDensity_apply (g₀ : ℝ → ℝ) (x t : ℝ) :
    shiftedHypergeomLaplaceDensity g₀ x t = g₀ t * Real.exp (x * Real.exp (-t)) :=
  shiftedHypergeomLaplaceDensity_def g₀ x t

/-- Nonnegativity of `shiftedHypergeomLaplaceDensity` whenever $g_0(t) \ge 0$. -/
theorem shiftedHypergeomLaplaceDensity_nonneg {g₀ : ℝ → ℝ} (hg₀ : ∀ t, 0 ≤ g₀ t) (x t : ℝ) :
    0 ≤ shiftedHypergeomLaplaceDensity g₀ x t :=
  mul_nonneg (hg₀ t) (Real.exp_pos _).le

private theorem measurable_shiftedHypergeomLaplaceDensity {g₀ : ℝ → ℝ} (hg₀ : Measurable g₀)
    (x : ℝ) : Measurable (shiftedHypergeomLaplaceDensity g₀ x) := by
  unfold shiftedHypergeomLaplaceDensity
  exact hg₀.mul
    (Real.measurable_exp.comp (measurable_const.mul (Real.measurable_exp.comp measurable_neg)))

/-- Exponential generating series identity
$\sum_{n \ge 0} e^{-nt} g_0(t) \frac{x^n}{n!} = g_0(t) \exp(x e^{-t})$. -/
theorem tsum_exp_neg_nat_mul_eq_shiftedHypergeomLaplaceDensity (g₀ : ℝ → ℝ) (x t : ℝ) :
    (∑' n : ℕ, Real.exp (-(n : ℝ) * t) * g₀ t * (x ^ n / (n.factorial : ℝ))) =
      shiftedHypergeomLaplaceDensity g₀ x t := by
  have hsum_exp : Real.exp (x * Real.exp (-t)) =
      ∑' n : ℕ, (x * Real.exp (-t)) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [shiftedHypergeomLaplaceDensity_apply, hsum_exp, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : Real.exp (-(n : ℝ) * t) = (Real.exp (-t)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp, mul_pow]
  ring

/-- First assertion of Proposition 3.7: if $g_0$ is a
Laplace representing density for $\Gamma(\mathbf{a} + \mu) / \Gamma(\mathbf{b} + \mu)$ on
$(0, \infty)$, then $g_n(t) = e^{-nt} g_0(t)$ represents
$\Gamma(\mathbf{a} + \mu + n) / \Gamma(\mathbf{b} + \mu + n)$ for every $n \in \mathbb{N}$. -/
theorem shiftedGammaRatio_add_nat_eq_laplace {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {g₀ : ℝ → ℝ}
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t ↦ Real.exp (-μ * t) * (Real.exp (-(n : ℝ) * t) * g₀ t)) ∧
      shiftedGammaRatio p q a b (μ + n) =
        ∫ t : ℝ, Real.exp (-μ * t) * (Real.exp (-(n : ℝ) * t) * g₀ t) := by
  have hμn : 0 < μ + (n : ℝ) := by positivity
  have hcongr : (fun t : ℝ ↦ Real.exp (-μ * t) * (Real.exp (-(n : ℝ) * t) * g₀ t)) =
      fun t : ℝ ↦ Real.exp (-(μ + (n : ℝ)) * t) * g₀ t := by
    ext t
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hcongr]
  exact ⟨hg₀_int (μ + n) hμn, hg₀_rep (μ + n) hμn⟩

/-- Second assertion of Proposition 3.7: for every $x \ge 0$
in the convergence domain, $f(\mu; x) = \int_{\mathbb{R}} e^{-\mu t} H_x(t)\,\mathrm{d}t$ with
$H_x(t) = g_0(t) \exp(x e^{-t}) \ge 0$. -/
theorem shiftedHypergeomSeries_eq_laplace {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx : 0 ≤ x)
    (hsum : ∀ μ > 0,
      Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))))
    {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t : ℝ ↦ Real.exp (-μ * t) * shiftedHypergeomLaplaceDensity g₀ x t) ∧
      shiftedHypergeomSeries p q a b μ x =
        ∫ t : ℝ, Real.exp (-μ * t) * shiftedHypergeomLaplaceDensity g₀ x t := by
  let u : ℕ → ℝ → ℝ := fun n t ↦
    Real.exp (-μ * t) * (Real.exp (-(n : ℝ) * t) * g₀ t * (x ^ n / (n.factorial : ℝ)))
  have hu_nn : ∀ (n : ℕ) (t : ℝ), 0 ≤ u n t := fun n t ↦
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hg₀_nn t))
        (div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _)))
  have hu_meas : ∀ n : ℕ, AEStronglyMeasurable (u n) volume := fun n ↦
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hg₀_meas).mul
        measurable_const)).aestronglyMeasurable
  have hu_int : ∀ n : ℕ, Integrable (u n) volume := by
    intro n
    obtain ⟨hint_n, _⟩ := shiftedGammaRatio_add_nat_eq_laplace hg₀_int hg₀_rep n hμ
    have heq : u n = fun t ↦
        (Real.exp (-μ * t) * (Real.exp (-(n : ℝ) * t) * g₀ t)) * (x ^ n / (n.factorial : ℝ)) := by
      ext t; dsimp only [u]; ring
    rw [heq]
    exact hint_n.mul_const _
  have hu_integral : ∀ n : ℕ,
      ∫ t : ℝ, u n t = shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ)) := by
    intro n
    obtain ⟨_, hrep_n⟩ := shiftedGammaRatio_add_nat_eq_laplace hg₀_int hg₀_rep n hμ
    have heq : u n = fun t ↦
        (Real.exp (-μ * t) * (Real.exp (-(n : ℝ) * t) * g₀ t)) * (x ^ n / (n.factorial : ℝ)) := by
      ext t; dsimp only [u]; ring
    rw [heq, integral_mul_const, ← hrep_n]
  have h_sum_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖u n t‖ₑ) ≠ ⊤ := by
    have hterm : ∀ n : ℕ, ∫⁻ t : ℝ, ‖u n t‖ₑ =
        ENNReal.ofReal (shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))) := by
      intro n
      have hcongr : (fun t : ℝ ↦ ‖u n t‖ₑ) = fun t : ℝ ↦ ENNReal.ofReal (u n t) := by
        ext t
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn n t)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hu_int n) (ae_of_all _ (hu_nn n)),
        hu_integral n]
    simp_rw [hterm]
    have hterm_nn : ∀ n : ℕ,
        0 ≤ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ)) := by
      intro n
      rw [← hu_integral n]
      exact integral_nonneg (hu_nn n)
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (hsum μ hμ)]
    exact ENNReal.ofReal_ne_top
  have htsum_eq : (fun t : ℝ ↦ ∑' n : ℕ, u n t) =
      fun t : ℝ ↦ Real.exp (-μ * t) * shiftedHypergeomLaplaceDensity g₀ x t := by
    ext t
    dsimp only [u]
    rw [tsum_mul_left, tsum_exp_neg_nat_mul_eq_shiftedHypergeomLaplaceDensity]
  have h_int_tsum : Integrable (fun t : ℝ ↦ ∑' n : ℕ, u n t) volume := by
    refine ⟨?_, ?_⟩
    · rw [htsum_eq]
      exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (measurable_shiftedHypergeomLaplaceDensity hg₀_meas x)).aestronglyMeasurable
    · rw [HasFiniteIntegral]
      calc
        ∫⁻ t : ℝ, ‖∑' n : ℕ, u n t‖ₑ ≤ ∫⁻ t : ℝ, ∑' n : ℕ, ‖u n t‖ₑ :=
          lintegral_mono fun t ↦ eNorm_tsum_le_tsum_eNorm
        _ = ∑' n : ℕ, ∫⁻ t : ℝ, ‖u n t‖ₑ :=
          lintegral_tsum fun n ↦ (hu_meas n).eNorm
        _ < ⊤ := h_sum_ne_top.lt_top
  refine ⟨?_, ?_⟩
  · rwa [← htsum_eq]
  · rw [← htsum_eq, MeasureTheory.integral_tsum hu_meas h_sum_ne_top, shiftedHypergeomSeries_apply]
    exact tsum_congr fun n ↦ (hu_integral n).symm

/-- Base measure $\mathrm{d}\nu_x(t) = H_x(t)\,\mathrm{d}t$ on $\mathbb{R}$ associated to the
Laplace kernel $H_x(t) = g_0(t) \exp(x e^{-t})$. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedHypergeomLaplaceMeasure (g₀ : ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (shiftedHypergeomLaplaceDensity g₀ x t))

/-- Unfolding identity for `shiftedHypergeomLaplaceMeasure`. -/
theorem shiftedHypergeomLaplaceMeasure_def (g₀ : ℝ → ℝ) (x : ℝ) :
    shiftedHypergeomLaplaceMeasure g₀ x =
      volume.withDensity (fun t ↦ ENNReal.ofReal (shiftedHypergeomLaplaceDensity g₀ x t)) := by
  unfold shiftedHypergeomLaplaceMeasure; rfl

/-- Evaluation simp lemma for `shiftedHypergeomLaplaceMeasure`. -/
@[simp, grind =]
theorem shiftedHypergeomLaplaceMeasure_apply (g₀ : ℝ → ℝ) (x : ℝ) :
    shiftedHypergeomLaplaceMeasure g₀ x =
      volume.withDensity (fun t ↦ ENNReal.ofReal (shiftedHypergeomLaplaceDensity g₀ x t)) :=
  shiftedHypergeomLaplaceMeasure_def g₀ x

private theorem integrable_and_integral_shiftedHypergeomLaplaceMeasure {p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx : 0 ≤ x)
    (hsum : ∀ μ > 0,
      Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))))
    {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t ↦ Real.exp (-μ * t)) (shiftedHypergeomLaplaceMeasure g₀ x) ∧
      shiftedHypergeomSeries p q a b μ x =
        ∫ t : ℝ, Real.exp (-μ * t) ∂(shiftedHypergeomLaplaceMeasure g₀ x) := by
  obtain ⟨hint, hrep⟩ :=
    shiftedHypergeomSeries_eq_laplace hg₀_meas hg₀_nn hg₀_int hg₀_rep hx hsum hμ
  have hH_meas : Measurable (shiftedHypergeomLaplaceDensity g₀ x) :=
    measurable_shiftedHypergeomLaplaceDensity hg₀_meas x
  have hH_nn : ∀ t, 0 ≤ shiftedHypergeomLaplaceDensity g₀ x t :=
    shiftedHypergeomLaplaceDensity_nonneg hg₀_nn x
  have hcongr : (fun t : ℝ ↦
      (ENNReal.ofReal (shiftedHypergeomLaplaceDensity g₀ x t)).toReal • Real.exp (-μ * t)) =
      fun t : ℝ ↦ Real.exp (-μ * t) * shiftedHypergeomLaplaceDensity g₀ x t := by
    ext t
    rw [ENNReal.toReal_ofReal (hH_nn t), smul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [shiftedHypergeomLaplaceMeasure_apply,
      integrable_withDensity_iff hH_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hint.congr (ae_of_all _ fun t ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hH_nn t)])
  · rw [shiftedHypergeomLaplaceMeasure_apply,
      integral_withDensity_eq_integral_toReal_smul hH_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      hcongr, hrep]

/-- Log-convexity of $\mu \mapsto f(\mu; x)$ on $(0, \infty)$ under Proposition 3.7. -/
theorem convexOn_log_shiftedHypergeomSeries_of_laplace {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx : 0 ≤ x)
    (hsum : ∀ μ > 0,
      Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))))
    (hpos : ∀ μ > 0, 0 < shiftedHypergeomSeries p q a b μ x) :
    ConvexOn ℝ (Set.Ioi 0) (fun μ ↦ Real.log (shiftedHypergeomSeries p q a b μ x)) := by
  have hν : ∀ μ ∈ Set.Ioi (0 : ℝ),
      Integrable (fun t ↦ Real.exp (-μ * t)) (shiftedHypergeomLaplaceMeasure g₀ x) ∧
        0 < ∫ t : ℝ, Real.exp (-μ * t) ∂(shiftedHypergeomLaplaceMeasure g₀ x) := by
    intro μ hμ
    obtain ⟨hint, hrep⟩ :=
      integrable_and_integral_shiftedHypergeomLaplaceMeasure
        hg₀_meas hg₀_nn hg₀_int hg₀_rep hx hsum hμ
    exact ⟨hint, hrep ▸ hpos μ hμ⟩
  refine (convexOn_log_laplaceTransform isOpen_Ioi (convex_Ioi 0) hν).congr fun μ hμ ↦ ?_
  obtain ⟨_, hrep⟩ :=
    integrable_and_integral_shiftedHypergeomLaplaceMeasure
      hg₀_meas hg₀_nn hg₀_int hg₀_rep hx hsum hμ
  dsimp only
  rw [hrep]

/-- Second log-derivative variance identity for $f(\mu; x)$ under Proposition 3.7:
$\partial_\mu^2 \log f(\mu; x) = \mathrm{Var}_{P_{\mu, x}}(\mathrm{id}) \ge 0$, where
$P_{\mu, x}$ is the exponentially tilted law with density proportional to
$e^{-\mu t} H_x(t)$. -/
theorem deriv_deriv_log_shiftedHypergeomSeries_eq_variance {p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx : 0 ≤ x)
    (hsum : ∀ μ > 0,
      Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))))
    (hpos : ∀ μ > 0, 0 < shiftedHypergeomSeries p q a b μ x) {μ : ℝ} (hμ : 0 < μ) :
    deriv (deriv (fun r ↦ Real.log (shiftedHypergeomSeries p q a b r x))) μ =
      Var[id; oneParamLaw (shiftedHypergeomLaplaceMeasure g₀ x) Set.univ
        (fun r t ↦ Real.exp (-r * t)) μ] := by
  have hν : ∀ r ∈ Set.Ioi (0 : ℝ),
      Integrable (fun t ↦ Real.exp (-r * t)) (shiftedHypergeomLaplaceMeasure g₀ x) ∧
        0 < ∫ t : ℝ, Real.exp (-r * t) ∂(shiftedHypergeomLaplaceMeasure g₀ x) := by
    intro r hr
    obtain ⟨hint, hrep⟩ :=
      integrable_and_integral_shiftedHypergeomLaplaceMeasure
        hg₀_meas hg₀_nn hg₀_int hg₀_rep hx hsum hr
    exact ⟨hint, hrep ▸ hpos r hr⟩
  have hvar := deriv_deriv_log_laplaceTransform_eq_variance isOpen_Ioi hν hμ
  have hev : deriv (fun r ↦ Real.log (shiftedHypergeomSeries p q a b r x)) =ᶠ[𝓝 μ]
      deriv (fun r ↦ Real.log
        (∫ t : ℝ, Real.exp (-r * t) ∂(shiftedHypergeomLaplaceMeasure g₀ x))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hμ] with r hr
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    obtain ⟨_, hrep⟩ :=
      integrable_and_integral_shiftedHypergeomLaplaceMeasure
        hg₀_meas hg₀_nn hg₀_int hg₀_rep hx hsum hs
    rw [hrep]
  rw [hev.deriv_eq, hvar]

/-- Proposition 3.7: if
$\Gamma(\mathbf{a} + \mu) / \Gamma(\mathbf{b} + \mu) = \int_{\mathbb{R}} e^{-\mu t} g_0(t)\,
\mathrm{d}t$ with $g_0 \ge 0$ for all $\mu > 0$, then for every $x \ge 0$ in the convergence
domain where $f(\cdot; x) > 0$ on $(0, \infty)$, the Turán inequality
$\Delta_f(\mu; \alpha, \beta; x) \le 0$ holds for all $\mu > 0$ and $\alpha, \beta \ge 0$. -/
theorem shiftedHypergeomTuran_nonpos_of_laplace {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx : 0 ≤ x)
    (hsum : ∀ μ > 0,
      Summable (fun n : ℕ ↦ shiftedGammaRatio p q a b (μ + n) * (x ^ n / (n.factorial : ℝ))))
    (hpos : ∀ μ > 0, 0 < shiftedHypergeomSeries p q a b μ x)
    {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran p q a b μ α β x ≤ 0 :=
  shiftedHypergeomTuran_nonpos_of_convexOn_log
    (convexOn_log_shiftedHypergeomSeries_of_laplace
      hg₀_meas hg₀_nn hg₀_int hg₀_rep hx hsum hpos)
    hpos hμ hα hβ

/-- Parameter-positive specialization of Proposition 3.7:
when $a_i > 0$, $b_j > 0$, and $x \ge 0$ satisfies $x = 0$, $p \le q$, or $p = q + 1$ with
$|x| < 1$, both summability and strict positivity of $f(\mu; x)$ hold automatically. -/
theorem shiftedHypergeomTuran_nonpos_of_laplace_of_pos {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1))
    {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran p q a b μ α β x ≤ 0 :=
  shiftedHypergeomTuran_nonpos_of_laplace hg₀_meas hg₀_nn hg₀_int hg₀_rep hx0
    (fun _ hr ↦ summable_shiftedHypergeomSeries_of_converges a (fun j ↦ add_pos (hb j) hr) hx)
    (fun _ hr ↦ shiftedHypergeomSeries_pos (fun i ↦ add_pos (ha i) hr)
      (fun j ↦ add_pos (hb j) hr) hx0 hx)
    hμ hα hβ

/-! ### 3. Balanced ($p = q$) Mellin-Density and Unbalanced ($p > q$) Convolution Corollaries -/

/-- Laplace density on $\mathbb{R}$ (supported on $(0, \infty)$) induced by a Mellin density
$\rho$ on $(0, 1)$ via the change of variables $s = e^{-t}$ ($\mathrm{d}s = -e^{-t}\,
\mathrm{d}t$, cancelling $s^{-1} = e^t$):
$g_0(t) = \rho(e^{-t}) \mathbf{1}_{(0, \infty)}(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def mellinToLaplaceDensity (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then ρ (Real.exp (-t)) else 0

/-- Unfolding identity for `mellinToLaplaceDensity`. -/
theorem mellinToLaplaceDensity_def (ρ : ℝ → ℝ) (t : ℝ) :
    mellinToLaplaceDensity ρ t =
      if 0 < t then ρ (Real.exp (-t)) else 0 := by
  unfold mellinToLaplaceDensity; rfl

/-- Evaluation simp lemma for `mellinToLaplaceDensity`. -/
@[simp, grind =]
theorem mellinToLaplaceDensity_apply (ρ : ℝ → ℝ) (t : ℝ) :
    mellinToLaplaceDensity ρ t =
      if 0 < t then ρ (Real.exp (-t)) else 0 :=
  mellinToLaplaceDensity_def ρ t

/-- Nonnegativity of `mellinToLaplaceDensity ρ` whenever $\rho(s) \ge 0$ on $(0, 1)$. -/
theorem mellinToLaplaceDensity_nonneg {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ s)
    (t : ℝ) : 0 ≤ mellinToLaplaceDensity ρ t := by
  rw [mellinToLaplaceDensity_apply]
  split_ifs with ht
  · refine hρ _ ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    linarith
  · exact le_rfl

private theorem measurable_mellinToLaplaceDensity {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    Measurable (mellinToLaplaceDensity ρ) := by
  unfold mellinToLaplaceDensity
  exact Measurable.ite measurableSet_Ioi
    (hρ.comp (Real.measurable_exp.comp measurable_neg)) measurable_const

private theorem image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext s
  simp only [mem_image, mem_Ioi, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  · rintro ⟨hs0, hs1⟩
    refine ⟨-Real.log s, neg_pos.mpr (Real.log_neg hs0 hs1), ?_⟩
    rw [neg_neg, Real.exp_log hs0]

private theorem exp_neg_deriv_mul_mellin_eq (ρ : ℝ → ℝ) (μ t : ℝ) :
    |-Real.exp (-t)| * ((Real.exp (-t)) ^ (μ - 1) * ρ (Real.exp (-t))) =
      Real.exp (-μ * t) * ρ (Real.exp (-t)) := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  congr 1; congr 1; ring

/-- Mellin-to-Laplace change-of-variables bridge via $s = e^{-t}$:
$\int_{\mathbb{R}} e^{-\mu t} g_0(t)\,\mathrm{d}t = \int_0^1 s^{\mu - 1} \rho(s)\,\mathrm{d}s$. -/
theorem integrable_and_integral_exp_mul_mellinToLaplaceDensity (ρ : ℝ → ℝ) (μ : ℝ)
    (hρ_int : IntegrableOn (fun s ↦ s ^ (μ - 1) * ρ s) (Set.Ioo (0 : ℝ) 1)) :
    Integrable (fun t ↦ Real.exp (-μ * t) * mellinToLaplaceDensity ρ t) ∧
      (∫ t : ℝ, Real.exp (-μ * t) * mellinToLaplaceDensity ρ t) =
        ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (μ - 1) * ρ s := by
  have hf' : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Set.Ioi 0) t := by
    intro t _
    convert ((hasDerivAt_id' t).fun_neg.exp).hasDerivWithinAt using 1; ring
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) :=
    (Real.exp_injective.comp neg_injective).injOn
  have hρ_img : IntegrableOn (fun s ↦ s ^ (μ - 1) * ρ s)
      ((fun u : ℝ ↦ Real.exp (-u)) '' Set.Ioi 0) := by
    rwa [image_exp_neg_Ioi]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj] at hρ_img
  have h_ioi : IntegrableOn (fun t ↦ Real.exp (-μ * t) * ρ (Real.exp (-t))) (Set.Ioi 0) :=
    hρ_img.congr_fun (fun t _ ↦ by
      simp only [smul_eq_mul]; exact exp_neg_deriv_mul_mellin_eq ρ μ t) measurableSet_Ioi
  have h_ind : (fun t : ℝ ↦ Real.exp (-μ * t) * mellinToLaplaceDensity ρ t) =
      (Set.Ioi 0).indicator (fun t ↦ Real.exp (-μ * t) * ρ (Real.exp (-t))) := by
    ext t
    rw [mellinToLaplaceDensity_apply, Set.indicator_apply]
    by_cases ht : 0 < t <;> simp [ht]
  refine ⟨?_, ?_⟩
  · rw [h_ind, integrable_indicator_iff measurableSet_Ioi]
    exact h_ioi
  · rw [h_ind, integral_indicator measurableSet_Ioi, ← image_exp_neg_Ioi,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul]
    exact (exp_neg_deriv_mul_mellin_eq ρ μ t).symm

/-- Balanced ($p = q$) Mellin-density corollary (§3.5, line 1055): if
$\Gamma(\mathbf{a} + \mu) / \Gamma(\mathbf{b} + \mu) = \int_0^1 s^{\mu - 1} \rho(s)\,\mathrm{d}s$
with $\rho \ge 0$ on $(0, 1)$ for all $\mu > 0$, then for every $x \ge 0$ where
$f(\cdot; x) > 0$ on $(0, \infty)$, $\mu \mapsto \log f(\mu; x)$ is convex on $(0, \infty)$ and
$\Delta_f(\mu; \alpha, \beta; x) \le 0$ for all $\mu > 0$ and $\alpha, \beta \ge 0$. -/
theorem convexOn_log_shiftedHypergeomSeries_of_mellinDensity {q : ℕ} {a b : Fin q → ℝ}
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ s)
    (hρ_int : ∀ μ : ℝ, 0 < μ → IntegrableOn (fun s ↦ s ^ (μ - 1) * ρ s) (Set.Ioo (0 : ℝ) 1))
    (hρ_rep : ∀ μ : ℝ, 0 < μ →
      shiftedGammaRatio q q a b μ = ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (μ - 1) * ρ s)
    (hb_pos : ∀ j, 0 < b j) {x : ℝ} (hx : 0 ≤ x)
    (hpos : ∀ μ : ℝ, 0 < μ → 0 < shiftedHypergeomSeries q q a b μ x) :
    ConvexOn ℝ (Set.Ioi 0) (fun μ ↦ Real.log (shiftedHypergeomSeries q q a b μ x)) :=
  convexOn_log_shiftedHypergeomSeries_of_laplace
    (measurable_mellinToLaplaceDensity hρ_meas)
    (mellinToLaplaceDensity_nonneg hρ_nn)
    (fun μ hμ ↦ (integrable_and_integral_exp_mul_mellinToLaplaceDensity ρ μ (hρ_int μ hμ)).1)
    (fun μ hμ ↦ (hρ_rep μ hμ).trans
      (integrable_and_integral_exp_mul_mellinToLaplaceDensity ρ μ (hρ_int μ hμ)).2.symm)
    hx
    (fun _ hμ ↦ summable_shiftedHypergeomSeries_of_le le_rfl a (fun j ↦ add_pos (hb_pos j) hμ) x)
    hpos

/-- Balanced ($p = q$) Turán inequality corollary for a nonnegative Mellin density $\rho$ on
$(0, 1)$, valid for all $x \ge 0$ (and in particular all $x \in [0, 1)$) when $a_i, b_j > 0$. -/
theorem shiftedHypergeomTuran_nonpos_of_mellinDensity {q : ℕ} {a b : Fin q → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j)
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ρ s)
    (hρ_int : ∀ μ : ℝ, 0 < μ → IntegrableOn (fun s ↦ s ^ (μ - 1) * ρ s) (Set.Ioo (0 : ℝ) 1))
    (hρ_rep : ∀ μ : ℝ, 0 < μ →
      shiftedGammaRatio q q a b μ = ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (μ - 1) * ρ s)
    {x : ℝ} (hx : 0 ≤ x) {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran q q a b μ α β x ≤ 0 :=
  shiftedHypergeomTuran_nonpos_of_convexOn_log
    (convexOn_log_shiftedHypergeomSeries_of_mellinDensity hρ_meas hρ_nn hρ_int hρ_rep hb_pos hx
      (fun _ hr ↦ shiftedHypergeomSeries_pos (fun i ↦ add_pos (ha_pos i) hr)
        (fun j ↦ add_pos (hb_pos j) hr) hx (Or.inr (Or.inl le_rfl))))
    (fun _ hr ↦ shiftedHypergeomSeries_pos (fun i ↦ add_pos (ha_pos i) hr)
      (fun j ↦ add_pos (hb_pos j) hr) hx (Or.inr (Or.inl le_rfl)))
    hμ hα hβ

/-- Additive convolution on $\mathbb{R}$: $(g_1 *_+ g_2)(t) = \int_{\mathbb{R}} g_1(u) g_2(t - u)\,
\mathrm{d}u$. -/
@[nolint defsWithUnderscore]
noncomputable def additiveConv (g₁ g₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, g₁ u * g₂ (t - u)

/-- Unfolding identity for `additiveConv`. -/
theorem additiveConv_def (g₁ g₂ : ℝ → ℝ) (t : ℝ) :
    additiveConv g₁ g₂ t = ∫ u : ℝ, g₁ u * g₂ (t - u) := by
  unfold additiveConv; rfl

/-- Evaluation simp lemma for `additiveConv`. -/
@[simp, grind =]
theorem additiveConv_apply (g₁ g₂ : ℝ → ℝ) (t : ℝ) :
    additiveConv g₁ g₂ t = ∫ u : ℝ, g₁ u * g₂ (t - u) :=
  additiveConv_def g₁ g₂ t

/-- Nonnegativity of `additiveConv g₁ g₂` when $g_1 \ge 0$ and $g_2 \ge 0$. -/
theorem additiveConv_nonneg {g₁ g₂ : ℝ → ℝ} (hg₁ : ∀ t, 0 ≤ g₁ t) (hg₂ : ∀ t, 0 ≤ g₂ t)
    (t : ℝ) : 0 ≤ additiveConv g₁ g₂ t :=
  integral_nonneg fun u ↦ mul_nonneg (hg₁ u) (hg₂ (t - u))

/-- Measurability of `additiveConv g₁ g₂` when $g_1$ and $g_2$ are measurable. -/
theorem measurable_additiveConv {g₁ g₂ : ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (additiveConv g₁ g₂) := by
  unfold additiveConv
  have hm : Measurable fun p : ℝ × ℝ ↦ g₁ p.2 * g₂ (p.1 - p.2) :=
    (hg₁.comp measurable_snd).mul (hg₂.comp (measurable_fst.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Product preservation of positive Laplace representations under additive convolution (§3.5,
line 1057): if $F_1(\mu) = \int_{\mathbb{R}} e^{-\mu t} g_1(t)\,\mathrm{d}t$ and
$F_2(\mu) = \int_{\mathbb{R}} e^{-\mu t} g_2(t)\,\mathrm{d}t$ with $g_1, g_2 \ge 0$, then
$F_1(\mu) F_2(\mu) = \int_{\mathbb{R}} e^{-\mu t} (g_1 *_+ g_2)(t)\,\mathrm{d}t$. -/
theorem integrable_and_integral_exp_mul_additiveConv {F₁ F₂ g₁ g₂ : ℝ → ℝ}
    (hg₁_meas : Measurable g₁) (hg₁_nn : ∀ t, 0 ≤ g₁ t)
    (hg₁_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₁ t))
    (hg₁_rep : ∀ μ > 0, F₁ μ = ∫ t : ℝ, Real.exp (-μ * t) * g₁ t)
    (hg₂_meas : Measurable g₂) (hg₂_nn : ∀ t, 0 ≤ g₂ t)
    (hg₂_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₂ t))
    (hg₂_rep : ∀ μ > 0, F₂ μ = ∫ t : ℝ, Real.exp (-μ * t) * g₂ t)
    {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t ↦ Real.exp (-μ * t) * additiveConv g₁ g₂ t) ∧
      F₁ μ * F₂ μ = ∫ t : ℝ, Real.exp (-μ * t) * additiveConv g₁ g₂ t := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-μ * p.1) * (g₁ p.2 * g₂ (p.1 - p.2))
  have hΦ_meas : Measurable Φ :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      ((hg₁_meas.comp measurable_snd).mul (hg₂_meas.comp (measurable_fst.sub measurable_snd)))
  have hΦ_nn : ∀ p : ℝ × ℝ, 0 ≤ Φ p := fun p ↦
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hg₁_nn p.2) (hg₂_nn (p.1 - p.2)))
  have h_inner_u : ∀ u : ℝ,
      Integrable (fun t : ℝ ↦ Φ (t, u)) ∧
        (∫ t : ℝ, Φ (t, u)) = (Real.exp (-μ * u) * g₁ u) * F₂ μ := by
    intro u
    have hcongr : (fun t : ℝ ↦ Φ (t, u)) =
        fun t : ℝ ↦ (Real.exp (-μ * u) * g₁ u) * (Real.exp (-μ * (t - u)) * g₂ (t - u)) := by
      ext t
      dsimp only [Φ]
      have hexp : Real.exp (-μ * t) = Real.exp (-μ * u) * Real.exp (-μ * (t - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hcongr]
    refine ⟨((hg₂_int μ hμ).comp_sub_right u).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self (fun v ↦ Real.exp (-μ * v) * g₂ v) u,
      ← hg₂_rep μ hμ]
  have h_lint_top : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Φ p) ≠ ⊤ := by
    rw [Measure.volume_eq_prod,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Φ p))
        (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable]
    have h_inner_lint : ∀ u : ℝ,
        ∫⁻ t : ℝ, ENNReal.ofReal (Φ (t, u)) =
          ENNReal.ofReal ((Real.exp (-μ * u) * g₁ u) * F₂ μ) := by
      intro u
      rw [← ofReal_integral_eq_lintegral_ofReal (h_inner_u u).1 (ae_of_all _ fun t ↦ hΦ_nn (t, u)),
        (h_inner_u u).2]
    simp_rw [h_inner_lint]
    have hF₂_nn : 0 ≤ F₂ μ := by
      rw [hg₂_rep μ hμ]
      exact integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hg₂_nn t)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hg₁_int μ hμ).mul_const (F₂ μ))
      (ae_of_all _ fun u ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (hg₁_nn u)) hF₂_nn)]
    exact ENNReal.ofReal_ne_top
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hΦ_nn _)]
    exact h_lint_top.lt_top
  have h_proj_int : Integrable (fun t : ℝ ↦ ∫ u : ℝ, Φ (t, u)) := hΦ_int.integral_prod_left
  have h_proj_eq : (fun t : ℝ ↦ ∫ u : ℝ, Φ (t, u)) =
      fun t : ℝ ↦ Real.exp (-μ * t) * additiveConv g₁ g₂ t := by
    ext t; dsimp only [Φ]; rw [integral_const_mul, additiveConv_apply]
  rw [h_proj_eq] at h_proj_int
  refine ⟨h_proj_int, ?_⟩
  rw [← h_proj_eq, integral_integral_swap hΦ_int]
  simp_rw [(h_inner_u _).2]
  rw [integral_mul_const, ← hg₁_rep μ hμ]

/-- Positive Laplace representing density on $\mathbb{R}$ for $\mu \mapsto \Gamma(a + \mu)$:
$g_{\Gamma, a}(t) = e^{-a t} \exp(-e^{-t})$, obtained via $s = e^{-t}$. -/
@[nolint defsWithUnderscore]
noncomputable def gammaLaplaceDensity (a_last t : ℝ) : ℝ :=
  Real.exp (-a_last * t) * Real.exp (-Real.exp (-t))

/-- Unfolding identity for `gammaLaplaceDensity`. -/
theorem gammaLaplaceDensity_def (a_last t : ℝ) :
    gammaLaplaceDensity a_last t = Real.exp (-a_last * t) * Real.exp (-Real.exp (-t)) := by
  unfold gammaLaplaceDensity; rfl

/-- Evaluation simp lemma for `gammaLaplaceDensity`. -/
@[simp, grind =]
theorem gammaLaplaceDensity_apply (a_last t : ℝ) :
    gammaLaplaceDensity a_last t = Real.exp (-a_last * t) * Real.exp (-Real.exp (-t)) :=
  gammaLaplaceDensity_def a_last t

/-- Nonnegativity of `gammaLaplaceDensity`. -/
theorem gammaLaplaceDensity_nonneg (a_last t : ℝ) : 0 ≤ gammaLaplaceDensity a_last t :=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- Measurability of `gammaLaplaceDensity`. -/
theorem measurable_gammaLaplaceDensity (a_last : ℝ) : Measurable (gammaLaplaceDensity a_last) := by
  unfold gammaLaplaceDensity
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
    (Real.measurable_exp.comp (Real.measurable_exp.comp measurable_neg).neg)

private theorem image_exp_neg_univ :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.univ = Set.Ioi 0 := by
  ext s
  simp only [mem_image, mem_univ, true_and, mem_Ioi]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ Real.exp_pos _,
    fun hs ↦ ⟨-Real.log s, by rw [neg_neg, Real.exp_log hs]⟩⟩

private theorem exp_neg_deriv_mul_gamma_eq (a_last μ t : ℝ) :
    |-Real.exp (-t)| * ((Real.exp (-t)) ^ (a_last + μ - 1) * Real.exp (-Real.exp (-t))) =
      Real.exp (-μ * t) * gammaLaplaceDensity a_last t := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), gammaLaplaceDensity_apply, ← Real.exp_mul]
  have h1 : Real.exp (-t) * (Real.exp (-t * (a_last + μ - 1)) * Real.exp (-Real.exp (-t))) =
      Real.exp (-t + -t * (a_last + μ - 1) + -Real.exp (-t)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have h2 : Real.exp (-μ * t) * (Real.exp (-a_last * t) * Real.exp (-Real.exp (-t))) =
      Real.exp (-μ * t + -a_last * t + -Real.exp (-t)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [h1, h2]
  congr 1; ring

/-- Laplace transform representation $\Gamma(a + \mu) = \int_{\mathbb{R}} e^{-\mu t}
e^{-a t} \exp(-e^{-t})\,\mathrm{d}t$ for $a + \mu > 0$. -/
theorem integrable_and_integral_exp_mul_gammaLaplaceDensity {a_last μ : ℝ} (h : 0 < a_last + μ) :
    Integrable (fun t : ℝ ↦ Real.exp (-μ * t) * gammaLaplaceDensity a_last t) ∧
      Real.Gamma (a_last + μ) = ∫ t : ℝ, Real.exp (-μ * t) * gammaLaplaceDensity a_last t := by
  have hf' : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) Set.univ t := by
    intro t _
    convert ((hasDerivAt_id' t).fun_neg.exp).hasDerivWithinAt using 1; ring
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (-u)) Set.univ :=
    (Real.exp_injective.comp neg_injective).injOn
  have hΓ_img : IntegrableOn (fun s : ℝ ↦ s ^ (a_last + μ - 1) * Real.exp (-s))
      ((fun u : ℝ ↦ Real.exp (-u)) '' Set.univ) := by
    rw [image_exp_neg_univ]
    exact (Real.GammaIntegral_convergent h).congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hf' hinj,
    integrableOn_univ] at hΓ_img
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-μ * t) * gammaLaplaceDensity a_last t) :=
    hΓ_img.congr (ae_of_all _ fun t ↦ by
      simp only [smul_eq_mul]; exact exp_neg_deriv_mul_gamma_eq a_last μ t)
  refine ⟨hint, ?_⟩
  rw [Real.Gamma_eq_integral h, ← image_exp_neg_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hf' hinj, Measure.restrict_univ]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul]
  rw [mul_comm (Real.exp (-Real.exp (-t))), exp_neg_deriv_mul_gamma_eq, mul_comm]

/-- Single-step unbalanced ($p = q + 1$) Laplace representation via additive convolution:
if $\Gamma(\mathbf{a} + \mu) / \Gamma(\mathbf{b} + \mu)$ has Laplace density $g_0 \ge 0$ on
$(0, \infty)$ and $a_{\mathrm{last}} > 0$, then
$\Gamma(\mathrm{snoc}(\mathbf{a}, a_{\mathrm{last}}) + \mu) / \Gamma(\mathbf{b} + \mu)$ has
nonnegative measurable Laplace density $g_0 *_+ g_{\Gamma, a_{\mathrm{last}}}$. -/
theorem shiftedGammaRatio_snoc_eq_laplace_additiveConv {q : ℕ} {a b : Fin q → ℝ}
    {a_last : ℝ} (ha_last : 0 < a_last)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio q q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t ↦ Real.exp (-μ * t) * additiveConv g₀ (gammaLaplaceDensity a_last) t) ∧
      shiftedGammaRatio (q + 1) q (Fin.snoc a a_last) b μ =
        ∫ t : ℝ, Real.exp (-μ * t) * additiveConv g₀ (gammaLaplaceDensity a_last) t := by
  have hprod : shiftedGammaRatio (q + 1) q (Fin.snoc a a_last) b μ =
      shiftedGammaRatio q q a b μ * Real.Gamma (a_last + μ) := by
    rw [shiftedGammaRatio_apply, shiftedGammaRatio_apply]
    have hnum : (∏ i : Fin (q + 1), Real.Gamma ((Fin.snoc a a_last : Fin (q + 1) → ℝ) i + μ)) =
        (∏ i : Fin q, Real.Gamma (a i + μ)) * Real.Gamma (a_last + μ) := by
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hnum]; ring
  obtain ⟨hint, hrep⟩ := integrable_and_integral_exp_mul_additiveConv
    hg₀_meas hg₀_nn hg₀_int hg₀_rep
    (measurable_gammaLaplaceDensity a_last) (gammaLaplaceDensity_nonneg a_last)
    (fun _ hr ↦ (integrable_and_integral_exp_mul_gammaLaplaceDensity (by linarith)).1)
    (fun _ hr ↦ (integrable_and_integral_exp_mul_gammaLaplaceDensity (by linarith)).2)
    hμ
  exact ⟨hint, hprod.trans hrep⟩

/-- Unbalanced ($p = q + 1$) Turán inequality corollary for `Fin.snoc a a_last` and
$x \in [0, 1)$ when $a_i, a_{\mathrm{last}}, b_j > 0$. -/
theorem shiftedHypergeomTuran_snoc_nonpos_of_laplace {q : ℕ} {a b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) {a_last : ℝ} (ha_last : 0 < a_last) (hb : ∀ j, 0 < b j)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, shiftedGammaRatio q q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran (q + 1) q (Fin.snoc a a_last) b μ α β x ≤ 0 := by
  have hsnoc_pos : ∀ i : Fin (q + 1), 0 < (Fin.snoc a a_last : Fin (q + 1) → ℝ) i := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using ha_last
    · intro j; simpa using ha j
  exact shiftedHypergeomTuran_nonpos_of_laplace_of_pos hsnoc_pos hb
    (measurable_additiveConv hg₀_meas (measurable_gammaLaplaceDensity a_last))
    (additiveConv_nonneg hg₀_nn (gammaLaplaceDensity_nonneg a_last))
    (fun _ hr ↦ (shiftedGammaRatio_snoc_eq_laplace_additiveConv
      ha_last hg₀_meas hg₀_nn hg₀_int hg₀_rep hr).1)
    (fun _ hr ↦ (shiftedGammaRatio_snoc_eq_laplace_additiveConv
      ha_last hg₀_meas hg₀_nn hg₀_int hg₀_rep hr).2)
    hx0 (Or.inr (Or.inr ⟨rfl, abs_lt.mpr ⟨by linarith, hx1⟩⟩)) hμ hα hβ

private theorem exists_laplace_mul_prod_gamma {p : ℕ} (a : Fin p → ℝ) {F₀ g₀ : ℝ → ℝ}
    (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0, F₀ μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    (S : Finset (Fin p)) (hS : ∀ i ∈ S, 0 < a i) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g t)) ∧
      (∀ μ > 0, F₀ μ * (∏ i ∈ S, Real.Gamma (a i + μ)) = ∫ t : ℝ, Real.exp (-μ * t) * g t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨g₀, hg₀_meas, hg₀_nn, hg₀_int, fun μ hμ ↦ by simpa using hg₀_rep μ hμ⟩
  | @insert i S hiS ih =>
    obtain ⟨g', hg'_meas, hg'_nn, hg'_int, hg'_rep⟩ :=
      ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    have hai : 0 < a i := hS i (Finset.mem_insert_self i S)
    refine ⟨additiveConv g' (gammaLaplaceDensity (a i)),
      measurable_additiveConv hg'_meas (measurable_gammaLaplaceDensity (a i)),
      additiveConv_nonneg hg'_nn (gammaLaplaceDensity_nonneg (a i)), ?_, ?_⟩
    · intro μ hμ
      exact (integrable_and_integral_exp_mul_additiveConv hg'_meas hg'_nn hg'_int hg'_rep
        (measurable_gammaLaplaceDensity (a i)) (gammaLaplaceDensity_nonneg (a i))
        (fun _ hr ↦ (integrable_and_integral_exp_mul_gammaLaplaceDensity (by linarith)).1)
        (fun _ hr ↦ (integrable_and_integral_exp_mul_gammaLaplaceDensity (by linarith)).2)
        hμ).1
    · intro μ hμ
      rw [Finset.prod_insert hiS, mul_comm (Real.Gamma (a i + μ)), ← mul_assoc]
      exact (integrable_and_integral_exp_mul_additiveConv hg'_meas hg'_nn hg'_int hg'_rep
        (measurable_gammaLaplaceDensity (a i)) (gammaLaplaceDensity_nonneg (a i))
        (fun _ hr ↦ (integrable_and_integral_exp_mul_gammaLaplaceDensity (by linarith)).1)
        (fun _ hr ↦ (integrable_and_integral_exp_mul_gammaLaplaceDensity (by linarith)).2)
        hμ).2

/-- General unbalanced ($p \ge q$) Laplace representation corollary (§3.5, line 1057): if a
$q$-subvector $\mathbf{a}' = \mathbf{a} \circ e$ ($e : \mathrm{Fin}\,q \hookrightarrow
\mathrm{Fin}\,p$) gives a nonnegative Laplace representation of
$\Gamma(\mathbf{a}' + \mu) / \Gamma(\mathbf{b} + \mu)$ on $(0, \infty)$ and the remaining upper
parameters $a_i$ ($i \notin \mathrm{range}(e)$) are positive, then
$\Gamma(\mathbf{a} + \mu) / \Gamma(\mathbf{b} + \mu)$ admits a nonnegative measurable Laplace
representing density on $\mathbb{R}$. -/
theorem exists_laplace_shiftedGammaRatio_of_subvector {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (e : Fin q ↪ Fin p) (hrem : ∀ i : Fin p, i ∉ Set.range e → 0 < a i)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0,
      shiftedGammaRatio q q (a ∘ e) b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g t)) ∧
      (∀ μ > 0, shiftedGammaRatio p q a b μ = ∫ t : ℝ, Real.exp (-μ * t) * g t) := by
  classical
  let S : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ i ∉ Set.range e)
  obtain ⟨g, hg_meas, hg_nn, hg_int, hg_rep⟩ :=
    exists_laplace_mul_prod_gamma a hg₀_meas hg₀_nn hg₀_int hg₀_rep S
      (fun i hi ↦ hrem i (Finset.mem_filter.mp hi).2)
  refine ⟨g, hg_meas, hg_nn, hg_int, fun μ hμ ↦ ?_⟩
  have hpart : (∏ i : Fin p, Real.Gamma (a i + μ)) =
      (∏ j : Fin q, Real.Gamma (a (e j) + μ)) * (∏ i ∈ S, Real.Gamma (a i + μ)) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (Finset.univ : Finset (Fin p)) (fun i : Fin p ↦ i ∈ Set.range e)
      (fun i : Fin p ↦ Real.Gamma (a i + μ))
    have hrange : (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i ∈ Set.range e),
        Real.Gamma (a i + μ)) = ∏ j : Fin q, Real.Gamma (a (e j) + μ) := by
      have heq : Finset.univ.filter (fun i : Fin p ↦ i ∈ Set.range e) = Finset.univ.map e := by
        ext i; simp
      rw [heq, Finset.prod_map]
    rw [← hsplit, hrange]
  have hratio : shiftedGammaRatio p q a b μ =
      shiftedGammaRatio q q (a ∘ e) b μ * (∏ i ∈ S, Real.Gamma (a i + μ)) := by
    rw [shiftedGammaRatio_apply, shiftedGammaRatio_apply, hpart]
    dsimp only [Function.comp_apply]
    ring
  rw [hratio]
  exact hg_rep μ hμ

/-- General unbalanced ($p \ge q$) Turán inequality corollary (§3.5, line 1057): if a
$q$-subvector $\mathbf{a}' = \mathbf{a} \circ e$ gives a nonnegative Laplace representation of
$\Gamma(\mathbf{a}' + \mu) / \Gamma(\mathbf{b} + \mu)$ on $(0, \infty)$ and $a_i, b_j > 0$, then
$\Delta_f(\mu; \alpha, \beta; x) \le 0$ for all $x \ge 0$ in the convergence domain, $\mu > 0$,
and $\alpha, \beta \ge 0$. -/
theorem shiftedHypergeomTuran_nonpos_of_subvector {p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (e : Fin q ↪ Fin p)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ t, 0 ≤ g₀ t)
    (hg₀_int : ∀ μ > 0, Integrable (fun t ↦ Real.exp (-μ * t) * g₀ t))
    (hg₀_rep : ∀ μ > 0,
      shiftedGammaRatio q q (a ∘ e) b μ = ∫ t : ℝ, Real.exp (-μ * t) * g₀ t)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x = 0 ∨ p ≤ q ∨ (p = q + 1 ∧ |x| < 1))
    {μ α β : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    shiftedHypergeomTuran p q a b μ α β x ≤ 0 := by
  obtain ⟨g, hg_meas, hg_nn, hg_int, hg_rep⟩ :=
    exists_laplace_shiftedGammaRatio_of_subvector e (fun i _ ↦ ha i)
      hg₀_meas hg₀_nn hg₀_int hg₀_rep
  exact shiftedHypergeomTuran_nonpos_of_laplace_of_pos ha hb
    hg_meas hg_nn hg_int hg_rep hx0 hx hμ hα hβ

end Papers.arxiv_2607_02511

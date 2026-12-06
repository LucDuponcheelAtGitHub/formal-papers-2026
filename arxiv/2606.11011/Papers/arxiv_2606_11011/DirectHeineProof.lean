module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.RogersFine
public import PaperLib.Analysis.QCalculus.RogersRamanujan
public import Papers.arxiv_2606_11011.GeneratingFunctions
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Interval-Restricted Weighted Partitions: Direct Heine--Rogers--Fine Proof of Theorem 1

Independent analytic and formal power series proof of Theorem 1 (Conjecture 1) from Section 4.2
of Andrews, El Bachraoui, Dhar, Goswami, and Li (`arXiv:2606.11011`), without using the bivariate
master identity.

Starting from the defining double series for $A(q) = \mathcal{A}(-1, q)$, the proof rewrites the
inner $j$-sum `directIk` as a ${}_2\phi_1$ series, applies Heine's third transformation, expands
$(1 + q^{2k + 2n})^{-1}$ geometrically and interchanges summations, evaluates the inner sum by the
$q$-binomial theorem, applies the Rogers--Fine identity, splits via partial fractions, and matches
the resulting alternating series with the false theta series $\sum_{s \ge 0} \chi(s) q^{T_s + 1}$,
under standard Lean axioms.

## Main declarations

* `directIk`, `directIk_def`, `direct_A_eq_sum_Ik`
* `directIk_eq_phi21`, `directIk_heine`
* `direct_A_eq_geom_swap`
* `direct_inner_sum_qBinomial`, `direct_A_before_rogersFine`
* `direct_A_after_rogersFine`
* `direct_thm_main1_analytic`, `direct_thm_main1_formal`

## Source correspondence

* Section 4.2 (Eqs. (4.4)--(4.9), Theorem 1, Conjecture 1 of arXiv:2606.11011):
  all declarations in this module.

-/

public section

namespace Papers.arxiv_2606_11011

open Finset

/-! ### Normed-field helpers -/

section DirectHeineAnalytic

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_pow_pos_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : m ≠ 0) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

private lemma one_sub_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : m ≠ 0) : 1 - q ^ m ≠ 0 := fun h ↦ by
  have hlt := norm_pow_pos_lt_one hq hm
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma one_add_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : m ≠ 0) : 1 + q ^ m ≠ 0 := fun h ↦ by
  have hlt := norm_pow_pos_lt_one hq hm
  have heq : q ^ m = -1 := eq_neg_of_add_eq_zero_right h
  rw [heq, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_neg_pow_mul_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) (j : ℕ) : -(q ^ m) * (q ^ 2) ^ j ≠ 1 := fun h ↦ by
  have hlt : ‖-(q ^ m) * (q ^ 2) ^ j‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) m)
      (pow_le_one₀ (norm_nonneg _) (norm_sq_lt_one hq).le)).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq hm)
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_pos_pow_mul_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) (j : ℕ) : q ^ m * (q ^ 2) ^ j ≠ 1 := fun h ↦ by
  have hlt : ‖q ^ m * (q ^ 2) ^ j‖ < 1 := by
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) m)
      (pow_le_one₀ (norm_nonneg _) (norm_sq_lt_one hq).le)).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq hm)
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_neg_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : m ≠ 0) (n : ℕ) : TauCeti.qPochhammer (-(q ^ m)) (q ^ 2) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun j _ ↦ qPochhammer_neg_pow_mul_ne_zero hq hm j

private lemma qPochhammer_pos_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : m ≠ 0) (n : ℕ) : TauCeti.qPochhammer (q ^ m) (q ^ 2) n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun j _ ↦ qPochhammer_pos_pow_mul_ne_zero hq hm j

/-! ### Inner series $I_{k+1}(q)$, double-sum decomposition, and Heine transformation -/

/-- The inner hypergeometric series
$I_{k+1}(q) = \sum_{j \ge 0} \frac{(q^{2k+3}; q^2)_j}{(-q^{2k+4}; q^2)_j} q^j$
over a normed field `𝕜` (indexing the paper's $k \ge 1$ by `k + 1` for `k : ℕ`). -/
@[nolint defsWithUnderscore]
noncomputable def directIk {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (k : ℕ) : 𝕜 :=
  ∑' j : ℕ, TauCeti.qPochhammer (q ^ (2 * k + 3)) (q ^ 2) j /
    TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) j * q ^ j

/-- Defining `tsum` expansion for `directIk`. -/
theorem directIk_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (k : ℕ) :
    directIk q k = ∑' j : ℕ, TauCeti.qPochhammer (q ^ (2 * k + 3)) (q ^ 2) j /
      TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) j * q ^ j := by rfl

/-- Decomposition of $A(q) = \mathcal{A}(-1, q)$ over the inner series $I_{k+1}(q)$ (Eq. (4.5)):
$A(q) = \sum_{k \ge 0} \frac{q^{3(k+1)}}{1 + q^{2(k+1)}} I_{k+1}(q)$. -/
theorem direct_A_eq_sum_Ik {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    calAEval (-1 : 𝕜) q =
      ∑' k : ℕ, q ^ (3 * (k + 1)) / (1 + q ^ (2 * (k + 1))) * directIk q k := by
  have hzq : ‖(-1 : 𝕜) * q ^ 2‖ < 1 := by simpa using norm_sq_lt_one hq
  rw [calAEval_eq_tsum hq hzq]
  refine tsum_congr fun k ↦ ?_
  rw [directIk_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hnum : -(-1 : 𝕜) * q ^ (2 * (k + 1) + 1) = q ^ (2 * k + 3) := by ring
  have hden : TauCeti.qPochhammer ((-1 : 𝕜) * q ^ (2 * (k + 1))) (q ^ 2) (j + 1) =
      (1 + q ^ (2 * (k + 1))) * TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) j := by
    rw [show (-1 : 𝕜) * q ^ (2 * (k + 1)) = -(q ^ (2 * (k + 1))) by ring,
      TauCeti.qPochhammer_succ_left]
    have hexp : -(q ^ (2 * (k + 1))) * q ^ 2 = -(q ^ (2 * k + 4)) := by ring
    rw [sub_neg_eq_add, hexp]
  rw [hnum, hden, pow_add q (3 * (k + 1)) j]
  set P := TauCeti.qPochhammer (q ^ (2 * k + 3)) (q ^ 2) j
  set Q := TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) j
  set c := 1 + q ^ (2 * (k + 1))
  set r := q ^ (3 * (k + 1))
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Representation of $I_{k+1}(q)$ as a ${}_2\phi_1$ series:
$I_{k+1}(q) = {}_2\phi_1(q^{2k+3}, q^2; -q^{2k+4}; q^2, q)$. -/
theorem directIk_eq_phi21 {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    directIk q k =
      QCalculus.phi21 (q ^ (2 * k + 3)) (q ^ 2) (-(q ^ (2 * k + 4))) (q ^ 2) q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  rw [directIk_def, QCalculus.phi21_eq_tsum]
  refine tsum_congr fun j ↦ ?_
  have hqq : TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 j
  rw [mul_comm (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j), mul_div_mul_right _ _ hqq]

/-- Heine's third transformation applied to $I_{k+1}(q)$ (Eq. (4.6)):
for $\lVert q \rVert < 1$ and $q \ne 0$,
$I_{k+1}(q) = \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}
\sum_{n \ge 0} \frac{1 + q^{2k+2}}{1 + q^{2k+2+2n}}
\frac{(-q; q^2)_n}{(q^2; q^2)_n} (-q^2)^n$. -/
theorem directIk_heine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    directIk q k =
      (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        ∑' n : ℕ, (1 + q ^ (2 * k + 2)) / (1 + q ^ (2 * k + 2 + 2 * n)) *
          (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            (-(q ^ 2)) ^ n) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have ha0 : q ^ (2 * k + 3) ≠ 0 := pow_ne_zero _ hq0
  have hb0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hc0 : -(q ^ (2 * k + 4)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hq0)
  have hcb_eq : -(q ^ (2 * k + 4)) / q ^ 2 = -(q ^ (2 * k + 2)) := by
    rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, pow_add]; field_simp [hb0]
  have hca_eq : -(q ^ (2 * k + 4)) / q ^ (2 * k + 3) = -q := by
    rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, pow_succ]; field_simp [ha0]
  have hw_eq : q ^ (2 * k + 3) * q ^ 2 * q / -(q ^ (2 * k + 4)) = -(q ^ 2) := by
    have h2k4 : q ^ (2 * k + 4) ≠ 0 := pow_ne_zero _ hq0
    rw [show q ^ (2 * k + 3) * q ^ 2 * q = q ^ (2 * k + 4) * q ^ 2 by ring, div_neg,
      mul_div_cancel_left₀ _ h2k4]
  have hcb : ‖-(q ^ (2 * k + 4)) / q ^ 2‖ < 1 := by
    rw [hcb_eq, norm_neg]; exact norm_pow_pos_lt_one hq (by omega)
  have hw : ‖q ^ (2 * k + 3) * q ^ 2 * q / -(q ^ (2 * k + 4))‖ < 1 := by
    rw [hw_eq, norm_neg]; exact hq2
  have hc_ne : ∀ j : ℕ, -(q ^ (2 * k + 4)) * (q ^ 2) ^ j ≠ 1 :=
    qPochhammer_neg_pow_mul_ne_zero hq (by omega)
  have haz_ne : ∀ j : ℕ, q ^ (2 * k + 3) * q * (q ^ 2) ^ j ≠ 1 := fun j ↦ by
    rw [← pow_succ]; exact qPochhammer_pos_pow_mul_ne_zero hq (by omega) j
  rw [directIk_eq_phi21 hq k,
    QCalculus.heine_third_transform hq2 hq hq2 ha0 hb0 hc0 hcb hw hc_ne haz_ne,
    hw_eq, hca_eq, hcb_eq, QCalculus.phi21_eq_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have h1 : TauCeti.qPochhammer (-(q ^ (2 * k + 2))) (q ^ 2) (n + 1) =
      TauCeti.qPochhammer (-(q ^ (2 * k + 2))) (q ^ 2) n * (1 + q ^ (2 * k + 2 + 2 * n)) := by
    rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
  have h2 : TauCeti.qPochhammer (-(q ^ (2 * k + 2))) (q ^ 2) (n + 1) =
      (1 + q ^ (2 * k + 2)) * TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) n := by
    rw [TauCeti.qPochhammer_succ_left, sub_neg_eq_add,
      show -(q ^ (2 * k + 2)) * q ^ 2 = -(q ^ (2 * k + 4)) by ring]
  have hQ : TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) n ≠ 0 :=
    qPochhammer_neg_pow_ne_zero hq (by omega) n
  have hden : 1 + q ^ (2 * k + 2 + 2 * n) ≠ 0 := one_add_pow_ne_zero hq (by omega)
  have hratio : TauCeti.qPochhammer (-(q ^ (2 * k + 2))) (q ^ 2) n /
      TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) n =
      (1 + q ^ (2 * k + 2)) / (1 + q ^ (2 * k + 2 + 2 * n)) :=
    (div_eq_div_iff hQ hden).mpr (h1.symm.trans h2)
  calc TauCeti.qPochhammer (-q) (q ^ 2) n *
          TauCeti.qPochhammer (-(q ^ (2 * k + 2))) (q ^ 2) n /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) n) * (-(q ^ 2)) ^ n
      = (TauCeti.qPochhammer (-(q ^ (2 * k + 2))) (q ^ 2) n /
          TauCeti.qPochhammer (-(q ^ (2 * k + 4))) (q ^ 2) n) *
          (TauCeti.qPochhammer (-q) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (-(q ^ 2)) ^ n) := by ring
    _ = (1 + q ^ (2 * k + 2)) / (1 + q ^ (2 * k + 2 + 2 * n)) *
          (TauCeti.qPochhammer (-q) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (-(q ^ 2)) ^ n) := by rw [hratio]

/-! ### Geometric expansion, Fubini interchange, and $q$-binomial evaluation -/

private noncomputable def geomSwapTerm {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (k n h : ℕ) : 𝕜 :=
  (-1 : 𝕜) ^ (n + h) *
    (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
    q ^ (3 * k + 3 + 2 * n + (2 * k + 2 + 2 * n) * h)

private lemma summable_geomSwapTerm {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ × ℕ ↦ geomSwapTerm q p.1 p.2.1 p.2.2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hs_k : Summable fun k : ℕ ↦ ‖q‖ ^ k := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs_n : Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
        (q ^ 2) ^ n‖ :=
    QCalculus.summable_norm_qBinomial_term (-q) hq2 hq2
  have hs_nh : Summable fun nh : ℕ × ℕ ↦
      ‖TauCeti.qPochhammer (-q) (q ^ 2) nh.1 / TauCeti.qPochhammer (q ^ 2) (q ^ 2) nh.1 *
        (q ^ 2) ^ nh.1‖ * ‖q‖ ^ nh.2 :=
    hs_n.mul_of_nonneg hs_k (fun _ ↦ norm_nonneg _) (fun _ ↦ pow_nonneg (norm_nonneg q) _)
  have hs_knh : Summable fun p : ℕ × ℕ × ℕ ↦
      ‖q‖ ^ p.1 * (‖TauCeti.qPochhammer (-q) (q ^ 2) p.2.1 /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) p.2.1 * (q ^ 2) ^ p.2.1‖ * ‖q‖ ^ p.2.2) :=
    hs_k.mul_of_nonneg hs_nh (fun _ ↦ pow_nonneg (norm_nonneg q) _)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg q) _))
  refine Summable.of_norm_bounded hs_knh fun ⟨k, n, h⟩ ↦ ?_
  dsimp only [geomSwapTerm]
  have h1n : ‖(-1 : 𝕜) ^ (n + h)‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
  have hexp : 3 * k + 3 + 2 * n + (2 * k + 2 + 2 * n) * h =
      2 * n + (3 * k + 3 + 2 * h + 2 * k * h + 2 * n * h) := by ring
  have hle : k + h ≤ 3 * k + 3 + 2 * h + 2 * k * h + 2 * n * h := by omega
  have hq_le : ‖q‖ ^ (3 * k + 3 + 2 * h + 2 * k * h + 2 * n * h) ≤ ‖q‖ ^ k * ‖q‖ ^ h := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hle
  rw [norm_mul, norm_mul, h1n, one_mul, norm_pow, hexp, pow_add, norm_mul, norm_pow, norm_pow]
  calc ‖TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ *
          (‖q‖ ^ (2 * n) * ‖q‖ ^ (3 * k + 3 + 2 * h + 2 * k * h + 2 * n * h))
      = (‖TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ *
          (‖q‖ ^ 2) ^ n) * ‖q‖ ^ (3 * k + 3 + 2 * h + 2 * k * h + 2 * n * h) := by
        rw [← pow_mul]; ring
    _ ≤ (‖TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ *
          (‖q‖ ^ 2) ^ n) * (‖q‖ ^ k * ‖q‖ ^ h) :=
        mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = ‖q‖ ^ k * (‖TauCeti.qPochhammer (-q) (q ^ 2) n /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) n‖ * (‖q‖ ^ 2) ^ n * ‖q‖ ^ h) := by ring

private lemma geomSwapTerm_tsum_h {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (k n : ℕ) :
    (∑' h : ℕ, geomSwapTerm q k n h) =
      q ^ (3 * k + 3) / (1 + q ^ (2 * k + 2 + 2 * n)) *
        (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          (-(q ^ 2)) ^ n) := by
  have hr : ‖-(q ^ (2 * k + 2 + 2 * n))‖ < 1 := by
    rw [norm_neg]; exact norm_pow_pos_lt_one hq (by omega)
  have hgeom : 1 / (1 + q ^ (2 * k + 2 + 2 * n)) =
      ∑' h : ℕ, (-(q ^ (2 * k + 2 + 2 * n))) ^ h := by
    rw [one_div, ← sub_neg_eq_add (1 : 𝕜), tsum_geometric_of_norm_lt_one hr]
  rw [div_eq_mul_one_div, hgeom, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun h ↦ ?_
  dsimp only [geomSwapTerm]
  rw [neg_pow (q ^ (2 * k + 2 + 2 * n)) h, neg_pow (q ^ 2) n, ← pow_mul, ← pow_mul,
    pow_add (-1 : 𝕜) n h, pow_add q (3 * k + 3 + 2 * n) ((2 * k + 2 + 2 * n) * h),
    pow_add q (3 * k + 3) (2 * n)]
  ring

private lemma geomSwapTerm_tsum_k {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (h n : ℕ) :
    (∑' k : ℕ, geomSwapTerm q k n h) =
      (-1 : 𝕜) ^ h * (q ^ (2 * h + 3) / (1 - q ^ (2 * h + 3))) *
        (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          (-(q ^ (2 * h + 2))) ^ n) := by
  have hr : ‖q ^ (2 * h + 3)‖ < 1 := norm_pow_pos_lt_one hq (by omega)
  have hrew : (fun k : ℕ ↦ geomSwapTerm q k n h) = fun k : ℕ ↦
      ((-1 : 𝕜) ^ h * q ^ (2 * h + 3) *
        (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          (-(q ^ (2 * h + 2))) ^ n)) * (q ^ (2 * h + 3)) ^ k := by
    ext k
    dsimp only [geomSwapTerm]
    have hexp : 3 * k + 3 + 2 * n + (2 * k + 2 + 2 * n) * h =
        (2 * h + 3) + (2 * h + 2) * n + (2 * h + 3) * k := by ring
    rw [hexp, pow_add (-1 : 𝕜) n h, pow_add q _ ((2 * h + 3) * k),
      pow_add q (2 * h + 3) ((2 * h + 2) * n), neg_pow (q ^ (2 * h + 2)) n,
      ← pow_mul, ← pow_mul]
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  ring

private lemma direct_A_eq_triple_sum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    calAEval (-1 : 𝕜) q =
      (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        ∑' k : ℕ, ∑' n : ℕ, ∑' h : ℕ, geomSwapTerm q k n h := by
  rw [direct_A_eq_sum_Ik hq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [directIk_heine hq hq0 k]
  have h1q : 1 + q ^ (2 * k + 2) ≠ 0 := one_add_pow_ne_zero hq (by omega)
  have hfac : ∀ n : ℕ,
      (1 + q ^ (2 * k + 2)) / (1 + q ^ (2 * k + 2 + 2 * n)) *
        (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          (-(q ^ 2)) ^ n) =
      (1 + q ^ (2 * k + 2)) * (1 / (1 + q ^ (2 * k + 2 + 2 * n)) *
        (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          (-(q ^ 2)) ^ n)) := fun n ↦ by ring
  simp_rw [hfac, tsum_mul_left, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hmul : q ^ (3 * (k + 1)) / (1 + q ^ (2 * k + 2)) *
      ((TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        ((1 + q ^ (2 * k + 2)) * ∑' n : ℕ, 1 / (1 + q ^ (2 * k + 2 + 2 * n)) *
          (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            (-(q ^ 2)) ^ n))) =
      (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        (q ^ (3 * k + 3) * ∑' n : ℕ, 1 / (1 + q ^ (2 * k + 2 + 2 * n)) *
          (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
            (-(q ^ 2)) ^ n)) := by
    rw [show 3 * (k + 1) = 3 * k + 3 by omega,
      mul_left_comm (q ^ (3 * k + 3) / (1 + q ^ (2 * k + 2))),
      ← mul_assoc (q ^ (3 * k + 3) / (1 + q ^ (2 * k + 2))), div_mul_cancel₀ _ h1q]
  rw [hmul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [geomSwapTerm_tsum_h hq k n, div_eq_mul_one_div (q ^ (3 * k + 3)), mul_assoc]

private lemma tsum_swap_three {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F : ℕ → ℕ → ℕ → 𝕜) (hF : Summable fun p : ℕ × ℕ × ℕ ↦ F p.1 p.2.1 p.2.2) :
    (∑' k : ℕ, ∑' n : ℕ, ∑' h : ℕ, F k n h) =
      ∑' h : ℕ, ∑' n : ℕ, ∑' k : ℕ, F k n h := by
  have h1 : (∑' k : ℕ, ∑' n : ℕ, ∑' h : ℕ, F k n h) =
      ∑' k : ℕ, ∑' nh : ℕ × ℕ, F k nh.1 nh.2 :=
    tsum_congr fun k ↦ (hF.prod_factor k).tsum_prod.symm
  have h2 : (∑' k : ℕ, ∑' nh : ℕ × ℕ, F k nh.1 nh.2) =
      ∑' nh : ℕ × ℕ, ∑' k : ℕ, F k nh.1 nh.2 :=
    (Summable.tsum_comm (f := fun k (nh : ℕ × ℕ) ↦ F k nh.1 nh.2) hF).symm
  have h3 : (∑' nh : ℕ × ℕ, ∑' k : ℕ, F k nh.1 nh.2) =
      ∑' hn : ℕ × ℕ, ∑' k : ℕ, F k hn.2 hn.1 :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq fun nh : ℕ × ℕ ↦ ∑' k : ℕ, F k nh.1 nh.2).symm
  have h4 : (∑' hn : ℕ × ℕ, ∑' k : ℕ, F k hn.2 hn.1) =
      ∑' h : ℕ, ∑' n : ℕ, ∑' k : ℕ, F k n h :=
    hF.prod_symm.prod.prod_symm.tsum_prod
  exact h1.trans (h2.trans (h3.trans h4))

/-- Geometric series expansion and Fubini summation swap for $A(q)$ (Eq. (4.7)):
for $\lVert q \rVert < 1$ and $q \ne 0$,
$A(q) = \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}
\sum_{h \ge 0} (-1)^h \frac{q^{2h+3}}{1 - q^{2h+3}}
\sum_{n \ge 0} \frac{(-q; q^2)_n}{(q^2; q^2)_n} (-q^{2h+2})^n$. -/
theorem direct_A_eq_geom_swap {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    calAEval (-1 : 𝕜) q =
      (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        ∑' h : ℕ, (-1 : 𝕜) ^ h * (q ^ (2 * h + 3) / (1 - q ^ (2 * h + 3))) *
          ∑' n : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * (-(q ^ (2 * h + 2))) ^ n := by
  rw [direct_A_eq_triple_sum hq hq0, tsum_swap_three (geomSwapTerm q) (summable_geomSwapTerm hq)]
  congr 1
  refine tsum_congr fun h ↦ ?_
  have hinner : (fun n : ℕ ↦ ∑' k : ℕ, geomSwapTerm q k n h) = fun n : ℕ ↦
      ((-1 : 𝕜) ^ h * (q ^ (2 * h + 3) / (1 - q ^ (2 * h + 3)))) *
        (TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
          (-(q ^ (2 * h + 2))) ^ n) := funext fun n ↦ geomSwapTerm_tsum_k hq h n
  rw [hinner, tsum_mul_left]

/-- Evaluation of the inner sum in `direct_A_eq_geom_swap` via the $q$-binomial theorem:
for $\lVert q \rVert < 1$,
$\sum_{n \ge 0} \frac{(-q; q^2)_n}{(q^2; q^2)_n} (-q^{2h+2})^n =
\frac{(q^{2h+3}; q^2)_\infty}{(-q^{2h+2}; q^2)_\infty}$. -/
theorem direct_inner_sum_qBinomial {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (h : ℕ) :
    (∑' n : ℕ, TauCeti.qPochhammer (-q) (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
        (-(q ^ (2 * h + 2))) ^ n) =
      TauCeti.qPochhammerInf (q ^ (2 * h + 3)) (q ^ 2) /
        TauCeti.qPochhammerInf (-(q ^ (2 * h + 2))) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hz : ‖-(q ^ (2 * h + 2))‖ < 1 := by
    rw [norm_neg]; exact norm_pow_pos_lt_one hq (by omega)
  rw [QCalculus.tsum_qBinomial (-q) hq2 hz,
    show (-q) * -(q ^ (2 * h + 2)) = q ^ (2 * h + 3) by
      rw [neg_mul_neg, ← pow_succ']]

/-- Reduction of $A(q)$ before applying the Rogers--Fine identity
(Eq. (4.8)): for $\lVert q \rVert < 1$ and $q \ne 0$,
$A(q) = \frac{q^3}{(1 - q)(1 - q^3)}
\sum_{h \ge 0} \frac{(-q^2; q^2)_h}{(q^5; q^2)_h} (-q^2)^h$. -/
theorem direct_A_before_rogersFine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    calAEval (-1 : 𝕜) q =
      q ^ 3 / ((1 - q) * (1 - q ^ 3)) *
        ∑' h : ℕ, TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) h /
          TauCeti.qPochhammer (q ^ 5) (q ^ 2) h * (-(q ^ 2)) ^ h := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  rw [direct_A_eq_geom_swap hq hq0, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun h ↦ ?_
  rw [direct_inner_sum_qBinomial hq h]
  have hnum_fac : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) h *
        TauCeti.qPochhammerInf (-(q ^ (2 * h + 2))) (q ^ 2) := by
    have heq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-(q ^ 2)) h
    rwa [show -(q ^ 2) * (q ^ 2) ^ h = -(q ^ (2 * h + 2)) by
      rw [neg_mul, ← pow_mul, ← pow_add, add_comm 2]] at heq
  have hden_fac : TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammer q (q ^ 2) (h + 1) *
        TauCeti.qPochhammerInf (q ^ (2 * h + 3)) (q ^ 2) := by
    have heq := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (h + 1)
    rwa [show q * (q ^ 2) ^ (h + 1) = q ^ (2 * h + 3) by
      rw [← pow_mul, ← pow_succ', show 2 * (h + 1) + 1 = 2 * h + 3 by omega]] at heq
  have hL : TauCeti.qPochhammer q (q ^ 2) (h + 2) =
      (1 - q) * (1 - q ^ 3) * TauCeti.qPochhammer (q ^ 5) (q ^ 2) h := by
    rw [TauCeti.qPochhammer_succ_left q (q ^ 2) (h + 1),
      TauCeti.qPochhammer_succ_left (q * q ^ 2) (q ^ 2) h,
      show q * q ^ 2 = q ^ 3 by ring, show q ^ 3 * q ^ 2 = q ^ 5 by ring, mul_assoc]
  have hR : TauCeti.qPochhammer q (q ^ 2) (h + 2) =
      (1 - q ^ (2 * h + 3)) * TauCeti.qPochhammer q (q ^ 2) (h + 1) := by
    rw [TauCeti.qPochhammer_succ q (q ^ 2) (h + 1), ← pow_mul, ← pow_succ',
      show 2 * (h + 1) + 1 = 2 * h + 3 by omega, mul_comm]
  have hshift : (1 - q ^ (2 * h + 3)) * TauCeti.qPochhammer q (q ^ 2) (h + 1) =
      (1 - q) * (1 - q ^ 3) * TauCeti.qPochhammer (q ^ 5) (q ^ 2) h := hR.symm.trans hL
  have hinf1 : TauCeti.qPochhammerInf (-(q ^ (2 * h + 2))) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
      (by rw [norm_neg]; exact norm_pow_pos_lt_one hq (by omega))
  have hinf2 : TauCeti.qPochhammerInf (q ^ (2 * h + 3)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_pow_pos_lt_one hq (by omega))
  have hq3_ne : 1 - q ^ (2 * h + 3) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
  have hq_fin : TauCeti.qPochhammer q (q ^ 2) (h + 1) ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pos_pow_ne_zero hq one_ne_zero (h + 1)
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero hq (by decide)
  have hq5_fin : TauCeti.qPochhammer (q ^ 5) (q ^ 2) h ≠ 0 :=
    qPochhammer_pos_pow_ne_zero hq (by decide) h
  have hpow : (-1 : 𝕜) ^ h * q ^ (2 * h + 3) = q ^ 3 * (-(q ^ 2)) ^ h := by
    rw [neg_pow (q ^ 2) h, ← pow_mul, pow_add q (2 * h) 3]; ring
  rw [hnum_fac, hden_fac]
  calc (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) h *
          TauCeti.qPochhammerInf (-(q ^ (2 * h + 2))) (q ^ 2)) /
          (TauCeti.qPochhammer q (q ^ 2) (h + 1) *
            TauCeti.qPochhammerInf (q ^ (2 * h + 3)) (q ^ 2)) *
          ((-1 : 𝕜) ^ h * (q ^ (2 * h + 3) / (1 - q ^ (2 * h + 3))) *
            (TauCeti.qPochhammerInf (q ^ (2 * h + 3)) (q ^ 2) /
              TauCeti.qPochhammerInf (-(q ^ (2 * h + 2))) (q ^ 2)))
      = TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) h * ((-1 : 𝕜) ^ h * q ^ (2 * h + 3)) /
          ((1 - q ^ (2 * h + 3)) * TauCeti.qPochhammer q (q ^ 2) (h + 1)) := by
        field_simp [hinf1, hinf2, hq3_ne, hq_fin]
    _ = TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) h * (q ^ 3 * (-(q ^ 2)) ^ h) /
          ((1 - q) * (1 - q ^ 3) * TauCeti.qPochhammer (q ^ 5) (q ^ 2) h) := by
        rw [hpow, hshift]
    _ = q ^ 3 / ((1 - q) * (1 - q ^ 3)) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) h /
            TauCeti.qPochhammer (q ^ 5) (q ^ 2) h * (-(q ^ 2)) ^ h) := by
        field_simp [h1q, h1q3, hq5_fin]

/-! ### Application of the Rogers--Fine identity and proof of Theorem 1 -/

/-- Application of the Rogers--Fine identity to $A(q)$ (Eq. (4.9)):
for $\lVert q \rVert < 1$ and $q \ne 0$,
$A(q) = q^3 \sum_{n \ge 0} (-1)^n q^{2n^2 + 5n}
\frac{1 - q^{2n+2}}{(1 - q^{2n+1})(1 - q^{2n+3})}$. -/
theorem direct_A_after_rogersFine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    calAEval (-1 : 𝕜) q =
      q ^ 3 * ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) *
        ((1 - q ^ (2 * n + 2)) / ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 3)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hτ : ‖-(q ^ 2)‖ < 1 := by rw [norm_neg]; exact hq2
  have hβ0 : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
  have hβ : ∀ k : ℕ, q ^ 5 * (q ^ 2) ^ k ≠ 1 := qPochhammer_pos_pow_mul_ne_zero hq (by decide)
  have hrf := QCalculus.tsum_rogersFine (-(q ^ 2)) hq2 hτ hβ0 hβ
  rw [direct_A_before_rogersFine hq hq0, ← hrf, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hparam : -(q ^ 2) * -(q ^ 2) * q ^ 2 / q ^ 5 = q := by
    rw [neg_mul_neg]; field_simp [hq0]
  have hdiff : 1 - -(q ^ 2) * -(q ^ 2) * (q ^ 2) ^ (2 * n) =
      (1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2)) := by
    rw [neg_mul_neg, ← pow_mul,
      show q ^ 2 * q ^ 2 * q ^ (2 * (2 * n)) = (q ^ (2 * n + 2)) ^ 2 by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring]
    ring
  have htau_succ : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (n + 1) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * (1 + q ^ (2 * n + 2)) := by
    rw [TauCeti.qPochhammer_succ, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add, add_comm 2]
  have hbot : (1 - q) * (1 - q ^ 3) * TauCeti.qPochhammer (q ^ 5) (q ^ 2) n =
      TauCeti.qPochhammer q (q ^ 2) n * ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 3))) := by
    have hL : TauCeti.qPochhammer q (q ^ 2) (n + 2) =
        (1 - q) * (1 - q ^ 3) * TauCeti.qPochhammer (q ^ 5) (q ^ 2) n := by
      rw [TauCeti.qPochhammer_succ_left q (q ^ 2) (n + 1),
        TauCeti.qPochhammer_succ_left (q * q ^ 2) (q ^ 2) n,
        show q * q ^ 2 = q ^ 3 by ring, show q ^ 3 * q ^ 2 = q ^ 5 by ring, mul_assoc]
    have hR : TauCeti.qPochhammer q (q ^ 2) (n + 2) =
        TauCeti.qPochhammer q (q ^ 2) n * ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 3))) := by
      rw [TauCeti.qPochhammer_succ q (q ^ 2) (n + 1), TauCeti.qPochhammer_succ q (q ^ 2) n,
        ← pow_mul, ← pow_succ', ← pow_mul, ← pow_succ',
        show 2 * (n + 1) + 1 = 2 * n + 3 by omega, mul_assoc]
    exact hL.symm.trans hR
  have hpow : (q ^ 5) ^ n * (-(q ^ 2)) ^ n * (q ^ 2) ^ (n ^ 2 - n) =
      (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) := by
    have hle : n ≤ n ^ 2 := by nlinarith
    rw [neg_pow (q ^ 2) n, ← pow_mul, ← pow_mul, ← pow_mul,
      show q ^ (5 * n) * ((-1 : 𝕜) ^ n * q ^ (2 * n)) * q ^ (2 * (n ^ 2 - n)) =
        (-1 : 𝕜) ^ n * (q ^ (5 * n) * q ^ (2 * n) * q ^ (2 * (n ^ 2 - n))) by ring,
      ← pow_add, ← pow_add, show 5 * n + 2 * n + 2 * (n ^ 2 - n) = 2 * n ^ 2 + 5 * n by omega]
  have h1q : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero hq (by decide)
  have hq5_ne : TauCeti.qPochhammer (q ^ 5) (q ^ 2) n ≠ 0 :=
    qPochhammer_pos_pow_ne_zero hq (by decide) n
  have hneg_ne : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n ≠ 0 :=
    qPochhammer_neg_pow_ne_zero hq (by decide) n
  have h1q2n2 : 1 + q ^ (2 * n + 2) ≠ 0 := one_add_pow_ne_zero hq (by omega)
  have hq_ne : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := by
    simpa only [pow_one] using qPochhammer_pos_pow_ne_zero hq one_ne_zero n
  have h2n1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
  have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
  rw [hparam, hdiff, htau_succ]
  have hmid : q ^ 3 / ((1 - q) * (1 - q ^ 3)) *
      (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * TauCeti.qPochhammer q (q ^ 2) n *
          ((1 - q ^ (2 * n + 2)) * (1 + q ^ (2 * n + 2))) *
          (q ^ 5) ^ n * (-(q ^ 2)) ^ n * (q ^ 2) ^ (n ^ 2 - n) /
        (TauCeti.qPochhammer (q ^ 5) (q ^ 2) n *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) n * (1 + q ^ (2 * n + 2))))) =
      q ^ 3 * ((q ^ 5) ^ n * (-(q ^ 2)) ^ n * (q ^ 2) ^ (n ^ 2 - n)) *
        ((1 - q ^ (2 * n + 2)) *
          (TauCeti.qPochhammer q (q ^ 2) n /
            ((1 - q) * (1 - q ^ 3) * TauCeti.qPochhammer (q ^ 5) (q ^ 2) n))) := by
    field_simp [h1q, h1q3, hq5_ne, hneg_ne, h1q2n2]
  rw [hmid, hbot, hpow]
  field_simp [hq_ne, h2n1, h2n3]

private def blockEquiv (k : ℕ) (hk : 0 < k) : ℕ × Fin k ≃ ℕ where
  toFun p := k * p.1 + p.2.1
  invFun m := (m / k, ⟨m % k, Nat.mod_lt m hk⟩)
  left_inv p := by
    rcases p with ⟨n, ⟨a, ha⟩⟩
    ext
    · dsimp; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt ha, add_zero]
    · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  right_inv m := Nat.div_add_mod m k

private lemma tsum_nat_block {𝕜 : Type*} [NormedField 𝕜]
    {g : ℕ → 𝕜} (k : ℕ) (hk : 0 < k) (hg : Summable g) :
    (∑' s : ℕ, g s) = ∑' n : ℕ, ∑ a : Fin k, g (k * n + a.1) := by
  let e := blockEquiv k hk
  have hge : Summable (fun p : ℕ × Fin k ↦ g (e p)) := e.summable_iff.mpr hg
  calc (∑' s : ℕ, g s) = ∑' p : ℕ × Fin k, g (e p) := (e.tsum_eq g).symm
    _ = ∑' n : ℕ, ∑' a : Fin k, g (e (n, a)) := hge.tsum_prod' fun _ ↦ Summable.of_finite
    _ = ∑' n : ℕ, ∑ a : Fin k, g (k * n + a.1) :=
        tsum_congr fun n ↦ tsum_fintype fun a : Fin k ↦ g (e (n, a))

private lemma tri_four_mul (n : ℕ) : tri (4 * n) = 8 * n ^ 2 + 2 * n := by
  rw [tri_eq_mul_div, show 4 * n * (4 * n + 1) = 2 * (8 * n ^ 2 + 2 * n) by ring,
    Nat.mul_div_right _ two_pos]

private lemma tri_four_mul_add_one (n : ℕ) : tri (4 * n + 1) = 8 * n ^ 2 + 6 * n + 1 := by
  rw [tri_succ, tri_four_mul]; ring

private lemma tri_four_mul_add_two (n : ℕ) : tri (4 * n + 2) = 8 * n ^ 2 + 10 * n + 3 := by
  rw [show 4 * n + 2 = (4 * n + 1) + 1 by ring, tri_succ, tri_four_mul_add_one]; ring

private lemma tri_four_mul_add_three (n : ℕ) : tri (4 * n + 3) = 8 * n ^ 2 + 14 * n + 6 := by
  rw [show 4 * n + 3 = (4 * n + 2) + 1 by ring, tri_succ, tri_four_mul_add_two]; ring

private lemma chi_four_mul (n : ℕ) : chi (4 * n) = -1 := by
  rw [chi_mod_four, Nat.mul_mod_right]; exact chi_zero

private lemma chi_four_mul_add_one (n : ℕ) : chi (4 * n + 1) = -1 := by
  rw [chi_mod_four, show 4 * n + 1 = 1 + 4 * n by ring, Nat.add_mul_mod_self_left]; exact chi_one

private lemma chi_four_mul_add_two (n : ℕ) : chi (4 * n + 2) = 1 := by
  rw [chi_mod_four, show 4 * n + 2 = 2 + 4 * n by ring, Nat.add_mul_mod_self_left]; exact chi_two

private lemma chi_four_mul_add_three (n : ℕ) : chi (4 * n + 3) = 1 := by
  rw [chi_mod_four, show 4 * n + 3 = 3 + 4 * n by ring, Nat.add_mul_mod_self_left]; exact chi_three

private lemma summable_chi_mul_pow_tri_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun s : ℕ ↦ (chi s : 𝕜) * q ^ (tri s + 1) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun s ↦ ?_
  have hchi : ‖(chi s : 𝕜)‖ = 1 := by rw [chi_def]; split_ifs <;> simp
  rw [norm_mul, hchi, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_succ_of_le (le_tri s))

private lemma summable_alternating_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ -((-1 : 𝕜) ^ m * q ^ (2 * m ^ 2 + m + 1) * (1 + q ^ (2 * m + 1))) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2) fun m ↦ ?_
  rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have h1 : ‖q‖ ^ (2 * m ^ 2 + m + 1) ≤ ‖q‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 : ‖1 + q ^ (2 * m + 1)‖ ≤ 2 := by
    refine (norm_add_le (1 : 𝕜) (q ^ (2 * m + 1))).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * m + 1)]
  calc ‖q‖ ^ (2 * m ^ 2 + m + 1) * ‖1 + q ^ (2 * m + 1)‖
      ≤ ‖q‖ ^ m * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * ‖q‖ ^ m := mul_comm _ _

private lemma summable_split_inv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (c : 𝕜) (d : ℕ) (hd : 1 ≤ d) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) * (c / ((1 + q) * (1 - q ^ (2 * n + d)))) := by
  have h1q_pos : 0 < ‖1 + q‖ := norm_pos_iff.mpr (by
    simpa only [pow_one] using one_add_pow_ne_zero hq one_ne_zero)
  have h1q_sub : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  let C : ℝ := ‖c‖ / (‖1 + q‖ * (1 - ‖q‖))
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    norm_div, norm_mul]
  have hbd_num : ‖q‖ ^ (2 * n ^ 2 + 5 * n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hbd_den : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * n + d)‖ := by
    have hq_le : ‖q ^ (2 * n + d)‖ ≤ ‖q‖ := by
      rw [norm_pow]
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (show 1 ≤ 2 * n + d by omega)
    linarith [norm_le_norm_sub_add (1 : 𝕜) (q ^ (2 * n + d)), norm_one (α := 𝕜)]
  calc ‖q‖ ^ (2 * n ^ 2 + 5 * n) * (‖c‖ / (‖1 + q‖ * ‖1 - q ^ (2 * n + d)‖))
      ≤ ‖q‖ ^ n * (‖c‖ / (‖1 + q‖ * (1 - ‖q‖))) := by
        refine mul_le_mul hbd_num (div_le_div_of_nonneg_left (norm_nonneg c)
          (mul_pos h1q_pos h1q_sub) (mul_le_mul_of_nonneg_left hbd_den h1q_pos.le))
          (by positivity) (by positivity)
    _ = C * ‖q‖ ^ n := mul_comm _ _

/-- Theorem 1 (`thm main-1`, analytic form over any complete normed field `𝕜`, proved directly via
Heine--$q$-binomial--Rogers--Fine): for $\lVert q \rVert < 1$,
$A(q) = \frac{q}{1 - q^2} + \frac{1}{1 + q} \sum_{s \ge 0} \chi(s) q^{T_s + 1}$. -/
theorem direct_thm_main1_analytic {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    calAEval (-1 : 𝕜) q =
      q / (1 - q ^ 2) + (1 / (1 + q)) * ∑' s : ℕ, (chi s : 𝕜) * q ^ (tri s + 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [calAEval_neg_one (0 : 𝕜)]
    have hL : (∑' n : ℕ, (a2Signed n : 𝕜) * (0 : 𝕜) ^ n) = 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    have hR : (∑' s : ℕ, (chi s : 𝕜) * (0 : 𝕜) ^ (tri s + 1)) = 0 := by
      simp_rw [zero_pow (Nat.succ_ne_zero (tri _)), mul_zero, tsum_zero]
    rw [hL, hR]; simp
  have h1q : 1 + q ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero hq one_ne_zero
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq two_ne_zero
  have h1q_sub : 1 - q ≠ 0 := by simpa only [pow_one] using one_sub_pow_ne_zero hq one_ne_zero
  have hs1 := summable_split_inv hq (1 : 𝕜) 1 le_rfl
  have hs2 := summable_split_inv hq q 3 (by decide)
  have hpf : ∀ n : ℕ,
      (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) *
          ((1 - q ^ (2 * n + 2)) / ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 3)))) =
        (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) * (1 / ((1 + q) * (1 - q ^ (2 * n + 1)))) +
        (-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) * (q / ((1 + q) * (1 - q ^ (2 * n + 3)))) := by
    intro n
    have h2n1 : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have hp : (1 - q ^ (2 * n + 2)) / ((1 - q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 3))) =
        1 / ((1 + q) * (1 - q ^ (2 * n + 1))) + q / ((1 + q) * (1 - q ^ (2 * n + 3))) := by
      field_simp [h1q, h2n1, h2n3]
      rw [pow_succ' q (2 * n + 1), pow_succ' q (2 * n + 2)]
      ring
    rw [hp, mul_add]
  have hsplit : calAEval (-1 : 𝕜) q =
      q ^ 3 / ((1 + q) * (1 - q)) +
        ∑' n : ℕ, (q ^ 3 * ((-1 : 𝕜) ^ (n + 1) * q ^ (2 * (n + 1) ^ 2 + 5 * (n + 1)) *
          (1 / ((1 + q) * (1 - q ^ (2 * (n + 1) + 1))))) +
          q ^ 3 * ((-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) *
            (q / ((1 + q) * (1 - q ^ (2 * n + 3)))))) := by
    rw [direct_A_after_rogersFine hq hq0]
    simp_rw [hpf]
    rw [hs1.tsum_add hs2, hs1.tsum_eq_zero_add, mul_add, mul_add, add_assoc]
    congr 1
    · rw [show (2 * 0 ^ 2 + 5 * 0 : ℕ) = 0 from rfl, show (2 * 0 + 1 : ℕ) = 1 from rfl,
        pow_zero, pow_zero, pow_one, one_mul, one_mul, mul_one_div]
    · have hs1' : Summable fun n : ℕ ↦ q ^ 3 * ((-1 : 𝕜) ^ (n + 1) *
          q ^ (2 * (n + 1) ^ 2 + 5 * (n + 1)) *
          (1 / ((1 + q) * (1 - q ^ (2 * (n + 1) + 1))))) :=
        (hs1.comp_injective Nat.succ_injective).mul_left (q ^ 3)
      rw [← tsum_mul_left, ← tsum_mul_left, hs1'.tsum_add (hs2.mul_left (q ^ 3))]
  let alt : ℕ → 𝕜 := fun m ↦
    -((-1 : 𝕜) ^ m * q ^ (2 * m ^ 2 + m + 1) * (1 + q ^ (2 * m + 1)))
  have hcomb : (∑' n : ℕ, (q ^ 3 * ((-1 : 𝕜) ^ (n + 1) * q ^ (2 * (n + 1) ^ 2 + 5 * (n + 1)) *
        (1 / ((1 + q) * (1 - q ^ (2 * (n + 1) + 1))))) +
        q ^ 3 * ((-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) *
          (q / ((1 + q) * (1 - q ^ (2 * n + 3))))))) =
      ∑' n : ℕ, (1 / (1 + q)) * alt (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have hden_eq : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    let S : 𝕜 := (-1 : 𝕜) ^ (n + 1) * q ^ (2 * (n + 1) ^ 2 + (n + 1) + 1)
    have h1 : q ^ 3 * ((-1 : 𝕜) ^ (n + 1) * q ^ (2 * (n + 1) ^ 2 + 5 * (n + 1)) *
        (1 / ((1 + q) * (1 - q ^ (2 * (n + 1) + 1))))) =
        S * (q ^ (2 * n + 3)) ^ 2 / ((1 + q) * (1 - q ^ (2 * n + 3))) := by
      have hq_exp : q ^ 3 * q ^ (2 * (n + 1) ^ 2 + 5 * (n + 1)) =
          q ^ (2 * (n + 1) ^ 2 + (n + 1) + 1) * (q ^ (2 * n + 3)) ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      rw [hden_eq]; dsimp only [S]
      linear_combination (norm := ring)
        ((-1 : 𝕜) ^ (n + 1) / ((1 + q) * (1 - q ^ (2 * n + 3)))) * hq_exp
    have h2 : q ^ 3 * ((-1 : 𝕜) ^ n * q ^ (2 * n ^ 2 + 5 * n) *
        (q / ((1 + q) * (1 - q ^ (2 * n + 3))))) =
        -S / ((1 + q) * (1 - q ^ (2 * n + 3))) := by
      have hq_exp : q ^ 3 * q ^ (2 * n ^ 2 + 5 * n) * q =
          q ^ (2 * (n + 1) ^ 2 + (n + 1) + 1) := by
        rw [← pow_add, ← pow_succ]; congr 1; ring
      dsimp only [S]; rw [pow_succ (-1 : 𝕜) n]
      linear_combination (norm := ring)
        -((-1 : 𝕜) ^ n / ((1 + q) * (1 - q ^ (2 * n + 3)))) * hq_exp
    rw [h1, h2]
    dsimp only [alt]
    rw [hden_eq]
    field_simp [h1q, h2n3]
    dsimp only [S]
    ring
  have hzero : q ^ 3 / ((1 + q) * (1 - q)) = q / (1 - q ^ 2) + (1 / (1 + q)) * alt 0 := by
    dsimp only [alt]
    simp only [pow_zero, mul_zero, zero_add, pow_one, one_mul]
    field_simp [h1q, h1q_sub, h1q2]
    ring
  have halt_eq : (∑' m : ℕ, alt m) = ∑' s : ℕ, (chi s : 𝕜) * q ^ (tri s + 1) := by
    rw [tsum_nat_block 2 two_pos (summable_alternating_shift hq),
      tsum_nat_block 4 (by decide) (summable_chi_mul_pow_tri_succ hq)]
    refine tsum_congr fun n ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
    have hfin3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have he : (-1 : 𝕜) ^ (2 * n) = 1 := by rw [pow_mul]; simp
    have ho : (-1 : 𝕜) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; simp
    have hp1 : q ^ (2 * (2 * n) ^ 2 + 2 * n + 1) = q ^ (tri (4 * n) + 1) := by
      rw [tri_four_mul]; congr 1; ring
    have hp2 : q ^ (2 * (2 * n) ^ 2 + 2 * n + 1) * q ^ (2 * (2 * n) + 1) =
        q ^ (tri (4 * n + 1) + 1) := by
      rw [← pow_add, tri_four_mul_add_one]; congr 1; ring
    have hp3 : q ^ (2 * (2 * n + 1) ^ 2 + (2 * n + 1) + 1) = q ^ (tri (4 * n + 2) + 1) := by
      rw [tri_four_mul_add_two]; congr 1; ring
    have hp4 : q ^ (2 * (2 * n + 1) ^ 2 + (2 * n + 1) + 1) * q ^ (2 * (2 * n + 1) + 1) =
        q ^ (tri (4 * n + 3) + 1) := by
      rw [← pow_add, tri_four_mul_add_three]; congr 1; ring
    have hchi0 : ((chi (4 * n) : ℤ) : 𝕜) = -1 := by rw [chi_four_mul]; norm_num
    have hchi1 : ((chi (4 * n + 1) : ℤ) : 𝕜) = -1 := by rw [chi_four_mul_add_one]; norm_num
    have hchi2 : ((chi (4 * n + 2) : ℤ) : 𝕜) = 1 := by rw [chi_four_mul_add_two]; norm_num
    have hchi3 : ((chi (4 * n + 3) : ℤ) : 𝕜) = 1 := by rw [chi_four_mul_add_three]; norm_num
    rw [hfin3, he, ho, one_mul, neg_one_mul, mul_add, mul_one, mul_add, mul_one, neg_mul,
      hp2, hp1, hp4, hp3, hchi0, hchi1, hchi2, hchi3]
    change -(q ^ (tri (4 * n) + 1) + q ^ (tri (4 * n + 1) + 1)) +
        -(-q ^ (tri (4 * n + 2) + 1) + -(q ^ (tri (4 * n + 3) + 1))) =
      -1 * q ^ (tri (4 * n) + 1) + -1 * q ^ (tri (4 * n + 1) + 1) +
        1 * q ^ (tri (4 * n + 2) + 1) + 1 * q ^ (tri (4 * n + 3) + 1)
    ring
  rw [hsplit, hcomb, hzero]
  conv_lhs =>
    rw [add_assoc, tsum_mul_left, ← mul_add,
      ← (summable_alternating_shift hq).tsum_eq_zero_add, halt_eq]

end DirectHeineAnalytic

/-! ### Formal power series form of Theorem 1 -/

section DirectHeineFormal

private lemma summable_norm_coeff_X_pow_mul (f : PowerSeries ℤ) {r : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) (k : ℕ) :
    Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.X ^ k * f) : ℤ) : ℝ)‖ * r ^ n := by
  have hshift : Summable fun m : ℕ ↦ ‖((PowerSeries.coeff m f : ℤ) : ℝ)‖ * r ^ (m + k) := by
    simpa [pow_add, mul_assoc, mul_comm (r ^ k)] using hf.mul_left (r ^ k)
  exact (summable_nat_add_iff k).mp (hshift.congr fun m ↦ by rw [PowerSeries.coeff_X_pow_mul])

private lemma summable_norm_coeff_add {f g : PowerSeries ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f + g) : ℤ) : ℝ)‖ * r ^ n :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
    rw [map_add, Int.cast_add]
    exact (mul_le_mul_of_nonneg_right (norm_add_le _ _)
      (pow_nonneg hr n)).trans_eq (add_mul _ _ _)) (hf.add hg)

private lemma summable_norm_coeff_sub {f g : PowerSeries ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n (f - g) : ℤ) : ℝ)‖ * r ^ n :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
    rw [map_sub, Int.cast_sub]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
      (pow_nonneg hr n)).trans_eq (add_mul _ _ _)) (hf.add hg)

private lemma summable_eval_of_norm {f : PowerSeries ℤ} {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) :
    Summable fun n : ℕ ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n :=
  Summable.of_norm_bounded hf fun n ↦ by
    rw [norm_mul, Real.norm_eq_abs (q ^ n), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg q) hq.le n) (norm_nonneg _)

private lemma tsum_X_pow_mul_int (f : PowerSeries ℤ) {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n) (k : ℕ) :
    (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.X ^ k * f) : ℤ) : ℝ) * q ^ n) =
      q ^ k * ∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n := by
  have hfq := summable_eval_of_norm hq hf
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' k]
  have hinit : (∑ i ∈ Finset.range k,
      ((PowerSeries.coeff i (PowerSeries.X ^ k * f) : ℤ) : ℝ) * q ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hi; omega)]
      simp
  rw [hinit, sub_zero]
  refine (hfq.hasSum.mul_left (q ^ k)).congr_fun fun m ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul, pow_add]; ring

private lemma tsum_add_int {f g : PowerSeries ℤ} {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    (∑' n : ℕ, ((PowerSeries.coeff n (f + g) : ℤ) : ℝ) * q ^ n) =
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n) +
      (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) := by
  rw [show (fun n : ℕ ↦ ((PowerSeries.coeff n (f + g) : ℤ) : ℝ) * q ^ n) =
      fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n +
        ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n from
    funext fun n ↦ by rw [map_add, Int.cast_add, add_mul],
    (summable_eval_of_norm hq hf).tsum_add (summable_eval_of_norm hq hg)]

private lemma tsum_sub_int {f g : PowerSeries ℤ} {r q : ℝ} (hq : |q| < r)
    (hf : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ)‖ * r ^ n)
    (hg : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ)‖ * r ^ n) :
    (∑' n : ℕ, ((PowerSeries.coeff n (f - g) : ℤ) : ℝ) * q ^ n) =
      (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n) -
      (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n) := by
  rw [show (fun n : ℕ ↦ ((PowerSeries.coeff n (f - g) : ℤ) : ℝ) * q ^ n) =
      fun n ↦ ((PowerSeries.coeff n f : ℤ) : ℝ) * q ^ n -
        ((PowerSeries.coeff n g : ℤ) : ℝ) * q ^ n from
    funext fun n ↦ by rw [map_sub, Int.cast_sub, sub_mul],
    (summable_eval_of_norm hq hf).tsum_sub (summable_eval_of_norm hq hg)]

private lemma tsum_falseThetaSeries_real {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ) * q ^ n) =
      ∑' s : ℕ, (chi s : ℝ) * q ^ tri s := by
  have hs : Summable fun s : ℕ ↦ (chi s : ℝ) * q ^ tri s := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun s ↦ ?_
    have hchi : ‖(chi s : ℝ)‖ = 1 := by rw [chi_def]; split_ifs <;> simp
    rw [norm_mul, hchi, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_tri s)
  have hrange : ∀ n ∉ Set.range tri,
      ((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ) * q ^ n = 0 := fun n hn ↦ by
    rw [coeff_falseThetaSeries_of_ne_tri (fun k hk ↦ hn ⟨k, hk⟩)]
    simp
  have hhas : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ) * q ^ n)
      (∑' s : ℕ, (chi s : ℝ) * q ^ tri s) := by
    rw [← tri_strictMono.injective.hasSum_iff hrange]
    refine hs.hasSum.congr_fun fun s ↦ ?_
    simp [coeff_falseThetaSeries_tri]
  exact hhas.tsum_eq

/-- Theorem 1 (`thm main-1`, cleared-denominator formal power series form in
$\mathbb{Z}\llbracket q \rrbracket$, proved directly via Heine--$q$-binomial--Rogers--Fine):
$(1 + q)(1 - q^2) A(q) = (1 + q) q + (1 - q^2) q \sum_{n \ge 0} \chi(n) q^{T_n}$. -/
theorem direct_thm_main1_formal :
    (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) * genA2Signed =
      (1 + PowerSeries.X) * PowerSeries.X +
        (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hcoeff_A : ∀ n : ℕ, ((PowerSeries.coeff n genA2Signed : ℤ) : ℝ) =
      Polynomial.aeval (-1 : ℝ) (PowerSeries.coeff n calA) := fun n ↦ by
    have hc : Polynomial.eval (-1 : ℤ) (PowerSeries.coeff n calA) =
        PowerSeries.coeff n genA2Signed := by
      simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] using
        congrArg (PowerSeries.coeff n) map_eval_neg_one_calA
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Polynomial.aeval_def,
      ← eq_intCast (algebraMap ℤ ℝ) (-1 : ℤ), Polynomial.eval₂_hom, eq_intCast, hc]
  have hsA : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n genA2Signed : ℤ) : ℝ)‖ * r ^ n := by
    have hnorm := summable_norm_calAEval (z := (-1 : ℝ)) (q := r)
      (by rw [Real.norm_of_nonneg hr.le]; exact hr1) (by norm_num [r])
    exact hnorm.congr fun n ↦ by rw [hcoeff_A, norm_mul, norm_pow, Real.norm_of_nonneg hr.le]
  have hsFT : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ)‖ * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hr.le hr1)
    have hbd : ‖((PowerSeries.coeff n falseThetaSeries : ℤ) : ℝ)‖ ≤ 1 := by
      by_cases h : ∃ k : ℕ, tri k = n
      · obtain ⟨k, rfl⟩ := h; rw [coeff_falseThetaSeries_tri, chi_def]; split_ifs <;> norm_num
      · push Not at h; rw [coeff_falseThetaSeries_of_ne_tri h]; simp
    exact mul_le_of_le_one_left (pow_nonneg hr.le n) hbd
  set A2 : PowerSeries ℤ := (1 - PowerSeries.X ^ 2) * genA2Signed
  have hA2_eq : A2 = genA2Signed - PowerSeries.X ^ 2 * genA2Signed := by
    dsimp only [A2]; ring
  have hsA2 : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n A2 : ℤ) : ℝ)‖ * r ^ n := by
    rw [hA2_eq]
    exact summable_norm_coeff_sub hr.le hsA (summable_norm_coeff_X_pow_mul genA2Signed hsA 2)
  have hL_eq : (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) * genA2Signed =
      A2 + PowerSeries.X ^ 1 * A2 := by
    dsimp only [A2]; ring
  have hsL : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 + PowerSeries.X) * (1 - PowerSeries.X ^ 2) * genA2Signed) :
        ℤ) : ℝ)‖ * r ^ n := by
    rw [hL_eq]
    exact summable_norm_coeff_add hr.le hsA2 (summable_norm_coeff_X_pow_mul A2 hsA2 1)
  have hsX : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℝ)‖ * r ^ n :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
      simp [PowerSeries.coeff_X, Finset.notMem_singleton.mp hn]
  have hsX1 : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 + PowerSeries.X) * PowerSeries.X) : ℤ) : ℝ)‖ * r ^ n := by
    rw [show ((1 : PowerSeries ℤ) + PowerSeries.X) * PowerSeries.X =
        PowerSeries.X + PowerSeries.X ^ 1 * PowerSeries.X by ring]
    exact summable_norm_coeff_add hr.le hsX (summable_norm_coeff_X_pow_mul PowerSeries.X hsX 1)
  set XFT : PowerSeries ℤ := PowerSeries.X ^ 1 * falseThetaSeries
  have hsXFT : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n XFT : ℤ) : ℝ)‖ * r ^ n :=
    summable_norm_coeff_X_pow_mul falseThetaSeries hsFT 1
  have hsR2 : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries) :
        ℤ) : ℝ)‖ * r ^ n := by
    rw [show (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries =
        XFT - PowerSeries.X ^ 2 * XFT by dsimp only [XFT]; ring]
    exact summable_norm_coeff_sub hr.le hsXFT (summable_norm_coeff_X_pow_mul XFT hsXFT 2)
  have hsR : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n ((1 + PowerSeries.X) * PowerSeries.X +
        (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries) : ℤ) : ℝ)‖ * r ^ n :=
    summable_norm_coeff_add hr.le hsX1 hsR2
  refine powerSeries_int_eq_of_tsum_eq hr hsL hsR fun q hq ↦ ?_
  have hq1 : ‖q‖ < 1 := by rw [Real.norm_eq_abs]; exact hq.trans hr1
  have hA_sum : (∑' n : ℕ, ((PowerSeries.coeff n genA2Signed : ℤ) : ℝ) * q ^ n) =
      calAEval (-1 : ℝ) q := by
    rw [calAEval_def]; exact tsum_congr fun n ↦ by rw [hcoeff_A]
  have hA2_sum : (∑' n : ℕ, ((PowerSeries.coeff n A2 : ℤ) : ℝ) * q ^ n) =
      (1 - q ^ 2) * calAEval (-1 : ℝ) q := by
    rw [hA2_eq, tsum_sub_int hq hsA (summable_norm_coeff_X_pow_mul genA2Signed hsA 2),
      tsum_X_pow_mul_int genA2Signed hq hsA 2, hA_sum]
    ring
  have hL_sum : (∑' n : ℕ, ((PowerSeries.coeff n ((1 + PowerSeries.X) *
        (1 - PowerSeries.X ^ 2) * genA2Signed) : ℤ) : ℝ) * q ^ n) =
      (1 + q) * (1 - q ^ 2) * calAEval (-1 : ℝ) q := by
    rw [hL_eq, tsum_add_int hq hsA2 (summable_norm_coeff_X_pow_mul A2 hsA2 1),
      tsum_X_pow_mul_int A2 hq hsA2 1, hA2_sum, pow_one]
    ring
  have hX_sum : (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℝ) *
      q ^ n) = q := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [PowerSeries.coeff_X, hn]
  have hX1_sum : (∑' n : ℕ, ((PowerSeries.coeff n ((1 + PowerSeries.X) * PowerSeries.X) :
        ℤ) : ℝ) * q ^ n) = (1 + q) * q := by
    rw [show ((1 : PowerSeries ℤ) + PowerSeries.X) * PowerSeries.X =
        PowerSeries.X + PowerSeries.X ^ 1 * PowerSeries.X by ring,
      tsum_add_int hq hsX (summable_norm_coeff_X_pow_mul PowerSeries.X hsX 1),
      tsum_X_pow_mul_int PowerSeries.X hq hsX 1, hX_sum, pow_one]
    ring
  have hXFT_sum : (∑' n : ℕ, ((PowerSeries.coeff n XFT : ℤ) : ℝ) * q ^ n) =
      q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s := by
    dsimp only [XFT]
    rw [tsum_X_pow_mul_int falseThetaSeries hq hsFT 1, pow_one, tsum_falseThetaSeries_real hq1]
  have hR2_sum : (∑' n : ℕ, ((PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * PowerSeries.X *
        falseThetaSeries) : ℤ) : ℝ) * q ^ n) =
      (1 - q ^ 2) * q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s := by
    rw [show (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries =
        XFT - PowerSeries.X ^ 2 * XFT by dsimp only [XFT]; ring,
      tsum_sub_int hq hsXFT (summable_norm_coeff_X_pow_mul XFT hsXFT 2),
      tsum_X_pow_mul_int XFT hq hsXFT 2, hXFT_sum]
    ring
  have hR_sum : (∑' n : ℕ, ((PowerSeries.coeff n ((1 + PowerSeries.X) * PowerSeries.X +
        (1 - PowerSeries.X ^ 2) * PowerSeries.X * falseThetaSeries) : ℤ) : ℝ) * q ^ n) =
      (1 + q) * q + (1 - q ^ 2) * q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s := by
    rw [tsum_add_int hq hsX1 hsR2, hX1_sum, hR2_sum]
  have h1q : 1 + q ≠ 0 := by linarith [abs_lt.mp hq]
  have hq2_lt : q ^ 2 < 1 := by nlinarith [abs_lt.mp hq]
  have h1q2 : 1 - q ^ 2 ≠ 0 := by linarith
  have hFT_shift : q * ∑' s : ℕ, (chi s : ℝ) * q ^ tri s =
      ∑' s : ℕ, (chi s : ℝ) * q ^ (tri s + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun s ↦ by rw [pow_succ']; ring
  rw [hL_sum, hR_sum, direct_thm_main1_analytic hq1, ← hFT_shift]
  field_simp [h1q, h1q2]

end DirectHeineFormal

end Papers.arxiv_2606_11011

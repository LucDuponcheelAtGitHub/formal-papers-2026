module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2601_21594.ElementaryInequalities

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2601_21594.Defs
import Papers.arxiv_2601_21594.ReverseLp

/-!
# $L^p$ Estimates for Finite and Infinite Sums of Nonnegative Functions

This module formalizes the multi-function $L^p$ inequalities and series criteria of Aghajani
and Kinnunen (`arXiv:2601.21594`, Section 1 & Section 3):

* Upper $L^p$ sum bound for $p \in [2, \infty)$ (`lpNorm_sum_rpow_le`).
* Lower $L^p$ sum bound for $p \in [1, 2]$ (`lpNorm_sum_rpow_ge`).
* Uniform partial-sum $L^p$ norm bound and infinite-series $L^p$ membership criterion for
  $p \in [2, \infty)$ (`lpNorm_sum_le_of_sum_rpow_le`,
  `memLp_tsum_of_summable_rpow_of_bdd_pairProdSum`).
* Necessary $L^p$ summability and pairwise-product bounds for $p \in [1, 2]$
  (`summable_rpow_and_bdd_pairProdSum_of_memLp_tsum`).

## Main declarations

* `Papers.arxiv_2601_21594.lpNorm_sum_rpow_le`: finite-sum upper $L^p$ inequality for `2 ≤ p`.
* `Papers.arxiv_2601_21594.lpNorm_sum_rpow_ge`: finite-sum lower $L^p$ inequality for `1 ≤ p ≤ 2`.
* `Papers.arxiv_2601_21594.lpNorm_sum_le_of_sum_rpow_le`: uniform $L^p$ norm bound on partial
  sums for `2 ≤ p`.
* `Papers.arxiv_2601_21594.memLp_tsum_of_summable_rpow_of_bdd_pairProdSum`: sufficient $L^p$
  summability criterion for infinite series when `2 ≤ p`.
* `Papers.arxiv_2601_21594.summable_rpow_and_bdd_pairProdSum_of_memLp_tsum`: necessary $L^p$
  summability conditions for infinite series when `1 ≤ p ≤ 2`.

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Theorem 1.2 (lines 275--306) and proof
    (lines 639--661): `lpNorm_sum_rpow_le`, `lpNorm_sum_rpow_ge`.
  * Series criteria (lines 308--320): `lpNorm_sum_le_of_sum_rpow_le`,
    `memLp_tsum_of_summable_rpow_of_bdd_pairProdSum`,
    `summable_rpow_and_bdd_pairProdSum_of_memLp_tsum`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21594

section SequenceBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma memLp_finset_sum_range {p : ℝ} {n : ℕ} {f : ℕ → α → ℝ}
    (hf : ∀ j < n, MemLp (f j) (ENNReal.ofReal p) μ) :
    MemLp (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ := by
  induction n with
  | zero => simp [MemLp.zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

private lemma integrable_finset_sum_range {n : ℕ} {g : ℕ → α → ℝ}
    (hg : ∀ j < n, Integrable (g j) μ) :
    Integrable (fun x ↦ ∑ j ∈ Finset.range n, g j x) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)).add (hg n (Nat.lt_succ_self n))

private lemma integral_finset_sum_range {n : ℕ} {g : ℕ → α → ℝ}
    (hg : ∀ j < n, Integrable (g j) μ) :
    ∫ x, (∑ j ∈ Finset.range n, g j x) ∂μ = ∑ j ∈ Finset.range n, ∫ x, g j x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_finset_sum_range fun j hj ↦ hg j (Nat.lt_succ_of_lt hj))
      (hg n (Nat.lt_succ_self n)), ih fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)]

private lemma ae_nonneg_finset_sum_range {n : ℕ} {f : ℕ → α → ℝ}
    (hf_nn : ∀ j < n, ∀ᵐ x ∂μ, 0 ≤ f j x) :
    ∀ᵐ x ∂μ, 0 ≤ (∑ j ∈ Finset.range n, f j) x := by
  have hall : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range n, 0 ≤ f j x :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j hj ↦ hf_nn j (Finset.mem_range.mp hj)
  filter_upwards [hall] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg hx

private lemma memLp_pairProdSum {p : ℝ} (hp : 0 < p) {n : ℕ} {f : ℕ → α → ℝ}
    (hf : ∀ j < n, MemLp (f j) (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ := by
  induction n with
  | zero =>
    have hzero : (fun x ↦ pairProdSum 0 (fun j ↦ f j x)) = 0 := by ext; simp
    rw [hzero]
    exact MemLp.zero
  | succ n ih =>
    have hsucc : (fun x ↦ pairProdSum (n + 1) (fun j ↦ f j x)) =
        (fun x ↦ pairProdSum n (fun j ↦ f j x)) + (∑ j ∈ Finset.range n, f j) * f n := by
      ext x
      simp [pairProdSum_succ, Finset.sum_apply]
    rw [hsucc]
    have hS : MemLp (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ :=
      memLp_finset_sum_range fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hprod : MemLp ((∑ j ∈ Finset.range n, f j) * f n) (ENNReal.ofReal (p / 2)) μ :=
      memLp_mul_half hp hS (hf n (Nat.lt_succ_self n))
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add hprod

private lemma ae_nonneg_pairProdSum {n : ℕ} {f : ℕ → α → ℝ}
    (hf_nn : ∀ j < n, ∀ᵐ x ∂μ, 0 ≤ f j x) :
    ∀ᵐ x ∂μ, 0 ≤ pairProdSum n (fun j ↦ f j x) := by
  have hall : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range n, 0 ≤ f j x :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j hj ↦ hf_nn j (Finset.mem_range.mp hj)
  filter_upwards [hall] with x hx
  exact pairProdSum_nonneg fun j hj ↦ hx j (Finset.mem_range.mpr hj)

private lemma pairProdSum_le_sum_sq {n : ℕ} {a : ℕ → ℝ} (ha : ∀ j < n, 0 ≤ a j) :
    pairProdSum n a ≤ (∑ j ∈ Finset.range n, a j) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha_n : ∀ j < n, 0 ≤ a j := fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have hSn : 0 ≤ ∑ j ∈ Finset.range n, a j :=
      Finset.sum_nonneg fun j hj ↦ ha_n j (Finset.mem_range.mp hj)
    rw [pairProdSum_succ, Finset.sum_range_succ]
    nlinarith [ih ha_n]

private lemma sum_rpow_le_rpow_sum {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j < n, 0 ≤ a j) :
    ∑ j ∈ Finset.range n, a j ^ p ≤ (∑ j ∈ Finset.range n, a j) ^ p := by
  induction n with
  | zero => simp [show p ≠ 0 by linarith]
  | succ n ih =>
    have ha_n : ∀ j < n, 0 ≤ a j := fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have han : 0 ≤ a n := ha n (Nat.lt_succ_self n)
    have hSn : 0 ≤ ∑ j ∈ Finset.range n, a j :=
      Finset.sum_nonneg fun j hj ↦ ha_n j (Finset.mem_range.mp hj)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih ha_n, Real.add_rpow_le_rpow_add hSn han hp]

/-- **Upper $L^p$ inequality for finite sums of nonnegative functions (`2 ≤ p`).**
For nonnegative `f_0, ..., f_{n-1} ∈ L^p(μ)` with `2 ≤ p`,
`‖∑_{j < n} f_j‖_p^p ≤ ∑_{j < n} ‖f_j‖_p^p +`
`C_p ‖∑_{j < n} f_j‖_p^{p - 2} ‖∑_{i < j < n} f_i f_j‖_{p/2}`. -/
theorem lpNorm_sum_rpow_le {p : ℝ} (hp : 2 ≤ p) {n : ℕ} {f : ℕ → α → ℝ}
    (hf_mem : ∀ j < n, MemLp (f j) (ENNReal.ofReal p) μ)
    (hf_nn : ∀ j < n, ∀ᵐ x ∂μ, 0 ≤ f j x) :
    lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ^ p ≤
      (∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p) +
        cpConst p * lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ^ (p - 2) *
          lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ := by
  have hp0 : 0 < p := by linarith
  let S : α → ℝ := ∑ j ∈ Finset.range n, f j
  let P : α → ℝ := fun x ↦ pairProdSum n (fun j ↦ f j x)
  have hS_mem : MemLp S (ENNReal.ofReal p) μ := memLp_finset_sum_range hf_mem
  have hS_nn : ∀ᵐ x ∂μ, 0 ≤ S x := ae_nonneg_finset_sum_range hf_nn
  have hP_mem : MemLp P (ENNReal.ofReal (p / 2)) μ := memLp_pairProdSum hp0 hf_mem
  have hP_nn : ∀ᵐ x ∂μ, 0 ≤ P x := ae_nonneg_pairProdSum hf_nn
  have hall_nn : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range n, 0 ≤ f j x :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j hj ↦ hf_nn j (Finset.mem_range.mp hj)
  have hint_j : ∀ j < n, Integrable (fun x ↦ f j x ^ p) μ := fun j hj ↦ by
    have h1 := (hf_mem j hj).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr ((hf_nn j hj).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg hx]
  have hint_S : Integrable (fun x ↦ S x ^ p) μ := by
    have h1 := hS_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr (hS_nn.mono fun x hx ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg hx]
  have h_holder : Integrable (fun x ↦ S x ^ (p - 2) * P x) μ ∧
      ∫ x, S x ^ (p - 2) * P x ∂μ ≤
        lpNorm S (ENNReal.ofReal p) μ ^ (p - 2) * lpNorm P (ENNReal.ofReal (p / 2)) μ := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · have h22 : ENNReal.ofReal ((2 : ℝ) / 2) = 1 := by norm_num
      have hP_mem1 : MemLp P 1 μ := by rwa [h22] at hP_mem
      have hP_int : Integrable P μ := memLp_one_iff_integrable.1 hP_mem1
      have hP_eq : ∫ x, P x ∂μ = lpNorm P (ENNReal.ofReal (2 / 2)) μ := by
        have h1 := lpNorm_rpow_eq_integral_of_nonneg (r := 2 / 2) (by norm_num) hP_nn hP_mem
        simpa [show (2 : ℝ) / 2 = 1 by norm_num] using h1.symm
      refine ⟨by simpa using hP_int, ?_⟩
      simp [hP_eq]
    · have hp2 : 0 < p - 2 := sub_pos.2 hp_gt
      have h1_lt_p2 : 1 < p / (p - 2) := (one_lt_div hp2).mpr (by linarith)
      have hconj : (p / (p - 2)).HolderConjugate (p / 2) :=
        Real.holderConjugate_iff.mpr ⟨h1_lt_p2, by field_simp; ring⟩
      have hSp2_mem : MemLp (fun x ↦ S x ^ (p - 2)) (ENNReal.ofReal (p / (p - 2))) μ := by
        have hmem := hS_mem.norm_rpow_div (ENNReal.ofReal (p - 2))
        rw [ENNReal.toReal_ofReal hp2.le, ← ENNReal.ofReal_div_of_pos hp2] at hmem
        refine hmem.ae_eq (hS_nn.mono fun x hx ↦ ?_)
        dsimp only; rw [Real.norm_of_nonneg hx]
      have hSp2_nn : ∀ᵐ x ∂μ, 0 ≤ S x ^ (p - 2) := hS_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
      have hint_prod : Integrable (fun x ↦ S x ^ (p - 2) * P x) μ := by
        have hconj_e := hconj.ennrealOfReal
        exact memLp_one_iff_integrable.1 (hSp2_mem.fun_mul hP_mem)
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hSp2_nn hP_nn hSp2_mem hP_mem
      have hSp2_int : ∫ x, (S x ^ (p - 2)) ^ (p / (p - 2)) ∂μ = ∫ x, S x ^ p ∂μ := by
        refine integral_congr_ae (hS_nn.mono fun x hx ↦ ?_)
        dsimp only; rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hp2.ne']
      rw [hSp2_int, ← lpNorm_rpow_eq_integral_of_nonneg hp0 hS_nn hS_mem,
        ← lpNorm_rpow_eq_integral_of_nonneg (half_pos hp0) hP_nn hP_mem,
        ← Real.rpow_mul lpNorm_nonneg, mul_one_div, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ hp0.ne', ← Real.rpow_mul lpNorm_nonneg,
        mul_one_div_cancel (half_pos hp0).ne', Real.rpow_one] at hhold
      exact ⟨hint_prod, hhold⟩
  have hpoint : (fun x ↦ S x ^ p) ≤ᵐ[μ]
      fun x ↦ (∑ j ∈ Finset.range n, f j x ^ p) + cpConst p * (S x ^ (p - 2) * P x) := by
    filter_upwards [hall_nn] with x hx
    have h := rpow_sum_le_sum_rpow_add_cpConst hp fun j hj ↦ hx j (Finset.mem_range.mpr hj)
    simpa only [S, P, Finset.sum_apply, mul_assoc] using h
  have hint_rhs : Integrable
      (fun x ↦ (∑ j ∈ Finset.range n, f j x ^ p) + cpConst p * (S x ^ (p - 2) * P x)) μ :=
    (integrable_finset_sum_range hint_j).add (h_holder.1.const_mul (cpConst p))
  have hint_mono := integral_mono_ae hint_S hint_rhs hpoint
  rw [integral_add (integrable_finset_sum_range hint_j) (h_holder.1.const_mul (cpConst p)),
    integral_finset_sum_range hint_j, integral_const_mul] at hint_mono
  have hsum_norms : ∑ j ∈ Finset.range n, ∫ x, f j x ^ p ∂μ =
      ∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    exact (lpNorm_rpow_eq_integral_of_nonneg hp0 (hf_nn j hj') (hf_mem j hj')).symm
  have hcp_nn : 0 ≤ cpConst p := cpConst_nonneg hp0.le
  calc
    lpNorm S (ENNReal.ofReal p) μ ^ p = ∫ x, S x ^ p ∂μ :=
      lpNorm_rpow_eq_integral_of_nonneg hp0 hS_nn hS_mem
    _ ≤ (∑ j ∈ Finset.range n, ∫ x, f j x ^ p ∂μ) +
          cpConst p * ∫ x, S x ^ (p - 2) * P x ∂μ := hint_mono
    _ ≤ (∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p) +
          cpConst p * (lpNorm S (ENNReal.ofReal p) μ ^ (p - 2) *
            lpNorm P (ENNReal.ofReal (p / 2)) μ) := by
      rw [hsum_norms]; gcongr; exact h_holder.2
    _ = (∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p) +
          cpConst p * lpNorm S (ENNReal.ofReal p) μ ^ (p - 2) *
            lpNorm P (ENNReal.ofReal (p / 2)) μ := by ring

/-- **Lower $L^p$ inequality for finite sums of nonnegative functions (`1 ≤ p ≤ 2`).**
For nonnegative `f_0, ..., f_{n-1} ∈ L^p(μ)` with `1 ≤ p ≤ 2` and `∑_{j < n} f_j ≠ 0` a.e.,
`∑_{j < n} ‖f_j‖_p^p + ((2^p - 2)/2^{p-2}) ‖∑_{i < j < n} f_i f_j‖_{p/2} / ‖∑_{j < n} f_j‖_p^{2-p}`
`≤ ‖∑_{j < n} f_j‖_p^p`. -/
theorem lpNorm_sum_rpow_ge {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} {f : ℕ → α → ℝ}
    (hf_mem : ∀ j < n, MemLp (f j) (ENNReal.ofReal p) μ)
    (hf_nn : ∀ j < n, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hsum_ne : ∀ᵐ x ∂μ, ∑ j ∈ Finset.range n, f j x ≠ 0) :
    (∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p) +
        cpPrimeConst p *
          lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ /
          lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ^ (2 - p) ≤
      lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let S : α → ℝ := ∑ j ∈ Finset.range n, f j
  let P : α → ℝ := fun x ↦ pairProdSum n (fun j ↦ f j x)
  have hS_mem : MemLp S (ENNReal.ofReal p) μ := memLp_finset_sum_range hf_mem
  have hS_nn : ∀ᵐ x ∂μ, 0 ≤ S x := ae_nonneg_finset_sum_range hf_nn
  have hP_mem : MemLp P (ENNReal.ofReal (p / 2)) μ := memLp_pairProdSum hp0 hf_mem
  have hP_nn : ∀ᵐ x ∂μ, 0 ≤ P x := ae_nonneg_pairProdSum hf_nn
  have hall_nn : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range n, 0 ≤ f j x :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j hj ↦ hf_nn j (Finset.mem_range.mp hj)
  have hS_pos : ∀ᵐ x ∂μ, 0 < S x := by
    filter_upwards [hS_nn, hsum_ne] with x h0 hne
    have hne' : S x ≠ 0 := by simpa only [S, Finset.sum_apply] using hne
    exact lt_of_le_of_ne h0 hne'.symm
  have hint_j : ∀ j < n, Integrable (fun x ↦ f j x ^ p) μ := fun j hj ↦ by
    have h1 := (hf_mem j hj).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr ((hf_nn j hj).mono fun x hx ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg hx]
  have hint_S : Integrable (fun x ↦ S x ^ p) μ := by
    have h1 := hS_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr (hS_nn.mono fun x hx ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg hx]
  have hint_prod : Integrable (fun x ↦ P x * S x ^ (p - 2)) μ := by
    refine hint_S.mono' ((hP_mem.aestronglyMeasurable).mul
      (hS_mem.aemeasurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [hall_nn, hS_pos] with x hx hSx
    have hPx_nn : 0 ≤ P x := pairProdSum_nonneg fun j hj ↦ hx j (Finset.mem_range.mpr hj)
    have hPx_le : P x ≤ S x ^ 2 := by
      simpa only [P, S, Finset.sum_apply] using
        pairProdSum_le_sum_sq fun j hj ↦ hx j (Finset.mem_range.mpr hj)
    rw [Real.norm_of_nonneg (mul_nonneg hPx_nn (Real.rpow_nonneg hSx.le _))]
    calc
      P x * S x ^ (p - 2) ≤ S x ^ 2 * S x ^ (p - 2) := by gcongr
      _ = S x ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hSx]; congr 1; ring
  have hpoint : (fun x ↦ (∑ j ∈ Finset.range n, f j x ^ p) +
      cpPrimeConst p * (P x * S x ^ (p - 2))) ≤ᵐ[μ] fun x ↦ S x ^ p := by
    filter_upwards [hall_nn, hS_pos] with x hx hSx
    have h := rpow_sum_ge_sum_rpow_add_cpPrimeConst hp1 hp2
      (fun j hj ↦ hx j (Finset.mem_range.mpr hj))
      (by simpa only [S, Finset.sum_apply] using hSx.ne')
    have hneg : (∑ j ∈ Finset.range n, f j x) ^ (p - 2) =
        ((∑ j ∈ Finset.range n, f j x) ^ (2 - p))⁻¹ := by
      rw [← Real.rpow_neg (by simpa only [S, Finset.sum_apply] using hSx.le), neg_sub]
    dsimp only [S, P]
    rw [Finset.sum_apply, hneg, ← div_eq_mul_inv, ← mul_div_assoc]
    exact h
  have hint_mono := integral_mono_ae
    ((integrable_finset_sum_range hint_j).add (hint_prod.const_mul (cpPrimeConst p)))
    hint_S hpoint
  have hadd_eq : ∫ x, (∑ j ∈ Finset.range n, f j x ^ p) +
      cpPrimeConst p * (P x * S x ^ (p - 2)) ∂μ =
      (∑ j ∈ Finset.range n, ∫ x, f j x ^ p ∂μ) +
        cpPrimeConst p * ∫ x, P x * S x ^ (p - 2) ∂μ := by
    rw [integral_add (integrable_finset_sum_range hint_j) (hint_prod.const_mul (cpPrimeConst p)),
      integral_finset_sum_range hint_j, integral_const_mul]
  dsimp only [Pi.add_apply] at hint_mono
  rw [hadd_eq] at hint_mono
  have hsum_norms : ∑ j ∈ Finset.range n, ∫ x, f j x ^ p ∂μ =
      ∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    exact (lpNorm_rpow_eq_integral_of_nonneg hp0 (hf_nn j hj') (hf_mem j hj')).symm
  have hcp_nn : 0 ≤ cpPrimeConst p := cpPrimeConst_nonneg hp1
  rcases eq_or_lt_of_le hp1 with rfl | hp1_gt
  · simp only [cpPrimeConst_one, zero_mul, zero_div, add_zero] at hint_mono ⊢
    rw [← hsum_norms, lpNorm_rpow_eq_integral_of_nonneg hp0 hS_nn hS_mem]
    exact hint_mono
  rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
  · have hP_eq : ∫ x, P x ∂μ = lpNorm P (ENNReal.ofReal (2 / 2)) μ := by
      have h1 := lpNorm_rpow_eq_integral_of_nonneg (r := 2 / 2) (by norm_num) hP_nn hP_mem
      simpa [show (2 : ℝ) / 2 = 1 by norm_num] using h1.symm
    have hprod_eq : ∫ x, P x * S x ^ ((2 : ℝ) - 2) ∂μ = lpNorm P (ENNReal.ofReal (2 / 2)) μ := by
      simp [hP_eq]
    rw [← hsum_norms, lpNorm_rpow_eq_integral_of_nonneg hp0 hS_nn hS_mem, sub_self,
      Real.rpow_zero, div_one]
    dsimp only [S, P] at hint_mono hprod_eq ⊢
    simp only [Finset.sum_apply] at hint_mono hprod_eq ⊢
    rw [hprod_eq] at hint_mono
    linarith [hint_mono]
  · have hr0 : 0 < p / 2 := half_pos hp0
    have hr1 : p / 2 < 1 := by linarith
    have hq_eq : p / (p - 2) = (p / 2) / (p / 2 - 1) := by
      have hp2_ne : p - 2 ≠ 0 := by linarith
      have hr1_ne : p / 2 - 1 ≠ 0 := by linarith
      field_simp [hp2_ne, hr1_ne]
    have hv_pos : ∀ᵐ x ∂μ, 0 < S x ^ (p - 2) := hS_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
    have hvq_eq : (fun x ↦ (S x ^ (p - 2)) ^ (p / (p - 2))) =ᵐ[μ] fun x ↦ S x ^ p := by
      filter_upwards [hS_pos] with x hx
      rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ (by linarith : p - 2 ≠ 0)]
    have hvq_int : Integrable (fun x ↦ (S x ^ (p - 2)) ^ (p / (p - 2))) μ :=
      hint_S.congr hvq_eq.symm
    have hrev := integral_rpow_mul_integral_rpow_le_integral_mul hr0 hr1 hq_eq
      hP_mem.aestronglyMeasurable (hS_mem.aemeasurable.pow_const _).aestronglyMeasurable
      hP_nn hv_pos hint_prod hvq_int
    rw [integral_congr_ae hvq_eq, ← lpNorm_rpow_eq_integral_of_nonneg hr0 hP_nn hP_mem,
      ← lpNorm_rpow_eq_integral_of_nonneg hp0 hS_nn hS_mem,
      ← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hr0.ne', Real.rpow_one,
      ← Real.rpow_mul lpNorm_nonneg, mul_one_div, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hp0.ne'] at hrev
    have hterm : cpPrimeConst p * lpNorm P (ENNReal.ofReal (p / 2)) μ /
        lpNorm S (ENNReal.ofReal p) μ ^ (2 - p) ≤
        cpPrimeConst p * ∫ x, P x * S x ^ (p - 2) ∂μ := by
      rcases eq_or_lt_of_le (lpNorm_nonneg (f := S) (p := ENNReal.ofReal p) (μ := μ)) with
        hS0 | hS_norm_pos
      · rw [← hS0, Real.zero_rpow (by linarith : 2 - p ≠ 0), div_zero]
        exact mul_nonneg hcp_nn (integral_nonneg_of_ae (by
          filter_upwards [hP_nn, hS_nn] with x hPx hSx
          exact mul_nonneg hPx (Real.rpow_nonneg hSx _)))
      · have hden_pos : 0 < lpNorm S (ENNReal.ofReal p) μ ^ (2 - p) :=
          Real.rpow_pos_of_pos hS_norm_pos _
        rw [div_le_iff₀ hden_pos]
        calc
          cpPrimeConst p * lpNorm P (ENNReal.ofReal (p / 2)) μ
              = cpPrimeConst p * (lpNorm P (ENNReal.ofReal (p / 2)) μ *
                  (lpNorm S (ENNReal.ofReal p) μ ^ (p - 2) *
                    lpNorm S (ENNReal.ofReal p) μ ^ (2 - p))) := by
                rw [← Real.rpow_add hS_norm_pos, show p - 2 + (2 - p) = 0 by ring,
                  Real.rpow_zero, mul_one]
          _ = cpPrimeConst p * (lpNorm P (ENNReal.ofReal (p / 2)) μ *
                lpNorm S (ENNReal.ofReal p) μ ^ (p - 2)) *
                lpNorm S (ENNReal.ofReal p) μ ^ (2 - p) := by ring
          _ ≤ (cpPrimeConst p * ∫ x, P x * S x ^ (p - 2) ∂μ) *
                lpNorm S (ENNReal.ofReal p) μ ^ (2 - p) := by gcongr
    rw [← hsum_norms, lpNorm_rpow_eq_integral_of_nonneg hp0 hS_nn hS_mem]
    linarith [hint_mono, hterm]

/-- **Uniform $L^p$ bound for partial sums (`2 ≤ p`).**
If `∑_{j < n} ‖f_j‖_p^p ≤ A` and `‖∑_{i < j < n} f_i f_j‖_{p/2} ≤ B` with `0 ≤ A`, `0 ≤ B`,
then `‖∑_{j < n} f_j‖_p ≤ max 1 (A + C_p * B)`. -/
theorem lpNorm_sum_le_of_sum_rpow_le {p A B : ℝ} (hp : 2 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {n : ℕ} {f : ℕ → α → ℝ}
    (hf_mem : ∀ j < n, MemLp (f j) (ENNReal.ofReal p) μ)
    (hf_nn : ∀ j < n, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hsumA : ∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p ≤ A)
    (hpairB : lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ ≤ B) :
    lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ≤ max 1 (A + cpConst p * B) := by
  let X : ℝ := lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ
  have hX_nn : 0 ≤ X := lpNorm_nonneg
  rcases le_total X 1 with hX1 | h1X
  · exact hX1.trans (le_max_left _ _)
  · have hX_pos : 0 < X := zero_lt_one.trans_le h1X
    have hcp_nn : 0 ≤ cpConst p := cpConst_nonneg (by linarith)
    have hmain := lpNorm_sum_rpow_le hp hf_mem hf_nn
    have hXp_le : X ^ p ≤ A + cpConst p * B * X ^ (p - 1) := by
      have h1 : X ^ (p - 2) ≤ X ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
      have h2 : cpConst p * X ^ (p - 2) *
          lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ ≤
          cpConst p * B * X ^ (p - 1) := by
        calc
          cpConst p * X ^ (p - 2) *
              lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ
              ≤ cpConst p * X ^ (p - 2) * B := by gcongr
          _ = cpConst p * B * X ^ (p - 2) := by ring
          _ ≤ cpConst p * B * X ^ (p - 1) := by gcongr
      dsimp only [X] at hmain ⊢
      linarith [hmain, hsumA, h2]
    have h1_le_Xp1 : 1 ≤ X ^ (p - 1) := Real.one_le_rpow h1X (by linarith)
    have hXp_le' : X ^ p ≤ (A + cpConst p * B) * X ^ (p - 1) := by
      have hA_le : A ≤ A * X ^ (p - 1) := le_mul_of_one_le_right hA h1_le_Xp1
      linarith [hXp_le, hA_le, show (A + cpConst p * B) * X ^ (p - 1) =
        A * X ^ (p - 1) + cpConst p * B * X ^ (p - 1) by ring]
    have hXp_eq : X ^ p = X * X ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hX_pos, Real.rpow_one]
    have hXp1_pos : 0 < X ^ (p - 1) := Real.rpow_pos_of_pos hX_pos _
    have hX_le : X ≤ A + cpConst p * B := by
      rw [hXp_eq] at hXp_le'
      exact le_of_mul_le_mul_right hXp_le' hXp1_pos
    exact hX_le.trans (le_max_right _ _)

/-- **Sufficient $L^p$ convergence criterion for infinite series (`2 ≤ p`).**
If `(f_j)_{j ∈ ℕ}` is a sequence of nonnegative functions in `L^p(μ)` (`2 ≤ p`) with
`∑_{j=0}^∞ ‖f_j‖_p^p < ∞` and `sup_n ‖∑_{i < j < n} f_i f_j‖_{p/2} ≤ B`, then `∑' j, f_j` is
well-defined almost everywhere and belongs to `L^p(μ)`. -/
theorem memLp_tsum_of_summable_rpow_of_bdd_pairProdSum {p B : ℝ} (hp : 2 ≤ p)
    {f : ℕ → α → ℝ} (hf_mem : ∀ j, MemLp (f j) (ENNReal.ofReal p) μ)
    (hf_nn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hsumm : Summable fun j ↦ lpNorm (f j) (ENNReal.ofReal p) μ ^ p)
    (hbdd : ∀ n, lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ ≤ B) :
    (∀ᵐ x ∂μ, Summable fun j ↦ f j x) ∧
      MemLp (fun x ↦ ∑' j, f j x) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  let A : ℝ := ∑' j, lpNorm (f j) (ENNReal.ofReal p) μ ^ p
  let M : ℝ := max 1 (A + cpConst p * max 0 B)
  have hA_nn : 0 ≤ A := tsum_nonneg fun _ ↦ Real.rpow_nonneg lpNorm_nonneg _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_unif : ∀ n, lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ≤ M := fun n ↦ by
    refine (lpNorm_sum_le_of_sum_rpow_le hp hA_nn (le_max_left 0 B)
      (fun j _ ↦ hf_mem j) (fun j _ ↦ hf_nn j) ?_ ((hbdd n).trans (le_max_right 0 B)))
    exact hsumm.sum_le_tsum (Finset.range n) fun _ _ ↦ Real.rpow_nonneg lpNorm_nonneg _
  let g : ℕ → α → ℝ≥0∞ := fun n x ↦ (∑ j ∈ Finset.range n, ENNReal.ofReal (f j x)) ^ p
  have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n ↦ by
    refine AEMeasurable.pow_const ?_ p
    exact Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦
      (hf_mem j).aemeasurable.ennreal_ofReal
  have hg_mono : Monotone g := fun m n hmn x ↦ by
    dsimp only [g]
    exact ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le
  have hg_bound : ∀ n, ∫⁻ x, g n x ∂μ ≤ ENNReal.ofReal (M ^ p) := fun n ↦ by
    let S_n : α → ℝ := ∑ j ∈ Finset.range n, f j
    have hSn_mem : MemLp S_n (ENNReal.ofReal p) μ := memLp_finset_sum_range fun j _ ↦ hf_mem j
    have hSn_nn : ∀ᵐ x ∂μ, 0 ≤ S_n x := ae_nonneg_finset_sum_range fun j _ ↦ hf_nn j
    have hall_nn : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range n, 0 ≤ f j x :=
      ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j _ ↦ hf_nn j
    have hg_ae : g n =ᵐ[μ] fun x ↦ ENNReal.ofReal (S_n x ^ p) := by
      filter_upwards [hall_nn, hSn_nn] with x hx hSx
      have hsum_ofReal : ∑ j ∈ Finset.range n, ENNReal.ofReal (f j x) = ENNReal.ofReal (S_n x) := by
        rw [← ENNReal.ofReal_sum_of_nonneg hx]
        simp [S_n, Finset.sum_apply]
      dsimp only [g]
      rw [hsum_ofReal, ENNReal.ofReal_rpow_of_nonneg hSx hp0.le]
    have hint_Sn : Integrable (fun x ↦ S_n x ^ p) μ := by
      have h1 := hSn_mem.integrable_norm_rpow hP0 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      refine h1.congr (hSn_nn.mono fun x hx ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg hx]
    have hlint_eq : ∫⁻ x, g n x ∂μ = ENNReal.ofReal (∫ x, S_n x ^ p ∂μ) := by
      rw [lintegral_congr_ae hg_ae, ← ofReal_integral_eq_lintegral_ofReal hint_Sn
        (hSn_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)]
    rw [hlint_eq, ← lpNorm_rpow_eq_integral_of_nonneg hp0 hSn_nn hSn_mem]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow lpNorm_nonneg (h_unif n) hp0.le)
  have hsup_lt : ∫⁻ x, ⨆ n, g n x ∂μ < ⊤ := by
    rw [lintegral_iSup' hg_meas (ae_of_all _ fun _ m n hmn ↦ hg_mono hmn _)]
    exact lt_of_le_of_lt (iSup_le hg_bound) ENNReal.ofReal_lt_top
  have hsup_ae_lt : ∀ᵐ x ∂μ, (⨆ n, g n x) < ⊤ := ae_lt_top' (AEMeasurable.iSup hg_meas) hsup_lt.ne
  have hall_j_nn : ∀ᵐ x ∂μ, ∀ j, 0 ≤ f j x := ae_all_iff.mpr hf_nn
  have h_tsum_ne_top : ∀ᵐ x ∂μ, (∑' j, ENNReal.ofReal (f j x)) ≠ ⊤ := by
    filter_upwards [hsup_ae_lt] with x hx htop
    have hsup_eq : (⨆ n, g n x) = ⊤ := by
      have hlim : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal (f j x)) atTop
          (𝓝 (∑' j, ENNReal.ofReal (f j x))) := ENNReal.tendsto_nat_tsum _
      rw [htop] at hlim
      have hlim_pow : Tendsto (fun n ↦ g n x) atTop (𝓝 ⊤) := by
        have hcont := (ENNReal.continuous_rpow_const (y := p)).tendsto ⊤
        rw [ENNReal.top_rpow_of_pos hp0] at hcont
        exact hcont.comp hlim
      exact le_antisymm le_top (le_of_tendsto' hlim_pow fun n ↦ le_iSup (fun m ↦ g m x) n)
    rw [hsup_eq] at hx
    exact lt_irrefl ⊤ hx
  have h_summ_ae : ∀ᵐ x ∂μ, Summable fun j ↦ f j x := by
    filter_upwards [hall_j_nn, h_tsum_ne_top] with x hx hne
    refine summable_of_sum_range_le (c := (∑' j, ENNReal.ofReal (f j x)).toReal) hx fun n ↦ ?_
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, f j x := Finset.sum_nonneg fun j _ ↦ hx j
    have hsum_eq : ENNReal.ofReal (∑ j ∈ Finset.range n, f j x) =
        ∑ j ∈ Finset.range n, ENNReal.ofReal (f j x) :=
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hx j
    rw [← ENNReal.toReal_ofReal hsum_nn, hsum_eq]
    exact ENNReal.toReal_mono hne (sum_le_tsum (Finset.range n))
  have h_meas : AEStronglyMeasurable (fun x ↦ ∑' j, f j x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun n ↦ ∑ j ∈ Finset.range n, f j)
      (fun n ↦ (memLp_finset_sum_range fun j _ ↦ hf_mem j).aestronglyMeasurable) ?_
    filter_upwards [h_summ_ae] with x hsum
    simpa only [Finset.sum_apply] using hsum.hasSum.tendsto_sum_nat
  have h_enorm_ae : (fun x ↦ ‖∑' j, f j x‖ₑ ^ p) =ᵐ[μ] fun x ↦ ⨆ n, g n x := by
    filter_upwards [hall_j_nn, h_summ_ae] with x hx hsum
    have htsum_nn : 0 ≤ ∑' j, f j x := tsum_nonneg hx
    have hofReal_tsum : ENNReal.ofReal (∑' j, f j x) = ∑' j, ENNReal.ofReal (f j x) :=
      ENNReal.ofReal_tsum_of_nonneg hx hsum
    have hlim : Tendsto (fun n ↦ g n x) atTop (𝓝 ((∑' j, ENNReal.ofReal (f j x)) ^ p)) := by
      have h1 : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal (f j x)) atTop
          (𝓝 (∑' j, ENNReal.ofReal (f j x))) := ENNReal.tendsto_nat_tsum _
      exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
    have hmono_x : Monotone (fun n ↦ g n x) := fun m n hmn ↦ hg_mono hmn x
    rw [Real.eNorm_eq_ofReal htsum_nn, hofReal_tsum,
      tendsto_nhds_unique hlim (tendsto_atTop_iSup hmono_x)]
  have h_lt_top : eLpNorm (fun x ↦ ∑' j, f j x) (ENNReal.ofReal p) μ < ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top h_meas,
      ENNReal.toReal_ofReal hp0.le, lintegral_congr_ae h_enorm_ae]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hp0.le) hsup_lt.ne
  exact ⟨h_summ_ae, h_lt_top⟩

/-- **Necessary $L^p$ conditions for infinite series (`1 ≤ p ≤ 2`).**
If `(f_j)_{j ∈ ℕ}` is a sequence of nonnegative functions whose sum `F(x) = ∑' j, f_j(x)` exists
almost everywhere and belongs to `L^p(μ)` (`1 ≤ p ≤ 2`), then `∑_{j=0}^∞ ‖f_j‖_p^p < ∞` and
`‖∑_{i < j < n} f_i f_j‖_{p/2} ≤ ‖F‖_p^2` for every `n`. -/
theorem summable_rpow_and_bdd_pairProdSum_of_memLp_tsum {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {f : ℕ → α → ℝ} (hf_meas : ∀ j, AEStronglyMeasurable (f j) μ)
    (hf_nn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hsumm_ae : ∀ᵐ x ∂μ, Summable fun j ↦ f j x)
    (hF_mem : MemLp (fun x ↦ ∑' j, f j x) (ENNReal.ofReal p) μ) :
    Summable (fun j ↦ lpNorm (f j) (ENNReal.ofReal p) μ ^ p) ∧
      ∀ n, lpNorm (fun x ↦ pairProdSum n (fun j ↦ f j x)) (ENNReal.ofReal (p / 2)) μ ≤
        lpNorm (fun x ↦ ∑' j, f j x) (ENNReal.ofReal p) μ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have _ := hp2
  let F : α → ℝ := fun x ↦ ∑' j, f j x
  have hall_nn : ∀ᵐ x ∂μ, ∀ j, 0 ≤ f j x := ae_all_iff.mpr hf_nn
  have hF_nn : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [hall_nn] with x hx
    exact tsum_nonneg hx
  have hf_mem : ∀ j, MemLp (f j) (ENNReal.ofReal p) μ := fun j ↦ by
    refine hF_mem.mono' (hf_meas j) ?_
    filter_upwards [hall_nn, hsumm_ae] with x hx hsum
    rw [Real.norm_of_nonneg (hx j)]
    exact hsum.le_tsum j fun k _ ↦ hx k
  have hpart_le : ∀ n, lpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ≤
      lpNorm F (ENNReal.ofReal p) μ := fun n ↦ by
    have h_ae : ∀ᵐ x ∂μ, ‖(∑ j ∈ Finset.range n, f j) x‖ ≤ ‖F x‖ := by
      filter_upwards [hall_nn, hsumm_ae] with x hx hsum
      rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hx j),
        Real.norm_of_nonneg (tsum_nonneg hx)]
      exact hsum.sum_le_tsum (Finset.range n) fun k _ ↦ hx k
    have h_elp : eLpNorm (∑ j ∈ Finset.range n, f j) (ENNReal.ofReal p) μ ≤
        eLpNorm F (ENNReal.ofReal p) μ :=
      eLpNorm_mono_ae (memLp_finset_sum_range fun j _ ↦ hf_mem j).aestronglyMeasurable h_ae
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hF_mem.eLpNorm_ne_top h_elp
  have hsum_rpow : Summable fun j ↦ lpNorm (f j) (ENNReal.ofReal p) μ ^ p := by
    refine summable_of_sum_range_le (c := lpNorm F (ENNReal.ofReal p) μ ^ p)
      (fun _ ↦ Real.rpow_nonneg lpNorm_nonneg _) fun n ↦ ?_
    let S_n : α → ℝ := ∑ j ∈ Finset.range n, f j
    have hSn_mem : MemLp S_n (ENNReal.ofReal p) μ := memLp_finset_sum_range fun j _ ↦ hf_mem j
    have hSn_nn : ∀ᵐ x ∂μ, 0 ≤ S_n x := ae_nonneg_finset_sum_range fun j _ ↦ hf_nn j
    have hint_j : ∀ j < n, Integrable (fun x ↦ f j x ^ p) μ := fun j _ ↦ by
      have h1 := (hf_mem j).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      refine h1.congr ((hf_nn j).mono fun x hx ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg hx]
    have hint_Sn : Integrable (fun x ↦ S_n x ^ p) μ := by
      have h1 := hSn_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      refine h1.congr (hSn_nn.mono fun x hx ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg hx]
    have hpoint : (fun x ↦ ∑ j ∈ Finset.range n, f j x ^ p) ≤ᵐ[μ] fun x ↦ S_n x ^ p := by
      filter_upwards [hall_nn] with x hx
      simpa only [S_n, Finset.sum_apply] using sum_rpow_le_rpow_sum hp1 fun j _ ↦ hx j
    have hmono := integral_mono_ae (integrable_finset_sum_range hint_j) hint_Sn hpoint
    rw [integral_finset_sum_range hint_j] at hmono
    have hsum_eq : ∑ j ∈ Finset.range n, ∫ x, f j x ^ p ∂μ =
        ∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (lpNorm_rpow_eq_integral_of_nonneg hp0 (hf_nn j) (hf_mem j)).symm
    calc
      ∑ j ∈ Finset.range n, lpNorm (f j) (ENNReal.ofReal p) μ ^ p
          = ∑ j ∈ Finset.range n, ∫ x, f j x ^ p ∂μ := hsum_eq.symm
      _ ≤ ∫ x, S_n x ^ p ∂μ := hmono
      _ = lpNorm S_n (ENNReal.ofReal p) μ ^ p :=
        (lpNorm_rpow_eq_integral_of_nonneg hp0 hSn_nn hSn_mem).symm
      _ ≤ lpNorm F (ENNReal.ofReal p) μ ^ p :=
        Real.rpow_le_rpow lpNorm_nonneg (hpart_le n) hp0.le
  refine ⟨hsum_rpow, fun n ↦ ?_⟩
  let P : α → ℝ := fun x ↦ pairProdSum n (fun j ↦ f j x)
  have hP_mem : MemLp P (ENNReal.ofReal (p / 2)) μ := memLp_pairProdSum hp0 fun j _ ↦ hf_mem j
  have hP_nn : ∀ᵐ x ∂μ, 0 ≤ P x := ae_nonneg_pairProdSum fun j _ ↦ hf_nn j
  have hF2_mem : MemLp (fun x ↦ F x ^ 2) (ENNReal.ofReal (p / 2)) μ := by
    simpa only [sq] using memLp_mul_half hp0 hF_mem hF_mem
  have hP_le_F2 : lpNorm P (ENNReal.ofReal (p / 2)) μ ≤
      lpNorm (fun x ↦ F x ^ 2) (ENNReal.ofReal (p / 2)) μ := by
    have h_ae : ∀ᵐ x ∂μ, ‖P x‖ ≤ ‖F x ^ 2‖ := by
      filter_upwards [hall_nn, hsumm_ae, hP_nn] with x hx hsum hPx
      rw [Real.norm_of_nonneg hPx, Real.norm_of_nonneg (sq_nonneg _)]
      calc
        P x ≤ (∑ j ∈ Finset.range n, f j x) ^ 2 := pairProdSum_le_sum_sq fun j _ ↦ hx j
        _ ≤ F x ^ 2 := by
          have h1 : ∑ j ∈ Finset.range n, f j x ≤ F x :=
            hsum.sum_le_tsum (Finset.range n) fun k _ ↦ hx k
          have h2 : 0 ≤ ∑ j ∈ Finset.range n, f j x := Finset.sum_nonneg fun j _ ↦ hx j
          nlinarith
    have h_elp : eLpNorm P (ENNReal.ofReal (p / 2)) μ ≤
        eLpNorm (fun x ↦ F x ^ 2) (ENNReal.ofReal (p / 2)) μ :=
      eLpNorm_mono_ae hP_mem.aestronglyMeasurable h_ae
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hF2_mem.eLpNorm_ne_top h_elp
  have hF2_norm : lpNorm (fun x ↦ F x ^ 2) (ENNReal.ofReal (p / 2)) μ =
      lpNorm F (ENNReal.ofReal p) μ ^ 2 := by
    have h_ae : (fun x ↦ F x ^ (2 : ℝ)) =ᵐ[μ] fun x ↦ ‖F x‖ ^ (2 : ℝ) :=
      hF_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx]
    have h_rpow : (fun x ↦ F x ^ 2) = fun x ↦ F x ^ (2 : ℝ) := by
      ext x; exact (Real.rpow_two (F x)).symm
    rw [h_rpow, ← toReal_eLpNorm, eLpNorm_congr_ae h_ae,
      eLpNorm_norm_rpow F hF_mem.aestronglyMeasurable zero_lt_two,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ p / 2), div_mul_cancel₀ _ two_ne_zero,
      ← ENNReal.toReal_rpow, toReal_eLpNorm, Real.rpow_two]
  exact hP_le_F2.trans_eq hF2_norm

end SequenceBounds

end Papers.arxiv_2601_21594

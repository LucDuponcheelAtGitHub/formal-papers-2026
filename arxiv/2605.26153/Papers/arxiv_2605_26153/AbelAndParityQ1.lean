module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26153.Basic
public import Papers.arxiv_2605_26153.TrigExpansions

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Abel Summation Criterion and Parity-Based Divergence for `q = 1`

This module formalizes the Abel summation convergence/evaluation criterion for finite cosine
polynomials divided by `x`, together with the even-`p` divergence theorems for `q = 1` in
`arXiv:2605.26153v2`:

- **Abel summation criterion** (`hasImproperIntegralIoi_cosPoly_div_of_zero`,
  `improperIntegrableIoi_cosPoly_div_iff`): for `f(x) = a₀ + ∑_{i=1}^t b_i cos(d_i x)` with
  `f(0) = 0` and `d_i ≠ 0`, `∫_0^∞ f(x)/x dx` converges if and only if `a₀ = 0`, in which case
  it equals `∑_{k=1}^{t-1} S_k log(|d_{k+1}| / |d_k|)`.
- **Theorem 3.1 (`thm3.1`)**: For even `p ≥ 1` and `|α| ≠ |β|`, `𝓘_{p, 1}(α, β)` diverges.
- **Theorem 6.2 (`sec6`, `q = 1`)**: For `p ≥ 1` and `|α| ≠ |β|`, `𝓚_{p, 1}(α, β)` converges if
  and only if `p` is odd.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped BigOperators Topology

namespace Papers.arxiv_2605_26153

/-! ### Section 1: Abel summation criterion for `q = 1` cosine polynomials -/

/-- Partial sums `S_k = a₀ + ∑_{i < k} b_i` for Abel summation of a finite cosine polynomial. -/
def abelPartialSum {t : ℕ} (a₀ : ℝ) (b : Fin t → ℝ) : ℕ → ℝ
  | 0 => a₀
  | k + 1 => if hk : k < t then abelPartialSum a₀ b k + b ⟨k, hk⟩ else abelPartialSum a₀ b k

/-- Closed-form filter representation of `abelPartialSum a₀ b m`. -/
theorem abelPartialSum_eq_sum_filter {t : ℕ} (a₀ : ℝ) (b : Fin t → ℝ) (m : ℕ) :
    abelPartialSum a₀ b m = a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < m), b i := by
  induction m with
  | zero => simp [abelPartialSum]
  | succ m ih =>
    simp only [abelPartialSum, ih]
    split_ifs with hm
    · have hfilt : Finset.univ.filter (fun i : Fin t ↦ i.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin t ↦ i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]; ring
    · have hfilt : Finset.univ.filter (fun i : Fin t ↦ i.val < m + 1) =
          Finset.univ.filter (fun i : Fin t ↦ i.val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt]

private lemma abelPartialSum_top {t : ℕ} (a₀ : ℝ) (b : Fin t → ℝ) :
    abelPartialSum a₀ b t = a₀ + ∑ i : Fin t, b i := by
  rw [abelPartialSum_eq_sum_filter, Finset.filter_true_of_mem fun i _ ↦ i.isLt]

private lemma abel_cos_poly_identity {m : ℕ} (a₀ : ℝ) (b d : Fin (m + 1) → ℝ)
    (hsum0 : a₀ + ∑ i : Fin (m + 1), b i = 0) (x : ℝ) :
    a₀ + ∑ i : Fin (m + 1), b i * Real.cos (d i * x) =
      a₀ * (1 - Real.cos (d ⟨0, Nat.zero_lt_succ m⟩ * x)) +
        ∑ k : Fin m, abelPartialSum a₀ b (k.val + 1) *
          (Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) -
            Real.cos (d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * x)) := by
  let S := abelPartialSum a₀ b
  have hS_step : ∀ k (hk : k < m + 1), b ⟨k, hk⟩ = S (k + 1) - S k := fun k hk ↦ by
    have h1 : S (k + 1) = S k + b ⟨k, hk⟩ := by simp [S, abelPartialSum, hk]
    linarith
  have hS_top : S (m + 1) = 0 := by simpa [S, abelPartialSum_top] using hsum0
  rw [Fin.sum_univ_succ]
  have hb0 : b 0 = S 1 - a₀ := hS_step 0 (Nat.zero_lt_succ m)
  have hbsucc : ∀ k : Fin m, b k.succ = S (k.val + 2) - S (k.val + 1) := fun k ↦
    hS_step (k.val + 1) (Nat.succ_lt_succ k.isLt)
  simp_rw [hbsucc]; rw [hb0]
  have hsplit : ∑ k : Fin m, (S (k.val + 2) - S (k.val + 1)) * Real.cos (d k.succ * x) =
      (∑ k : Fin m, S (k.val + 2) * Real.cos (d k.succ * x)) -
        ∑ k : Fin m, S (k.val + 1) * Real.cos (d k.succ * x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hshift : S 1 * Real.cos (d 0 * x) +
      ∑ k : Fin m, S (k.val + 2) * Real.cos (d k.succ * x) =
      ∑ k : Fin m, S (k.val + 1) * Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) := by
    have h1 := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ S (i.val + 1) * Real.cos (d i * x))
    have h2 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ S (i.val + 1) * Real.cos (d i * x))
    simp only [Fin.val_zero, zero_add, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      hS_top, zero_mul, add_zero] at h1 h2
    exact h1.symm.trans h2
  have hrhs_split : ∑ k : Fin m, S (k.val + 1) *
      (Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) -
        Real.cos (d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * x)) =
      (∑ k : Fin m, S (k.val + 1) * Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x)) -
        ∑ k : Fin m, S (k.val + 1) * Real.cos (d k.succ * x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change S (k.val + 1) * (Real.cos (d ⟨k.val, _⟩ * x) - Real.cos (d k.succ * x)) = _; ring
  rw [hsplit, hrhs_split, ← hshift]; change _ = a₀ * (1 - Real.cos (d 0 * x)) + _; ring

private lemma not_improperIntegrableIoi_one_sub_cos_div {c : ℝ} (hc : c ≠ 0) :
    ¬ ImproperIntegrableIoi (fun x ↦ (1 - Real.cos (c * x)) / x) := by
  rintro ⟨I, hI⟩
  have hcpos : 0 < |c| := abs_pos.2 hc
  have hcos_abs : ∀ x : ℝ, Real.cos (c * x) = Real.cos (|c| * x) := fun x ↦ by
    rcases le_total 0 c with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, neg_mul]
  let g : ℝ → ℝ := fun x ↦ (1 - Real.cos (c * x)) / x
  have hloc : LocallyIntegrableOn g (Ioi (0 : ℝ)) :=
    (by fun_prop (disch := intro x hx; exact ne_of_gt hx) :
      ContinuousOn g (Ioi (0 : ℝ))).locallyIntegrableOn measurableSet_Ioi
  have hint0 : IntegrableOn g (Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := |c|) (hs := by simp)).mono'
      (hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hbd : |1 - Real.cos (c * x)| ≤ |c| * x := by
      simpa [abs_mul, abs_of_pos hx.1] using Real.abs_cos_sub_cos_le 0 (c * x)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx.1]
    exact (div_le_div_of_nonneg_right hbd hx.1.le).trans_eq (mul_div_cancel_right₀ _ hx.1.ne')
  have htop := (hasImproperIntegralIoi_iff_tendsto_atTop hloc hint0).mp hI
  have hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ g x := fun x hx ↦
    div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) hx.le
  have hi : ∀ u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable g volume u v := fun u v hu huv ↦
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le huv]; fun_prop (disch := intro x hx; exact ne_of_gt (lt_of_lt_of_le hu hx.1)))
  have hstep : ∀ n : ℕ, 1 / (2 * (n + 2 : ℝ)) ≤
      ∫ x in ((2 * Real.pi * (n + 1)) / |c|)..((2 * Real.pi * (n + 2)) / |c|), g x := by
    intro n
    let L : ℝ := (2 * Real.pi * (n + 1)) / |c|
    let U : ℝ := (2 * Real.pi * (n + 2)) / |c|
    let a : ℝ := (2 * Real.pi * (n + 1) + Real.pi / 2) / |c|
    let b : ℝ := (2 * Real.pi * (n + 1) + 3 * Real.pi / 2) / |c|
    have hpi : 0 < Real.pi := Real.pi_pos
    have hL0 : 0 < L := by positivity
    have hLa : L ≤ a := div_le_div_of_nonneg_right (by linarith) hcpos.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hcpos.le
    have hbU : b ≤ U := div_le_div_of_nonneg_right (by linarith) hcpos.le
    have ha0 : 0 < a := lt_of_lt_of_le hL0 hLa
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have hsplit1 : ∫ x in L..U, g x =
        (∫ x in L..a, g x) + (∫ x in a..b, g x) + ∫ x in b..U, g x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi L b hL0 (hLa.trans hab))
        (hi b U hb0 hbU),
        ← intervalIntegral.integral_add_adjacent_intervals (hi L a hL0 hLa) (hi a b ha0 hab)]
    have hnon1 : 0 ≤ ∫ x in L..a, g x :=
      intervalIntegral.integral_nonneg hLa fun x hx ↦ hnonneg x (lt_of_lt_of_le hL0 hx.1)
    have hnon3 : 0 ≤ ∫ x in b..U, g x :=
      intervalIntegral.integral_nonneg hbU fun x hx ↦ hnonneg x (lt_of_lt_of_le hb0 hx.1)
    have hmid : 1 / (2 * (n + 2 : ℝ)) ≤ ∫ x in a..b, g x := by
      have hconst : ∫ _ in a..b, (|c| / (2 * Real.pi * (n + 2 : ℝ))) = 1 / (2 * (n + 2 : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show b - a = Real.pi / |c| by dsimp [a, b]; ring]
        have hpi_ne : Real.pi ≠ 0 := hpi.ne'; have hc_ne : |c| ≠ 0 := hcpos.ne'
        have hn_ne : (n + 2 : ℝ) ≠ 0 := by positivity
        field_simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi a b ha0 hab)
        fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_of_lt_of_le ha0 hx.1
      have hcos_nonpos : Real.cos (c * x) ≤ 0 := by
        rw [hcos_abs, ← Real.cos_sub_nat_mul_two_pi (|c| * x) (n + 1)]
        have h1 := (div_le_iff₀' hcpos).mp hx.1
        have h2 := (le_div_iff₀' hcpos).mp hx.2
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by push_cast; linarith)
          (by push_cast; linarith)
      have hU_eq : |c| / (2 * Real.pi * (n + 2 : ℝ)) = 1 / U := by
        dsimp [U]; have hc_ne : |c| ≠ 0 := hcpos.ne'; have hpi_ne : Real.pi ≠ 0 := hpi.ne'
        have hn_ne : (n + 2 : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hU_eq]
      exact (one_div_le_one_div_of_le hx_pos (hx.2.trans hbU)).trans
        (div_le_div_of_nonneg_right (by linarith) hx_pos.le)
    linarith
  let R₀ : ℝ := 2 * Real.pi / |c|
  have hR₀_pos : 0 < R₀ := by positivity
  have hsum_bd : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 / (2 * (n + 2 : ℝ)))) ≤
      ∫ x in R₀..((2 * Real.pi * (N + 1)) / |c|), g x := by
    intro N; induction N with
    | zero =>
      rw [show (2 * Real.pi * ((0 : ℕ) + 1)) / |c| = R₀ by dsimp [R₀]; ring,
        Finset.range_zero, Finset.sum_empty, intervalIntegral.integral_same]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      let R₁ : ℝ := (2 * Real.pi * (N + 1)) / |c|; let R₂ : ℝ := (2 * Real.pi * (N + 2)) / |c|
      have hR₀₁ : R₀ ≤ R₁ := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hcpos.le
      have hR₁₂ : R₁ ≤ R₂ := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hcpos.le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hi R₀ R₁ hR₀_pos hR₀₁) (hi R₁ R₂ (lt_of_lt_of_le hR₀_pos hR₀₁) hR₁₂)
      rw [show (2 * Real.pi * ((N + 1 : ℕ) + 1)) / |c| = R₂ by dsimp [R₂]; push_cast; ring,
        ← hsplit]
      have hst := hstep N; dsimp [R₁, R₂] at hst ⊢; linarith
  have hharm : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 / (2 * (n + 2 : ℝ)))) atTop atTop := by
    have hmul : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) *
        ((∑ i ∈ Finset.range (N + 1), (1 / (i + 1 : ℝ))) - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
          tendsto_const_nhds)
    refine hmul.congr fun N ↦ ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn1 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn2 : 2 * ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hR_top : Tendsto (fun N : ℕ ↦ (2 * Real.pi * (N + 1)) / |c|) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (show 0 < 2 * Real.pi / |c| by positivity)
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))).congr
      fun N ↦ by simp only [div_eq_mul_inv]; ring
  have hlim_seq : Tendsto (fun N : ℕ ↦ ∫ x in R₀..((2 * Real.pi * (N + 1)) / |c|), g x)
      atTop (𝓝 (I - ∫ x in (0 : ℝ)..R₀, g x)) := by
    have hsplit_top : ∀ᶠ N : ℕ in atTop,
        ∫ x in R₀..((2 * Real.pi * (N + 1)) / |c|), g x =
          (∫ x in (0 : ℝ)..((2 * Real.pi * (N + 1)) / |c|), g x) - ∫ x in (0 : ℝ)..R₀, g x := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hR₀N : R₀ ≤ (2 * Real.pi * (N + 1)) / |c| :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hcpos.le
      have hi0R₀ : IntervalIntegrable g volume 0 R₀ := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_pos.le).mpr ?_
        have hsub : Ioc (0 : ℝ) R₀ ⊆ Ioc 0 1 ∪ Icc 1 (max 1 R₀) := fun x hx ↦
          (le_or_gt x 1).elim (fun h ↦ Or.inl ⟨hx.1, h⟩)
            (fun h ↦ Or.inr ⟨h.le, hx.2.trans (le_max_right 1 R₀)⟩)
        exact (hint0.union (hloc.integrableOn_compact_subset
          ((Icc_subset_Ioi_iff (le_max_left 1 R₀)).2 zero_lt_one) isCompact_Icc)).mono_set hsub
      linarith [intervalIntegral.integral_add_adjacent_intervals hi0R₀ (hi R₀ _ hR₀_pos hR₀N)]
    rw [tendsto_congr' hsplit_top]
    exact (htop.comp hR_top).sub tendsto_const_nhds
  exact not_tendsto_atTop_of_tendsto_nhds hlim_seq (tendsto_atTop_mono hsum_bd hharm)

private lemma hasImproperIntegralIoi_abelTail {m : ℕ} (a₀ : ℝ) (b d : Fin (m + 1) → ℝ)
    (hd : ∀ i : Fin (m + 1), d i ≠ 0) :
    HasImproperIntegralIoi
      (fun x ↦ ∑ k : Fin m, abelPartialSum a₀ b (k.val + 1) *
        ((Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) -
          Real.cos (d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * x)) / x))
      (∑ k : Fin m, abelPartialSum a₀ b (k.val + 1) *
        Real.log (|d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩| /
          |d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩|)) := by
  refine hasImproperIntegralIoi_finset_sum Finset.univ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    fun_prop (disch := intro x hx; exact ne_of_gt hx)
  · have h := (hasImproperIntegralIoi_cos_sub_cos_div
        (hd ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (hd ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)).const_mul (abelPartialSum a₀ b (k.val + 1))
    rwa [abs_div] at h

/-- **Abel summation evaluation** for a finite cosine polynomial
`f(x) = a₀ + ∑_{i=1}^t b_i cos(d_i x)` with `f(0) = 0`, `a₀ = 0`, and `d_i ≠ 0`:
`∫_0^∞ f(x)/x dx = ∑_{k=1}^{t-1} S_k log(|d_{k+1}| / |d_k|)`. -/
theorem hasImproperIntegralIoi_cosPoly_div_of_zero {t : ℕ} {a₀ : ℝ} {b d : Fin t → ℝ}
    {f : ℝ → ℝ} (hd : ∀ i : Fin t, d i ≠ 0)
    (hf : ∀ x : ℝ, f x = a₀ + ∑ i : Fin t, b i * Real.cos (d i * x))
    (hf0 : f 0 = 0) (ha₀ : a₀ = 0) :
    HasImproperIntegralIoi (fun x ↦ f x / x)
      (∑ k : Fin (t - 1), abelPartialSum a₀ b (k.val + 1) *
        Real.log (|d ⟨k.val + 1, by omega⟩| / |d ⟨k.val, by omega⟩|)) := by
  have hsum0 : a₀ + ∑ i : Fin t, b i = 0 := by
    have h0 := hf 0; simp only [mul_zero, Real.cos_zero, mul_one] at h0; linarith
  cases t with
  | zero =>
    rw [Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k]
    exact hasImproperIntegralIoi_zero.congr fun x _ ↦ by simp [hf x, ha₀]
  | succ m =>
    simp only [Nat.succ_sub_one]
    refine (hasImproperIntegralIoi_abelTail a₀ b d hd).congr fun x _ ↦ ?_
    rw [hf x, abel_cos_poly_identity a₀ b d hsum0 x, ha₀, zero_mul, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Abel summation convergence criterion** for a finite cosine polynomial
`f(x) = a₀ + ∑_{i=1}^t b_i cos(d_i x)` with `f(0) = 0` and `d_i ≠ 0`:
`∫_0^∞ f(x)/x dx` converges if and only if `a₀ = 0`. -/
theorem improperIntegrableIoi_cosPoly_div_iff {t : ℕ} {a₀ : ℝ} {b d : Fin t → ℝ}
    {f : ℝ → ℝ} (hd : ∀ i : Fin t, d i ≠ 0)
    (hf : ∀ x : ℝ, f x = a₀ + ∑ i : Fin t, b i * Real.cos (d i * x))
    (hf0 : f 0 = 0) :
    ImproperIntegrableIoi (fun x ↦ f x / x) ↔ a₀ = 0 := by
  refine ⟨fun hconv ↦ ?_, fun ha₀ ↦
    ⟨_, hasImproperIntegralIoi_cosPoly_div_of_zero hd hf hf0 ha₀⟩⟩
  by_contra ha₀
  have hsum0 : a₀ + ∑ i : Fin t, b i = 0 := by
    have h0 := hf 0; simp only [mul_zero, Real.cos_zero, mul_one] at h0; linarith
  cases t with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum0; exact ha₀ hsum0
  | succ m =>
    let tail : ℝ → ℝ := fun x ↦ ∑ k : Fin m, abelPartialSum a₀ b (k.val + 1) *
      ((Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) -
        Real.cos (d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * x)) / x)
    have htail_loc : LocallyIntegrableOn tail (Ioi (0 : ℝ)) := by
      refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
      fun_prop (disch := intro x hx; exact ne_of_gt hx)
    have hf_loc : LocallyIntegrableOn (fun x ↦ f x / x) (Ioi (0 : ℝ)) := by
      rw [show (fun x ↦ f x / x) = fun x ↦
          (a₀ + ∑ i : Fin (m + 1), b i * Real.cos (d i * x)) / x from funext fun x ↦ by rw [hf x]]
      refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
      fun_prop (disch := intro x hx; exact ne_of_gt hx)
    rcases hconv with ⟨I, hI⟩
    have hdiff := hI.sub hf_loc htail_loc (hasImproperIntegralIoi_abelTail a₀ b d hd)
    have hlead_eq : ∀ x ∈ Ioi (0 : ℝ),
        f x / x - tail x = a₀ * ((1 - Real.cos (d ⟨0, Nat.zero_lt_succ m⟩ * x)) / x) := by
      intro x _; dsimp only [tail]
      rw [hf x, abel_cos_poly_identity a₀ b d hsum0 x, add_div, Finset.sum_div]
      have hsum_eq : (∑ k : Fin m, abelPartialSum a₀ b (k.val + 1) *
          (Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) -
            Real.cos (d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * x)) / x) =
          ∑ k : Fin m, abelPartialSum a₀ b (k.val + 1) *
            ((Real.cos (d ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ * x) -
              Real.cos (d ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ * x)) / x) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq, add_sub_cancel_right]; ring
    have hlead' : HasImproperIntegralIoi
        (fun x ↦ (1 - Real.cos (d ⟨0, Nat.zero_lt_succ m⟩ * x)) / x) _ :=
      ((hdiff.congr hlead_eq).const_mul a₀⁻¹).congr
        fun x _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
    exact not_improperIntegrableIoi_one_sub_cos_div (hd ⟨0, Nat.zero_lt_succ m⟩) ⟨_, hlead'⟩

/-! ### Section 2: Divergence for even `p` (`Theorem 3.1` and `Theorem 6.2`) -/

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {a b : ℝ} (hi : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have h1 := hi k (Finset.mem_insert_self k s)
    have h2 : IntervalIntegrable (fun x ↦ ∑ i ∈ s, g i x) volume a b := by
      have hi' : ∀ i ∈ s, IntervalIntegrable (g i) volume a b :=
        fun i hi_s ↦ hi i (Finset.mem_insert_of_mem hi_s)
      clear h1 ih hi hk k
      induction s using Finset.induction_on with
      | empty => exact intervalIntegrable_const
      | @insert j s hj ihs =>
        simp only [Finset.sum_insert hj]
        exact (hi' j (Finset.mem_insert_self j s)).add
          (ihs fun i hi_s ↦ hi' i (Finset.mem_insert_of_mem hi_s))
    rw [intervalIntegral.integral_add h1 h2,
      ih fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')]

private lemma not_eq_cosPoly_without_const_of_unbounded {f : ℝ → ℝ} {t : ℕ} {b d : Fin t → ℝ}
    (hd : ∀ i : Fin t, d i ≠ 0)
    (hunb : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M ≤ ∫ x in (0 : ℝ)..R, f x) :
    ¬ (∀ x : ℝ, f x = ∑ i : Fin t, b i * Real.cos (d i * x)) := by
  intro heq
  let B : ℝ := ∑ i : Fin t, |b i| / |d i|
  obtain ⟨R, _, hR⟩ := hunb (B + 1)
  have hcongr : ∫ x in (0 : ℝ)..R, f x =
      ∫ x in (0 : ℝ)..R, ∑ i : Fin t, b i * Real.cos (d i * x) :=
    intervalIntegral.integral_congr fun x _ ↦ heq x
  have hint_eq : ∫ x in (0 : ℝ)..R, f x = ∑ i : Fin t, (b i / d i) * Real.sin (d i * R) := by
    rw [hcongr,
      intervalIntegral_finset_sum_aux Finset.univ (g := fun i x ↦ b i * Real.cos (d i * x))
        fun i _ ↦ (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 R]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) (hd i),
      integral_cos, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    ring
  have hbound : ∫ x in (0 : ℝ)..R, f x ≤ B := by
    rw [hint_eq]
    calc ∑ i : Fin t, (b i / d i) * Real.sin (d i * R)
      _ ≤ ∑ i : Fin t, |(b i / d i) * Real.sin (d i * R)| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin t, |b i| / |d i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_div]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  linarith

private lemma exists_nat_int_kronecker {ξ : ℝ} (hξ : Irrational ξ) (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (l : ℤ), 1 ≤ m ∧ |(m : ℝ) * ξ - (l : ℝ) - y| < ε := by
  let ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  let N : ℕ := ⌈1 / ε'⌉₊ + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hN_lt : 1 / ((N : ℝ) + 1) < ε' := by
    have h1 : 1 / ε' ≤ (⌈1 / ε'⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / ε'⌉₊ : ℝ) < (N : ℝ) + 1 := by dsimp [N]; push_cast; linarith
    rw [div_lt_iff₀ (by positivity)]
    calc (1 : ℝ) = ε' * (1 / ε') := by field_simp
      _ < ε' * ((N : ℝ) + 1) := mul_lt_mul_of_pos_left (h1.trans_lt h2) hε'
  obtain ⟨j, k, hk0, _, hdir⟩ := Real.exists_int_int_abs_mul_sub_le ξ hNpos
  let δ : ℝ := (k : ℝ) * ξ - (j : ℝ)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0.ne'
    exact hξ ⟨(j : ℚ) / (k : ℚ), by push_cast; rw [div_eq_iff hk_ne]; linarith⟩
  have hδ_lt : |δ| < ε' := lt_of_le_of_lt hdir hN_lt
  let f : ℝ := Int.fract y
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hf1 : f < 1 := Int.fract_lt_one y
  have hy_eq : f + (⌊y⌋ : ℝ) = y := Int.fract_add_floor y
  have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0.le
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  · let δ' : ℝ := -δ
    have hδ'_pos : 0 < δ' := neg_pos.2 hδ_neg
    have hδ'_lt : δ' < ε' := by simpa [δ', abs_of_neg hδ_neg] using hδ_lt
    let r : ℕ := ⌊(2 - f) / δ'⌋₊
    have hr1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, one_le_div hδ'_pos]; linarith)
    have hr_le : (r : ℝ) * δ' ≤ 2 - f :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (by linarith) hδ'_pos.le))
        hδ'_pos.le).trans_eq (div_mul_cancel₀ _ hδ'_pos.ne')
    have hr_gt : 2 - f < ((r : ℝ) + 1) * δ' :=
      (div_lt_iff₀ hδ'_pos).mp (Nat.lt_floor_add_one ((2 - f) / δ'))
    refine ⟨r * k.toNat, (r : ℤ) * j - 2 - ⌊y⌋, Nat.mul_pos hr1 (by omega), ?_⟩
    have hdiff : ((r * k.toNat : ℕ) : ℝ) * ξ - (((r : ℤ) * j - 2 - ⌊y⌋ : ℤ) : ℝ) - y =
        (2 - f) - (r : ℝ) * δ' := by
      push_cast [hk_cast]; dsimp [δ', δ, f] at hy_eq ⊢; linarith
    rw [hdiff, abs_of_nonneg (by linarith)]; linarith
  · have hδ_lt' : δ < ε' := by simpa [abs_of_pos hδ_pos] using hδ_lt
    let r : ℕ := ⌊(1 + f) / δ⌋₊
    have hr1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, one_le_div hδ_pos]; linarith)
    have hr_le : (r : ℝ) * δ ≤ 1 + f :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hδ_pos.le).trans_eq
        (div_mul_cancel₀ _ hδ_pos.ne')
    have hr_gt : 1 + f < ((r : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((1 + f) / δ))
    refine ⟨r * k.toNat, (r : ℤ) * j + 1 - ⌊y⌋, Nat.mul_pos hr1 (by omega), ?_⟩
    have hdiff : ((r * k.toNat : ℕ) : ℝ) * ξ - (((r : ℤ) * j + 1 - ⌊y⌋ : ℤ) : ℝ) - y =
        (r : ℝ) * δ - (1 + f) := by
      push_cast [hk_cast]; dsimp [δ, f] at hy_eq ⊢; linarith
    rw [hdiff, abs_of_nonpos (by linarith)]; linarith

private lemma unbounded_integral_of_periodic_nonneg {f : ℝ → ℝ} {T x₀ : ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x)
    (hT : 0 < T) (hper : ∀ x : ℝ, f (x + T) = f x) (hx₀ : f x₀ ≠ 0) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M ≤ ∫ x in (0 : ℝ)..R, f x := by
  have hper_z : ∀ (n : ℤ) (x : ℝ), f (x + n * T) = f x := by
    intro n; induction n using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show x + ((k + 1 : ℤ) : ℝ) * T = (x + ((k : ℤ) : ℝ) * T) + T by push_cast; ring,
        hper, ih x]
    | pred k ih =>
      intro x; rw [← hper,
        show x + ((-k - 1 : ℤ) : ℝ) * T + T = x + ((-k : ℤ) : ℝ) * T by push_cast; ring, ih x]
  let x₁ : ℝ := x₀ - (⌊x₀ / T⌋ : ℤ) * T
  have hx₁_ge : 0 ≤ x₁ := by
    have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (x₀ / T)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at hmul; dsimp [x₁]; linarith
  have hx₁_lt : x₁ < T := by
    have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x₀ / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at hmul; dsimp [x₁]; linarith
  have hx₁_pos : 0 < f x₁ := by
    have h := hper_z (⌊x₀ / T⌋) x₁
    rw [show x₁ + (⌊x₀ / T⌋ : ℤ) * T = x₀ by dsimp [x₁]; ring] at h
    rw [← h]; exact lt_of_le_of_ne (hf_nonneg x₀) (Ne.symm hx₀)
  have hT_int_pos : 0 < ∫ x in (0 : ℝ)..T, f x := by
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hf_cont.continuousAt.tendsto).eventually (Ioi_mem_nhds (half_lt_self hx₁_pos)))
    let δ : ℝ := min (δ₀ / 2) ((T - x₁) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.2 hx₁_lt))
    have hbT : x₁ + δ ≤ T := by have := min_le_right (δ₀ / 2) ((T - x₁) / 2); linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 x₁)
      (hf_cont.intervalIntegrable (μ := volume) x₁ (x₁ + δ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (x₁ + δ))
      (hf_cont.intervalIntegrable (μ := volume) (x₁ + δ) T)
    have hnon1 : 0 ≤ ∫ x in (0 : ℝ)..x₁, f x :=
      intervalIntegral.integral_nonneg hx₁_ge fun x _ ↦ hf_nonneg x
    have hnon3 : 0 ≤ ∫ x in (x₁ + δ)..T, f x :=
      intervalIntegral.integral_nonneg hbT fun x _ ↦ hf_nonneg x
    have hmid : δ * (f x₁ / 2) ≤ ∫ x in x₁..(x₁ + δ), f x := by
      have hconst : ∫ _ in x₁..(x₁ + δ), (f x₁ / 2) = δ * (f x₁ / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hf_cont.intervalIntegrable _ _) fun x hx ↦ le_of_lt (hball ?_)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
      have hle := min_le_left (δ₀ / 2) ((T - x₁) / 2); linarith [hx.2]
    have hpos_mid : 0 < δ * (f x₁ / 2) := mul_pos hδ_pos (half_pos hx₁_pos)
    linarith
  have hmul_int : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..((n : ℝ) * T), f x = (n : ℝ) * ∫ x in (0 : ℝ)..T, f x := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 ((n : ℝ) * T))
        (hf_cont.intervalIntegrable (μ := volume) ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))
      have hshift :
          ∫ x in ((n : ℝ) * T)..(((n + 1 : ℕ) : ℝ) * T), f x = ∫ x in (0 : ℝ)..T, f x := by
        have hcomp := intervalIntegral.integral_comp_add_right f ((n : ℝ) * T) (a := 0) (b := T)
        simp only [zero_add] at hcomp
        rw [show (fun x ↦ f (x + (n : ℝ) * T)) = f by ext x; simpa using hper_z (n : ℤ) x] at hcomp
        rw [show T + (n : ℝ) * T = ((n + 1 : ℕ) : ℝ) * T by push_cast; ring] at hcomp
        convert hcomp.symm
      rw [← hsplit, ih, hshift]; push_cast; ring
  intro M
  let n : ℕ := ⌈max M 1 / (∫ x in (0 : ℝ)..T, f x)⌉₊ + 1
  refine ⟨(n : ℝ) * T, by positivity, ?_⟩
  rw [hmul_int]
  have h1 : max M 1 / (∫ x in (0 : ℝ)..T, f x) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [n]; push_cast; linarith)
  exact (le_max_left M 1).trans ((div_le_iff₀ hT_int_pos).mp h1)

private lemma unbounded_integral_of_infinitely_many_bumps {f : ℝ → ℝ} {δ : ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hδ : 0 < δ)
    (hbump : ∀ R₀ : ℝ, ∃ x₀ : ℝ, R₀ + δ < x₀ ∧ ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), 1 ≤ f x) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M ≤ ∫ x in (0 : ℝ)..R, f x := by
  have hind : ∀ N : ℕ, ∃ R : ℝ, 0 < R ∧ (N : ℝ) * (2 * δ) ≤ ∫ x in (0 : ℝ)..R, f x := by
    intro N; induction N with
    | zero =>
      exact ⟨1, zero_lt_one, by simpa using
        intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ hf_nonneg x⟩
    | succ N ih =>
      obtain ⟨R₀, hR₀_pos, hR₀_bd⟩ := ih
      obtain ⟨x₀, hx₀_gt, hx₀_ge1⟩ := hbump R₀
      refine ⟨x₀ + δ, by linarith, ?_⟩
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 R₀)
        (hf_cont.intervalIntegrable (μ := volume) R₀ (x₀ - δ))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 (x₀ - δ))
        (hf_cont.intervalIntegrable (μ := volume) (x₀ - δ) (x₀ + δ))
      have hnon : 0 ≤ ∫ x in R₀..(x₀ - δ), f x :=
        intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hf_nonneg x
      have hmid : 2 * δ ≤ ∫ x in (x₀ - δ)..(x₀ + δ), f x := by
        have hconst : ∫ _ in (x₀ - δ)..(x₀ + δ), (1 : ℝ) = 2 * δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hf_cont.intervalIntegrable _ _) hx₀_ge1
      push_cast; linarith
  intro M
  let N : ℕ := ⌈max M 1 / (2 * δ)⌉₊ + 1
  obtain ⟨R, hR_pos, hR_bd⟩ := hind N
  have h1 : max M 1 / (2 * δ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
  exact ⟨R, hR_pos,
    ((le_max_left M 1).trans ((div_le_iff₀ (by positivity : 0 < 2 * δ)).mp h1)).trans hR_bd⟩

private lemma sin_ne_zero_of_abs_lt_pi {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < Real.pi) :
    Real.sin y ≠ 0 := by
  rcases lt_or_gt_of_ne hy0 with h | h
  · rw [← neg_neg y, Real.sin_neg, neg_ne_zero]; rw [abs_of_neg h] at hy
    exact (Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 h) hy).ne'
  · rw [abs_of_pos h] at hy; exact (Real.sin_pos_of_pos_of_lt_pi h hy).ne'

private lemma cosDiff_nonzero_point {α : ℝ} (hα : |α| ≠ 1) :
    ∃ x₀ : ℝ, Real.cos (α * x₀) - Real.cos x₀ ≠ 0 := by
  let x₀ : ℝ := Real.pi / (|α| + 2)
  have hx₀ : 0 < x₀ := by positivity
  refine ⟨x₀, ?_⟩
  have hprod : Real.cos (α * x₀) - Real.cos x₀ =
      -2 * Real.sin ((α + 1) / 2 * x₀) * Real.sin ((α - 1) / 2 * x₀) := by
    rw [Real.cos_sub_cos]; congr 1; · congr 2; ring
    · congr 1; ring
  rw [hprod]
  have h1_ne : (α + 1) / 2 * x₀ ≠ 0 := mul_ne_zero (div_ne_zero
    (fun h ↦ hα (by rw [show α = -1 by linarith]; norm_num)) two_ne_zero) hx₀.ne'
  have h2_ne : (α - 1) / 2 * x₀ ≠ 0 := mul_ne_zero (div_ne_zero
    (fun h ↦ hα (by rw [show α = 1 by linarith]; norm_num)) two_ne_zero) hx₀.ne'
  have h1_lt : |(α + 1) / 2 * x₀| < Real.pi := by
    rw [abs_mul, abs_of_pos hx₀, abs_div, Nat.abs_ofNat]; dsimp [x₀]
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    have htri := mul_le_mul_of_nonneg_right (abs_add_le α 1) Real.pi_pos.le
    have h12 : (|α| + 1) * Real.pi < Real.pi * (2 * (|α| + 2)) := by
      nlinarith [Real.pi_pos, abs_nonneg α]
    norm_num at htri; linarith
  have h2_lt : |(α - 1) / 2 * x₀| < Real.pi := by
    rw [abs_mul, abs_of_pos hx₀, abs_div, Nat.abs_ofNat]; dsimp [x₀]
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    have htri : |α - 1| ≤ |α| + 1 := by simpa [sub_eq_add_neg] using abs_add_le α (-1)
    have htri' := mul_le_mul_of_nonneg_right htri Real.pi_pos.le
    have h12 : (|α| + 1) * Real.pi < Real.pi * (2 * (|α| + 2)) := by
      nlinarith [Real.pi_pos, abs_nonneg α]
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sin_ne_zero_of_abs_lt_pi h1_ne h1_lt))
    (sin_ne_zero_of_abs_lt_pi h2_ne h2_lt)

private lemma sinDiff_nonzero_point {α : ℝ} (hα : |α| ≠ 1) :
    ∃ x₀ : ℝ, Real.sin (α * x₀) - Real.sin x₀ ≠ 0 := by
  let x₀ : ℝ := Real.pi / (2 * (|α| + 2))
  have hx₀ : 0 < x₀ := by positivity
  refine ⟨x₀, ?_⟩
  have hprod : Real.sin (α * x₀) - Real.sin x₀ =
      2 * Real.sin ((α - 1) / 2 * x₀) * Real.cos ((α + 1) / 2 * x₀) := by
    rw [Real.sin_sub_sin]; congr 1; · congr 2; ring
    · congr 1; ring
  rw [hprod]
  have h1_ne : (α - 1) / 2 * x₀ ≠ 0 := mul_ne_zero (div_ne_zero
    (fun h ↦ hα (by rw [show α = 1 by linarith]; norm_num)) two_ne_zero) hx₀.ne'
  have h1_lt : |(α - 1) / 2 * x₀| < Real.pi := by
    rw [abs_mul, abs_of_pos hx₀, abs_div, Nat.abs_ofNat]; dsimp [x₀]
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    have htri : |α - 1| ≤ |α| + 1 := by simpa [sub_eq_add_neg] using abs_add_le α (-1)
    have htri' := mul_le_mul_of_nonneg_right htri Real.pi_pos.le
    have h12 : (|α| + 1) * Real.pi < Real.pi * (2 * (2 * (|α| + 2))) := by
      nlinarith [Real.pi_pos, abs_nonneg α]
    linarith
  have h2_lt : |(α + 1) / 2 * x₀| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hx₀, abs_div, Nat.abs_ofNat]; dsimp [x₀]
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) two_pos]
    have htri := mul_le_mul_of_nonneg_right (abs_add_le α 1) Real.pi_pos.le
    have h12 : (|α| + 1) * Real.pi * 2 < Real.pi * (2 * (2 * (|α| + 2))) := by
      nlinarith [Real.pi_pos, abs_nonneg α]
    norm_num at htri; linarith
  have hcos2 : 0 < Real.cos ((α + 1) / 2 * x₀) := by
    rw [abs_lt] at h2_lt; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact mul_ne_zero (mul_ne_zero two_ne_zero (sin_ne_zero_of_abs_lt_pi h1_ne h1_lt)) hcos2.ne'

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, Nat.abs_ofNat]
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
    _ ≤ 2 * |(x - y) / 2| * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [abs_div, Nat.abs_ofNat]; ring

private lemma exists_kronecker_ap {α : ℝ} (hirr : Irrational α)
    (c : ℕ) (hc : 1 ≤ c) (d₀ : ℤ) (M₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (r : ℤ), M₀ < m ∧
      |((c * m + 1 : ℕ) : ℝ) * α - ((c : ℤ) * r + d₀ : ℤ)| < η := by
  let B : ℤ := 2 * ((c : ℤ) * (M₀ : ℤ) + 2) * ((⌈|α|⌉₊ : ℤ) + |d₀| + 2)
  let S : Finset (ℕ × ℤ) := insert (0, 0) ((Finset.range (M₀ + 1)) ×ˢ (Finset.Icc (-B) B))
  let g_err : ℕ × ℤ → ℝ := fun mr ↦ |((c * mr.1 + 1 : ℕ) : ℝ) * α - ((c : ℤ) * mr.2 + d₀ : ℤ)|
  obtain ⟨mr₀, _, hmr₀_min⟩ := S.exists_min_image g_err (Finset.insert_nonempty _ _)
  have hη₀_pos : 0 < g_err mr₀ := by
    dsimp [g_err]; rw [abs_pos]; intro h0
    have hden_ne : ((c : ℝ) * (mr₀.1 : ℝ) + 1) ≠ 0 := by positivity
    refine hirr ⟨(((c : ℤ) * mr₀.2 + d₀ : ℤ) : ℚ) / ((c * mr₀.1 + 1 : ℕ) : ℚ), ?_⟩
    push_cast at h0 ⊢; rw [div_eq_iff hden_ne]; linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
  obtain ⟨m, r, _, hkron⟩ := exists_nat_int_kronecker hirr (((d₀ : ℝ) - α) / (c : ℝ))
    (lt_min (div_pos hη hc_pos) (show 0 < g_err mr₀ / (2 * (c : ℝ)) by positivity))
  have hlin : ((c * m + 1 : ℕ) : ℝ) * α - ((c : ℤ) * r + d₀ : ℤ) =
      (c : ℝ) * ((m : ℝ) * α - (r : ℝ) - ((d₀ : ℝ) - α) / (c : ℝ)) := by
    push_cast; have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'; field_simp; ring
  refine ⟨m, r, ?_, ?_⟩
  · by_contra hle; push Not at hle
    have hkron_c : |((c * m + 1 : ℕ) : ℝ) * α - ((c : ℤ) * r + d₀ : ℤ)| < g_err mr₀ / 2 := by
      rw [hlin, abs_mul, Nat.abs_cast]
      have hlt : |(m : ℝ) * α - (r : ℝ) - ((d₀ : ℝ) - α) / (c : ℝ)| <
          g_err mr₀ / (2 * (c : ℝ)) := lt_of_lt_of_le hkron (min_le_right _ _)
      have hc_ne : (c : ℝ) ≠ 0 := hc_pos.ne'
      calc (c : ℝ) * |(m : ℝ) * α - (r : ℝ) - ((d₀ : ℝ) - α) / (c : ℝ)|
        _ < (c : ℝ) * (g_err mr₀ / (2 * (c : ℝ))) := mul_lt_mul_of_pos_left hlt hc_pos
        _ = g_err mr₀ / 2 := by field_simp
    have hr_bd : r ∈ Finset.Icc (-B) B := by
      have hcr_abs : |(c : ℝ) * (r : ℝ) + (d₀ : ℝ)| ≤
          ((c : ℝ) * (m : ℝ) + 1) * |α| + g_err mr₀ / 2 := by
        have htri := abs_sub_abs_le_abs_sub (((c : ℤ) * r + d₀ : ℤ) : ℝ)
          (((c * m + 1 : ℕ) : ℝ) * α)
        have hkron_c' := hkron_c
        rw [abs_sub_comm, abs_mul] at htri
        push_cast at htri hkron_c'
        rw [abs_of_pos (by positivity : (0 : ℝ) < (c : ℝ) * (m : ℝ) + 1)] at htri
        nlinarith
      have hmr₀_le : g_err mr₀ ≤ g_err (0, 0) := hmr₀_min (0, 0) (Finset.mem_insert_self _ _)
      have hg00 : g_err (0, 0) ≤ |α| + |(d₀ : ℝ)| := by
        dsimp [g_err]; push_cast; simpa [sub_eq_add_neg] using abs_add_le α (-(d₀ : ℝ))
      have hm_r : (c : ℝ) * (m : ℝ) + 1 ≤ (c : ℝ) * (M₀ : ℝ) + 1 := by
        nlinarith [Nat.cast_le (α := ℝ).2 hle]
      have hα_r : |α| ≤ (⌈|α|⌉₊ : ℝ) := Nat.le_ceil _
      have hd0_r : |(d₀ : ℝ)| = ((|d₀| : ℤ) : ℝ) := by simp
      have hprod_le : ((c : ℝ) * (m : ℝ) + 1) * |α| ≤
          ((c : ℝ) * (M₀ : ℝ) + 1) * (⌈|α|⌉₊ : ℝ) :=
        mul_le_mul hm_r hα_r (abs_nonneg α) (by positivity)
      have hB_half : (B : ℝ) / 2 =
          ((c : ℝ) * (M₀ : ℝ) + 2) * ((⌈|α|⌉₊ : ℝ) + |(d₀ : ℝ)| + 2) := by
        dsimp [B]; push_cast; rw [hd0_r]; ring
      have hcM_nonneg : 0 ≤ (c : ℝ) * (M₀ : ℝ) := by positivity
      have hceil_nonneg : 0 ≤ (⌈|α|⌉₊ : ℝ) := Nat.cast_nonneg _
      have hd0_nonneg : 0 ≤ |(d₀ : ℝ)| := abs_nonneg _
      have hhalfB : ((c : ℝ) * (M₀ : ℝ) + 1) * (⌈|α|⌉₊ : ℝ) +
          ((⌈|α|⌉₊ : ℝ) + |(d₀ : ℝ)|) ≤ (B : ℝ) / 2 := by
        rw [hB_half]; nlinarith
      have hd0_halfB : |(d₀ : ℝ)| ≤ (B : ℝ) / 2 := by
        rw [hB_half]; nlinarith
      have hcr_le : |(c : ℝ) * (r : ℝ) + (d₀ : ℝ)| ≤ (B : ℝ) / 2 := by linarith
      have hcr_only : |(c : ℝ) * (r : ℝ)| ≤ (B : ℝ) := by
        have htri : |(c : ℝ) * (r : ℝ)| ≤ |(c : ℝ) * (r : ℝ) + (d₀ : ℝ)| + |(d₀ : ℝ)| := by
          simpa using abs_add_le ((c : ℝ) * (r : ℝ) + (d₀ : ℝ)) (-(d₀ : ℝ))
        linarith
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.2 hc
      have hr_abs : |(r : ℝ)| ≤ (B : ℝ) := by
        rw [abs_mul, Nat.abs_cast] at hcr_only; nlinarith [abs_nonneg (r : ℝ)]
      rw [Finset.mem_Icc]; obtain ⟨h1, h2⟩ := abs_le.mp hr_abs
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hmem : (m, r) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hr_bd⟩)
    have hmin := hmr₀_min (m, r) hmem
    dsimp [g_err] at hmin; linarith
  · rw [hlin, abs_mul, Nat.abs_cast]
    exact (lt_div_iff₀' hc_pos).mp (lt_of_lt_of_le hkron (min_le_left _ _))

private lemma unbounded_integral_trigDiff_even {g : ℝ → ℝ} {p : ℕ} (hp : Even p)
    (hg_cont : Continuous g) (hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y|)
    (hg_per : ∀ (n : ℤ) (x : ℝ), g (x + n * (2 * Real.pi)) = g x)
    {α : ℝ} (hx₀ : ∃ x₀ : ℝ, g (α * x₀) - g x₀ ≠ 0)
    (hbump : Irrational α → ∀ R₀ : ℝ, ∃ x₀ : ℝ, R₀ + 1 < x₀ ∧ 3 / 2 ≤ |g (α * x₀) - g x₀|) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M ≤ ∫ x in (0 : ℝ)..R, (g (α * x) - g x) ^ p := by
  let f : ℝ → ℝ := fun x ↦ (g (α * x) - g x) ^ p
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x ↦ hp.pow_nonneg _
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = α
  · obtain ⟨q, rfl⟩ := hrat
    let T : ℝ := 2 * Real.pi * (q.den : ℝ)
    have hT : 0 < T := mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.2 q.pos)
    have hper : ∀ x : ℝ, f (x + T) = f x := fun x ↦ by
      dsimp [f, T]
      have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
      have h1 : (q : ℝ) * (x + 2 * Real.pi * (q.den : ℝ)) =
          (q : ℝ) * x + (q.num : ℤ) * (2 * Real.pi) := by
        calc (q : ℝ) * (x + 2 * Real.pi * (q.den : ℝ))
          _ = (q : ℝ) * x + ((q : ℝ) * (q.den : ℝ)) * (2 * Real.pi) := by ring
          _ = (q : ℝ) * x + (q.num : ℤ) * (2 * Real.pi) := by rw [hq]
      have h2 : x + 2 * Real.pi * (q.den : ℝ) = x + (q.den : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, hg_per (q.num : ℤ), h2, hg_per (q.den : ℤ)]
    obtain ⟨x₀, hx₀'⟩ := hx₀
    exact unbounded_integral_of_periodic_nonneg hf_cont hf_nonneg hT hper (pow_ne_zero p hx₀')
  · let δ : ℝ := 1 / (4 * (|α| + 1))
    have hδ : 0 < δ := by positivity
    have hδ_lt : δ < 1 := by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith [abs_nonneg α]
    refine unbounded_integral_of_infinitely_many_bumps hf_cont hf_nonneg hδ fun R₀ ↦ ?_
    obtain ⟨x₀, hx₀_gt, hgap⟩ := hbump hrat R₀
    refine ⟨x₀, by linarith, fun x hx ↦ ?_⟩
    have hx_dist : |x - x₀| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff1 : |g (α * x) - g (α * x₀)| ≤ 1 / 4 := by
      calc |g (α * x) - g (α * x₀)| ≤ |α * x - α * x₀| := hg_lip _ _
        _ = |α| * |x - x₀| := by rw [← mul_sub, abs_mul]
        _ ≤ |α| * δ := mul_le_mul_of_nonneg_left hx_dist (abs_nonneg α)
        _ ≤ 1 / 4 := by
            dsimp [δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [abs_nonneg α]
    have hdiff2 : |g x - g x₀| ≤ 1 / 4 := (hg_lip _ _).trans (hx_dist.trans (by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg α]))
    have htri : |g (α * x₀) - g x₀| ≤
        |g (α * x) - g x| + |g (α * x) - g (α * x₀)| + |g x - g x₀| := by
      rw [show g (α * x₀) - g x₀ =
        (g (α * x) - g x) - (g (α * x) - g (α * x₀)) + (g x - g x₀) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    clear hx_dist hx δ hδ hδ_lt
    have hge1 : 1 ≤ |g (α * x) - g x| := by linarith
    calc (1 : ℝ) = 1 ^ p := (one_pow p).symm
      _ ≤ |g (α * x) - g x| ^ p := pow_le_pow_left₀ zero_le_one hge1 p
      _ = (g (α * x) - g x) ^ p := hp.pow_abs _

private lemma unbounded_integral_cosDiff_even {p : ℕ} (hp : Even p)
    {α : ℝ} (hα : |α| ≠ 1) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M ≤ ∫ x in (0 : ℝ)..R, (Real.cos (α * x) - Real.cos x) ^ p := by
  refine unbounded_integral_trigDiff_even hp Real.continuous_cos Real.abs_cos_sub_cos_le
    (fun n x ↦ Real.cos_add_int_mul_two_pi x n) (cosDiff_nonzero_point hα) fun hirr R₀ ↦ ?_
  obtain ⟨m, r, hm_gt, hkron⟩ := exists_kronecker_ap hirr 2 (by omega) 0
    (⌈max R₀ 0 / Real.pi⌉₊ + 1) (by norm_num : (0 : ℝ) < 1 / 4)
  simp only [add_zero] at hkron
  let x₀ : ℝ := (2 * m + 1 : ℝ) * Real.pi
  refine ⟨x₀, ?_, ?_⟩
  · have h1 := (div_lt_iff₀ Real.pi_pos).mp ((Nat.le_ceil _).trans_lt
      (lt_of_lt_of_le (by push_cast; linarith) (Nat.cast_le (α := ℝ).2 hm_gt.le)))
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hmp : Real.pi ≤ (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hx0_eq : x₀ = 2 * ((m : ℝ) * Real.pi) + Real.pi := by dsimp [x₀]; ring
    linarith [le_max_left R₀ 0]
  · have hcos_x0 : Real.cos x₀ = -1 := by
      rw [show x₀ = Real.pi + (m : ℕ) * (2 * Real.pi) by dsimp [x₀]; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    let η : ℝ := (((2 * m + 1 : ℕ) : ℝ) * α - (2 * r : ℤ)) * Real.pi
    have hη_abs : |η| ≤ Real.pi / 3 := by
      dsimp [η]; rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have hcos_αx0 : 1 / 2 ≤ Real.cos (α * x₀) := by
      rw [show α * x₀ = η + (r : ℤ) * (2 * Real.pi) by dsimp [η, x₀]; push_cast; ring,
        Real.cos_add_int_mul_two_pi, ← Real.cos_abs]
      have hpi3 : Real.pi / 3 ≤ Real.pi := div_le_self Real.pi_pos.le (by norm_num)
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg η) hpi3 hη_abs
      rwa [Real.cos_pi_div_three] at hmono
    rw [hcos_x0]; exact (by linarith : (3 / 2 : ℝ) ≤ Real.cos (α * x₀) - -1).trans (le_abs_self _)

private lemma unbounded_integral_sinDiff_even {p : ℕ} (hp : Even p)
    {α : ℝ} (hα : |α| ≠ 1) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ M ≤ ∫ x in (0 : ℝ)..R, (Real.sin (α * x) - Real.sin x) ^ p := by
  refine unbounded_integral_trigDiff_even hp Real.continuous_sin abs_sin_sub_sin_le
    (fun n x ↦ Real.sin_add_int_mul_two_pi x n) (sinDiff_nonzero_point hα) fun hirr R₀ ↦ ?_
  obtain ⟨m, r, hm_gt, hkron⟩ := exists_kronecker_ap hirr 4 (by omega) 3
    (⌈max R₀ 0 / Real.pi⌉₊ + 1) (by norm_num : (0 : ℝ) < 1 / 2)
  let x₀ : ℝ := (2 * m + 1 / 2 : ℝ) * Real.pi
  refine ⟨x₀, ?_, ?_⟩
  · have h1 := (div_lt_iff₀ Real.pi_pos).mp ((Nat.le_ceil _).trans_lt
      (lt_of_lt_of_le (by push_cast; linarith) (Nat.cast_le (α := ℝ).2 hm_gt.le)))
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hmp : Real.pi ≤ (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hx0_eq : x₀ = 2 * ((m : ℝ) * Real.pi) + Real.pi / 2 := by dsimp [x₀]; ring
    linarith [le_max_left R₀ 0]
  · have hsin_x0 : Real.sin x₀ = 1 := by
      rw [show x₀ = Real.pi / 2 + (m : ℕ) * (2 * Real.pi) by dsimp [x₀]; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    let η : ℝ := (((4 * m + 1 : ℕ) : ℝ) * α - (4 * r + 3 : ℤ)) * (Real.pi / 2)
    have hη_abs : |η| ≤ Real.pi / 3 := by
      dsimp [η]; rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)]; nlinarith [Real.pi_pos]
    have hsin_αx0 : Real.sin (α * x₀) ≤ -(1 / 2) := by
      rw [show α * x₀ = (η + Real.pi / 2) + Real.pi + (r : ℤ) * (2 * Real.pi) by
        dsimp [η, x₀]; push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two, ← Real.cos_abs]
      have hpi3 : Real.pi / 3 ≤ Real.pi := div_le_self Real.pi_pos.le (by norm_num)
      have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg η) hpi3 hη_abs
      rw [Real.cos_pi_div_three] at hmono; linarith
    rw [hsin_x0]; exact (by linarith : (3 / 2 : ℝ) ≤ -(Real.sin (α * x₀) - 1)).trans (neg_le_abs _)

private theorem not_cosDiffConverges_one_even_unit {p : ℕ} (hp1 : 1 ≤ p) (hp : Even p)
    {γ : ℝ} (hγ : |γ| ≠ 1) : ¬ CosDiffConverges p 1 γ 1 := by
  intro hconv
  obtain ⟨t, a, d, hd0, hd_ne, _, hpoly⟩ := exists_cos_poly_cosDiff_pow p γ 1
  have hf_eq : ∀ x : ℝ, (Real.cos (γ * x) - Real.cos x) ^ p =
      a 0 + ∑ i : Fin t, a i.succ * Real.cos (d i.succ * x) := fun x ↦ by
    have h0 := hpoly x
    rwa [Fin.sum_univ_succ, hd0, zero_mul, Real.cos_zero, mul_one, one_mul] at h0
  have hf0 : (Real.cos (γ * 0) - Real.cos 0) ^ p = 0 := by
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp1)]
  have hconv' : ImproperIntegrableIoi
      (fun x ↦ ((Real.cos (γ * x) - Real.cos x) ^ p) / x) := by
    rcases hconv with ⟨I, hI⟩
    exact ⟨I, hI.congr fun x _ ↦ by simp [cosDiffIntegrand_def]⟩
  have ha0 : a 0 = 0 := (improperIntegrableIoi_cosPoly_div_iff hd_ne hf_eq hf0).mp hconv'
  exact not_eq_cosPoly_without_const_of_unbounded hd_ne
    (unbounded_integral_cosDiff_even hp hγ) fun x ↦ by rw [hf_eq x, ha0, zero_add]

/-- **Theorem 3.1 (`thm3.1`)**: Let `α, β ∈ ℝ` with `|α| ≠ |β|`. If `p ≥ 1` is even, then
`𝓘_{p, 1}(α, β)` diverges. -/
theorem not_cosDiffConverges_of_even_one {p : ℕ} (hp1 : 1 ≤ p) (hp : Even p)
    {α β : ℝ} (hαβ : |α| ≠ |β|) : ¬ CosDiffConverges p 1 α β := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := by simpa using hαβ
    have hswap : CosDiffConverges p 1 α 0 ↔ CosDiffConverges p 1 0 α := by
      rw [CosDiffConverges_def, CosDiffConverges_def, ImproperIntegrableIoi_def,
        ImproperIntegrableIoi_def]
      refine ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun x _ ↦ ?_⟩,
        fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun x _ ↦ ?_⟩⟩
      · rw [cosDiffIntegrand_swap, hp.neg_one_pow, one_mul]
      · rw [cosDiffIntegrand_swap, hp.neg_one_pow, one_mul]
    rw [hswap, cosDiffConverges_iff_div_abs hα, zero_div, abs_zero]
    exact not_cosDiffConverges_one_even_unit hp1 hp (by norm_num)
  · rw [cosDiffConverges_iff_div_abs hβ]
    have hγ : |(|α / β|)| ≠ 1 := by
      rw [abs_abs, abs_div]; intro h1; exact hαβ ((div_eq_one_iff_eq (abs_ne_zero.2 hβ)).mp h1)
    exact not_cosDiffConverges_one_even_unit hp1 hp hγ

private theorem not_sinDiffConverges_one_even_unit {p : ℕ} (hp1 : 1 ≤ p) (hp : Even p)
    {γ : ℝ} (hγ : |γ| ≠ 1) : ¬ SinDiffConverges p 1 γ 1 := by
  intro hconv
  obtain ⟨t, b, e, he0, he_ne, _, hpoly⟩ := exists_cos_poly_sinDiff_pow_even hp γ 1
  have hf_eq : ∀ x : ℝ, (Real.sin (γ * x) - Real.sin x) ^ p =
      b 0 + ∑ i : Fin t, b i.succ * Real.cos (e i.succ * x) := fun x ↦ by
    have h0 := hpoly x
    rwa [Fin.sum_univ_succ, he0, zero_mul, Real.cos_zero, mul_one, one_mul] at h0
  have hf0 : (Real.sin (γ * 0) - Real.sin 0) ^ p = 0 := by
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp1)]
  have hconv' : ImproperIntegrableIoi (fun x ↦ ((Real.sin (γ * x) - Real.sin x) ^ p) / x) := by
    rcases hconv with ⟨I, hI⟩; exact ⟨I, hI.congr fun x _ ↦ by simp [sinDiffIntegrand_def]⟩
  have hb0 : b 0 = 0 := (improperIntegrableIoi_cosPoly_div_iff he_ne hf_eq hf0).mp hconv'
  exact not_eq_cosPoly_without_const_of_unbounded he_ne
    (unbounded_integral_sinDiff_even hp hγ) fun x ↦ by rw [hf_eq x, hb0, zero_add]

/-- **Theorem 6.2 (`sec6`, `q = 1`)**: Let `p ≥ 1` and `α, β ∈ ℝ` with `|α| ≠ |β|`.
Then `𝓚_{p, 1}(α, β)` converges if and only if `p` is odd. -/
theorem sinDiffConverges_one_iff {p : ℕ} (hp1 : 1 ≤ p) {α β : ℝ} (hαβ : |α| ≠ |β|) :
    SinDiffConverges p 1 α β ↔ Odd p := by
  refine ⟨fun hconv ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hnot_odd
    have hp : Even p := Nat.not_odd_iff_even.mp hnot_odd
    by_cases hβ : β = 0
    · subst hβ; have hα : α ≠ 0 := by simpa using hαβ
      have hswap : SinDiffConverges p 1 α 0 ↔ SinDiffConverges p 1 0 α := by
        rw [SinDiffConverges_def, SinDiffConverges_def, ImproperIntegrableIoi_def,
          ImproperIntegrableIoi_def]
        refine ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun x _ ↦ ?_⟩,
          fun ⟨I, hI⟩ ↦ ⟨I, hI.congr fun x _ ↦ ?_⟩⟩ <;>
          rw [sinDiffIntegrand_swap, hp.neg_one_pow, one_mul]
      rw [hswap, sinDiffConverges_iff_div hα, zero_div] at hconv
      exact not_sinDiffConverges_one_even_unit hp1 hp (by norm_num) hconv
    · rw [sinDiffConverges_iff_div hβ] at hconv
      have hγ : |α / β| ≠ 1 := by
        rw [abs_div]; intro h1; exact hαβ ((div_eq_one_iff_eq (abs_ne_zero.2 hβ)).mp h1)
      exact not_sinDiffConverges_one_even_unit hp1 hp hγ hconv
  · obtain ⟨t, a, d, _, _, hpoly⟩ := exists_sin_poly_sinDiff_pow_odd hp α β
    refine ⟨∑ i : Fin t, a i * (Real.pi / 2 * Real.sign (d i)), ?_⟩
    have hsum := hasImproperIntegralIoi_finset_sum Finset.univ
      (fun i _ ↦ ?_) (fun i _ ↦ (hasImproperIntegralIoi_sin_div (d i)).const_mul (a i))
    · refine hsum.congr fun x _ ↦ ?_
      rw [sinDiffIntegrand_def, pow_one, hpoly x, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
      fun_prop (disch := intro x hx; exact ne_of_gt hx)

end Papers.arxiv_2605_26153

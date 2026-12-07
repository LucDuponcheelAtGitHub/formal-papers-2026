module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Bačák, "The Kaplan-Meier estimator
   as a limit function of Efron's self-consistency iterations", arXiv:2607.27068v2,
   https://arxiv.org/abs/2607.27068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perturbed Affine Scalar Iterations

This module develops the convergence theory for bounded perturbed affine scalar iterations of the
form $s_{k+1} = a + b_k s_k$ with $b_k \to b_{\lim}$, establishing both the upper bound
$b_{\lim} < 1$ when $a > 0$ and uniform convergence on parameter sets to the fixed point
$a / (1 - b_{\lim})$.

## Main declarations

- `Papers.arxiv_2607_27068.lt_one_of_tendsto_of_bdd_affine`: if $a > 0$, $b_k \to b_{\lim}$,
  eventually $s_k \in [0, 1]$, and eventually $s_{k+1} = a + b_k s_k$, then $b_{\lim} < 1$.
- `Papers.arxiv_2607_27068.tendstoUniformlyOn_const_of_bdd_affine`: under $b_k \to b_{\lim} < 1$,
  eventually $b_k \ge 0$, uniform $[0, 1]$ bounds on $U$, and the perturbed affine recurrence on
  $U$, $s_k$ converges uniformly on $U$ to the constant $a / (1 - b_{\lim})$.
- `Papers.arxiv_2607_27068.tendstoUniformlyOn_const_of_nonempty_of_bdd_affine`: combined conclusion
  $b_{\lim} < 1$ and uniform convergence on a nonempty set $U$ when $a > 0$.
- `Papers.arxiv_2607_27068.tendsto_of_bdd_affine`: scalar specialization concluding $b_{\lim} < 1$
  and $s_k \to a / (1 - b_{\lim})$.

## Source correspondence

Formalizes the analytical iteration engine behind Steps 2a, 2b, and 3 of the proof of the main
convergence theorem (`\label{thm:main}`, lines 213–276) in
`selfconsistency.tex` (Miroslav Bačák, *The Kaplan--Meier
estimator as a limit function of Efron's self-consistency iterations*):

- `\label{eq:bk-notation}`, `\label{eq:iter-bk}`, and `\label{eq:adhoc}` (contradiction from
  boundedness of `s` showing `bLim < 1`): `Papers.arxiv_2607_27068.lt_one_of_tendsto_of_bdd_affine`,
  `Papers.arxiv_2607_27068.tendsto_of_bdd_affine`.
- `\label{eq:estim1}` (one-step error contraction and geometric decay):
  `Papers.arxiv_2607_27068.tendstoUniformlyOn_const_of_bdd_affine`,
  `Papers.arxiv_2607_27068.tendsto_of_bdd_affine`.
- `\label{eq:adhoc-limit2}` and `\label{thm:main}` (Steps 2b and 3, parameter-independent uniform
  convergence on intervals): `Papers.arxiv_2607_27068.tendstoUniformlyOn_const_of_bdd_affine`,
  `Papers.arxiv_2607_27068.tendstoUniformlyOn_const_of_nonempty_of_bdd_affine`.
-/

public section

namespace Papers.arxiv_2607_27068

open Filter
open scoped Topology

/-- If `a > 0`, `b k → bLim`, `s k ∈ [0, 1]` eventually, and `s (k + 1) = a + b k * s k`
eventually, then necessarily `bLim < 1`. -/
theorem lt_one_of_tendsto_of_bdd_affine
    {s b : ℕ → ℝ} {a bLim : ℝ}
    (ha : 0 < a)
    (hb : Tendsto b atTop (𝓝 bLim))
    (hs_bdd : ∀ᶠ k in atTop, 0 ≤ s k ∧ s k ≤ 1)
    (hrec : ∀ᶠ k in atTop, s (k + 1) = a + b k * s k) :
    bLim < 1 := by
  by_contra hb_not_lt
  have hb_ge : 1 ≤ bLim := le_of_not_gt hb_not_lt
  have hlt : 1 - a / 2 < bLim := by linarith
  have hb_ev : ∀ᶠ k in atTop, 1 - a / 2 < b k := hb.eventually (lt_mem_nhds hlt)
  have hstep_ev : ∀ᶠ k in atTop, a / 2 ≤ s (k + 1) - s k ∧ s k ≤ 1 := by
    filter_upwards [hb_ev, hs_bdd, hrec] with k hbk ⟨hsk0, hsk1⟩ hkrec
    refine ⟨?_, hsk1⟩
    have hmul : -(a / 2) ≤ (b k - 1) * s k := by
      rcases le_or_gt 0 (b k - 1) with hpos | hneg
      · exact le_trans (by linarith) (mul_nonneg hpos hsk0)
      · have h1 : (b k - 1) * 1 ≤ (b k - 1) * s k :=
          mul_le_mul_of_nonpos_left hsk1 hneg.le
        linarith
    linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hstep_ev
  have hgrow : ∀ N : ℕ, s k₀ + N * (a / 2) ≤ s (k₀ + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hk := (hk₀ (k₀ + N) (Nat.le_add_right _ _)).1
      rw [← Nat.add_assoc]
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - s k₀) / (a / 2))
  have hN_mul : 1 - s k₀ < N * (a / 2) := (div_lt_iff₀ (half_pos ha)).mp hN
  have hle : s (k₀ + N) ≤ 1 := (hk₀ (k₀ + N) (Nat.le_add_right _ _)).2
  linarith [hgrow N]

/-- If `b k → bLim < 1`, `0 ≤ b k` eventually, and on a set `U` we eventually have
`0 ≤ s k x ≤ 1` and `s (k + 1) x = a + b k * s k x` for an arbitrary `a : ℝ`, then `s` converges
uniformly on `U` to the constant function `fun _ ↦ a / (1 - bLim)`. -/
theorem tendstoUniformlyOn_const_of_bdd_affine
    {α : Type*} {U : Set α} {s : ℕ → α → ℝ} {b : ℕ → ℝ} {a bLim : ℝ}
    (hb : Tendsto b atTop (𝓝 bLim))
    (hb_nonneg : ∀ᶠ k in atTop, 0 ≤ b k)
    (hb_lt : bLim < 1)
    (hs_bdd : ∀ᶠ k in atTop, ∀ x ∈ U, 0 ≤ s k x ∧ s k x ≤ 1)
    (hrec : ∀ᶠ k in atTop, ∀ x ∈ U, s (k + 1) x = a + b k * s k x) :
    TendstoUniformlyOn s (fun _ ↦ a / (1 - bLim)) atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set c : ℝ := a / (1 - bLim)
  have hc_eq : c * (1 - bLim) = a := div_mul_cancel₀ a (sub_ne_zero.mpr hb_lt.ne')
  set r : ℝ := max ((bLim + 1) / 2) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt (by linarith) (by norm_num)
  have hb_lt_r : bLim < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hb_le_r : ∀ᶠ k in atTop, b k ≤ r :=
    (hb.eventually (gt_mem_nhds hb_lt_r)).mono fun _ hk ↦ hk.le
  have hpert : ∀ᶠ k in atTop, |b k - bLim| * |c| < (ε / 2) * (1 - r) := by
    have ht : Tendsto (fun k ↦ |b k - bLim| * |c|) atTop (𝓝 0) := by
      simpa using (hb.sub (tendsto_const_nhds (x := bLim))).abs.mul_const |c|
    exact ht.eventually (gt_mem_nhds (mul_pos (half_pos hε) h1r_pos))
  have hpow : ∀ᶠ k in atTop, r ^ k * (|c| + 1) < ε / 2 := by
    have ht : Tendsto (fun k : ℕ ↦ r ^ k * (|c| + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const (|c| + 1)
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  have hcomb : ∀ᶠ k in atTop, (0 ≤ b k ∧ b k ≤ r) ∧
      (∀ x ∈ U, 0 ≤ s k x ∧ s k x ≤ 1) ∧
      (∀ x ∈ U, s (k + 1) x = a + b k * s k x) ∧
      |b k - bLim| * |c| < (ε / 2) * (1 - r) ∧
      r ^ k * (|c| + 1) < ε / 2 :=
    (hb_nonneg.and hb_le_r).and (hs_bdd.and (hrec.and (hpert.and hpow)))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hcomb
  have herr : ∀ l : ℕ, ∀ x ∈ U,
      |s (k₀ + l) x - c| ≤
        r ^ l * |s k₀ x - c| + (ε / 2) * (1 - r) * ∑ j ∈ Finset.range l, r ^ j := by
    intro l
    induction l with
    | zero =>
      intro x _
      simp
    | succ l ih =>
      intro x hx
      have hkl := hk₀ (k₀ + l) (Nat.le_add_right _ _)
      have hrec_kl : s (k₀ + l + 1) x = a + b (k₀ + l) * s (k₀ + l) x := hkl.2.2.1 x hx
      have hdiff : s (k₀ + (l + 1)) x - c =
          b (k₀ + l) * (s (k₀ + l) x - c) + (b (k₀ + l) - bLim) * c := by
        rw [← Nat.add_assoc, hrec_kl, ← hc_eq]
        ring
      have hstep : |s (k₀ + (l + 1)) x - c| ≤
          r * |s (k₀ + l) x - c| + (ε / 2) * (1 - r) := by
        rw [hdiff]
        calc |b (k₀ + l) * (s (k₀ + l) x - c) + (b (k₀ + l) - bLim) * c|
            ≤ |b (k₀ + l) * (s (k₀ + l) x - c)| + |(b (k₀ + l) - bLim) * c| :=
              abs_add_le _ _
          _ = b (k₀ + l) * |s (k₀ + l) x - c| + |b (k₀ + l) - bLim| * |c| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hkl.1.1]
          _ ≤ r * |s (k₀ + l) x - c| + (ε / 2) * (1 - r) :=
              add_le_add (mul_le_mul_of_nonneg_right hkl.1.2 (abs_nonneg _)) hkl.2.2.2.1.le
      calc |s (k₀ + (l + 1)) x - c|
          ≤ r * |s (k₀ + l) x - c| + (ε / 2) * (1 - r) := hstep
        _ ≤ r * (r ^ l * |s k₀ x - c| +
              (ε / 2) * (1 - r) * ∑ j ∈ Finset.range l, r ^ j) +
            (ε / 2) * (1 - r) := by
            gcongr
            exact ih x hx
        _ = r ^ (l + 1) * |s k₀ x - c| +
            (ε / 2) * (1 - r) * (r * (∑ j ∈ Finset.range l, r ^ j) + 1) := by
            ring
        _ = r ^ (l + 1) * |s k₀ x - c| +
            (ε / 2) * (1 - r) * ∑ j ∈ Finset.range (l + 1), r ^ j := by
            rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
            simp_rw [← pow_succ']
  refine eventually_atTop.mpr ⟨2 * k₀, fun p hp x hx ↦ ?_⟩
  let l : ℕ := p - k₀
  have hkl_eq : k₀ + l = p := Nat.add_sub_cancel' (by omega)
  have hl_ge : k₀ ≤ l := by omega
  have h0_le : |s k₀ x - c| ≤ |c| + 1 := by
    have hbdd0 := (hk₀ k₀ le_rfl).2.1 x hx
    calc |s k₀ x - c| ≤ |s k₀ x| + |c| := abs_sub _ _
      _ ≤ 1 + |c| := by
          gcongr
          rw [abs_of_nonneg hbdd0.1]
          exact hbdd0.2
      _ = |c| + 1 := add_comm _ _
  have hgeom : (ε / 2) * (1 - r) * ∑ j ∈ Finset.range l, r ^ j ≤ ε / 2 := by
    rw [mul_assoc, mul_neg_geom_sum]
    have h1rl : 1 - r ^ l ≤ 1 := sub_le_self 1 (pow_nonneg hr_pos.le l)
    calc (ε / 2) * (1 - r ^ l) ≤ (ε / 2) * 1 := by gcongr
      _ = ε / 2 := mul_one _
  have hpow_l : r ^ l * |s k₀ x - c| < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left h0_le (pow_nonneg hr_pos.le l))
      (hk₀ l hl_ge).2.2.2.2
  rw [Real.dist_eq, abs_sub_comm, ← hkl_eq]
  exact lt_of_le_of_lt (herr l x hx) (by linarith [hpow_l, hgeom])

/-- If `U` is nonempty, `a > 0`, `b k → bLim`, `0 ≤ b k` eventually, and on `U` we eventually have
`0 ≤ s k x ≤ 1` and `s (k + 1) x = a + b k * s k x`, then `bLim < 1` and `s` converges uniformly
on `U` to `fun _ ↦ a / (1 - bLim)`. -/
theorem tendstoUniformlyOn_const_of_nonempty_of_bdd_affine
    {α : Type*} {U : Set α} {s : ℕ → α → ℝ} {b : ℕ → ℝ} {a bLim : ℝ}
    (hU : U.Nonempty)
    (ha : 0 < a)
    (hb : Tendsto b atTop (𝓝 bLim))
    (hb_nonneg : ∀ᶠ k in atTop, 0 ≤ b k)
    (hs_bdd : ∀ᶠ k in atTop, ∀ x ∈ U, 0 ≤ s k x ∧ s k x ≤ 1)
    (hrec : ∀ᶠ k in atTop, ∀ x ∈ U, s (k + 1) x = a + b k * s k x) :
    bLim < 1 ∧ TendstoUniformlyOn s (fun _ ↦ a / (1 - bLim)) atTop U := by
  obtain ⟨x₀, hx₀⟩ := hU
  have hb_lt : bLim < 1 :=
    lt_one_of_tendsto_of_bdd_affine ha hb
      (hs_bdd.mono fun _ hk ↦ hk x₀ hx₀)
      (hrec.mono fun _ hk ↦ hk x₀ hx₀)
  exact ⟨hb_lt, tendstoUniformlyOn_const_of_bdd_affine hb hb_nonneg hb_lt hs_bdd hrec⟩

/-- Scalar specialization of `tendstoUniformlyOn_const_of_nonempty_of_bdd_affine`:
if `a > 0`, `b k → bLim`, `0 ≤ b k` eventually, `0 ≤ s k ≤ 1` eventually, and
`s (k + 1) = a + b k * s k` eventually, then `bLim < 1` and `s k → a / (1 - bLim)`. -/
theorem tendsto_of_bdd_affine
    {s b : ℕ → ℝ} {a bLim : ℝ}
    (ha : 0 < a)
    (hb : Tendsto b atTop (𝓝 bLim))
    (hb_nonneg : ∀ᶠ k in atTop, 0 ≤ b k)
    (hs_bdd : ∀ᶠ k in atTop, 0 ≤ s k ∧ s k ≤ 1)
    (hrec : ∀ᶠ k in atTop, s (k + 1) = a + b k * s k) :
    bLim < 1 ∧ Tendsto s atTop (𝓝 (a / (1 - bLim))) := by
  obtain ⟨hb_lt, hunif⟩ :=
    tendstoUniformlyOn_const_of_nonempty_of_bdd_affine
      (U := ({()} : Set Unit)) (s := fun k _ ↦ s k)
      (Set.singleton_nonempty ()) ha hb hb_nonneg
      (hs_bdd.mono fun _ hk _ _ ↦ hk)
      (hrec.mono fun _ hk _ _ ↦ hk)
  exact ⟨hb_lt, tendstoUniformlyOn_singleton_iff_tendsto.mp hunif⟩

end Papers.arxiv_2607_27068

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irom Shashikanta Singh, Yumnam Mahendra
   Singh, "$F$-Contraction with an Auxiliary Function and Its Application to Terrain-Following
   Airplane Navigation", arXiv:2603.10556v1, https://arxiv.org/abs/2603.10556v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10556.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# $S^F$-Contractions and Fixed-Point Theorems

Formalizes Section 1 preliminary theorems (Theorems 1–4: Reich, Bianchini, Kannan $F$-contraction,
and Bessem Samet's $S^B$-contraction fixed-point theorem), Section 2 Remark 1, Lemmas 7–8,
Theorem 9, and Corollaries 10–12 of `arXiv:2603.10556v1`, together with strengthened hypotheses
where a uniform super-metric or triangle condition is required.

## Main declarations

- `isSFContractionWith_log_iff`, `isSFContraction_log_of_isSBContraction`,
  `isSFContractionWith_log_add_iff`: Remark 1 specializations.
- `isAsymptoticallyRegular_of_isSFContraction`:
  uniform-super-metric proof of Lemma 7.
- `convergesTo_of_cauchySeq_orbit`, `convergesTo_of_summable_step`:
  convergence lemmas for Lemma 8.
- `isPicardOperator_of_isSFContraction_of_converges`,
  `isPicardOperator_of_isSFContraction_of_triangle`: Theorem 9 (existence and uniqueness of a
  fixed point and Picard convergence).
- `isPicardOperator_of_isSBContraction_metric`,
  `isPicardOperator_of_continuous_isSFContraction_of_converges`,
  `isPicardOperator_of_continuous_isSFContraction_of_triangle`,
  `isPicardOperator_of_continuous_isSFContraction`,
  `existsUnique_fixedPt_of_isFContraction`: Corollaries 10, 11, and 12.
- `existsUnique_fixedPt_of_isReichContraction`, `existsUnique_fixedPt_of_isBianchiniContraction`,
  `isPicardOperator_of_isKannanFContraction`: Section 1 classical theorems (Theorems 1–3).

## Source correspondence

- `sn-article.tex`:
  - Section 1 (`L171–277`): `existsUnique_fixedPt_of_isReichContraction` (Theorem 1),
    `existsUnique_fixedPt_of_isBianchiniContraction` (Theorem 2),
    `isPicardOperator_of_isKannanFContraction` (Theorem 3),
    `isPicardOperator_of_isSBContraction_metric` (Theorem 4).
  - Section 2 (`L385–635`, `L808–835`): `isSFContractionWith_log_iff`,
    `isSFContraction_log_of_isSBContraction`, `isSFContractionWith_log_add_iff` (Remark 1),
    `isAsymptoticallyRegular_of_isSFContraction` (Lemma 7), `convergesTo_of_cauchySeq_orbit`,
    `convergesTo_of_summable_step` (Lemma 8), `isPicardOperator_of_isSFContraction_of_converges`,
    `isPicardOperator_of_isSFContraction_of_triangle` (Theorem 9),
    `isPicardOperator_of_isSBContraction_metric` (Corollary 10),
    `isPicardOperator_of_continuous_isSFContraction_of_converges`,
    `isPicardOperator_of_continuous_isSFContraction_of_triangle`,
    `isPicardOperator_of_continuous_isSFContraction` (Corollary 11),
    `existsUnique_fixedPt_of_isFContraction` (Corollary 12).

## Implementation notes

- Lemma 7 (`sn-article.tex:506–546`), Lemma 8 (`L547–595`), Theorem 9 (`L597–635`), and
  Corollary 11 (`L820–828`) are stated for a general super-metric space `(W, d, s)` whose triangle
  inequality in Definition 6 holds only with a fixed third point `ζ`, whereas lines 540 and
  578–591 apply it to moving endpoints `(x_n, x_{n+1})` and `(x_n, x_{n+k})`. Using
  `SuperMetric.IsUniformSuperMetric` yields asymptotic regularity, while explicit orbit
  convergence or a triangle-type bound `d a b ≤ d a c + d c b` yields Theorem 9 and Corollary 11;
  `Examples.lean` constructs counterexamples to the unamended statements of Lemmas 7 and 8.
-/

public section

open Filter Function Set PaperLib
open scoped Topology

namespace Papers.arxiv_2603_10556

section SectionTwoLemmas

variable {W : Type*}

/-- Remark 1 (1): for $F(t) = \ln t$, an $(S^F, \omega)$-contraction on a
super-metric space is equivalent to the inequality $\mathrm{auxSum}(Tx, Ty) \le e^{-\omega}
\mathrm{auxSum}(x, y)$. -/
theorem isSFContractionWith_log_iff {s : ℝ} {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d)
    {S : W → W → W} {ω : ℝ} {T : W → W} :
    IsSFContractionWith d S wardowskiF1 ω T ↔
      0 < ω ∧
        ∀ x y : W, auxSum d S (T x) (T y) ≤ Real.exp (-ω) * auxSum d S x y := by
  simp only [isSFContractionWith_iff]
  refine ⟨fun ⟨_, hω, hle⟩ ↦ ⟨hω, fun x y ↦ ?_⟩, fun ⟨hω, hle⟩ ↦ ?_⟩
  · by_cases h0 : auxSum d S (T x) (T y) = 0
    · rw [h0]
      exact mul_nonneg (Real.exp_pos _).le (auxSum_nonneg hd S x y)
    · obtain ⟨hxy0, hineq⟩ := hle x y h0
      have hpos1 : 0 < auxSum d S (T x) (T y) :=
        lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
      have hpos2 : 0 < auxSum d S x y :=
        lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm hxy0)
      simp only [wardowskiF1_apply] at hineq
      have hlog : Real.log (auxSum d S (T x) (T y)) ≤
          Real.log (Real.exp (-ω) * auxSum d S x y) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp]
        linarith
      exact (Real.log_le_log_iff hpos1 (mul_pos (Real.exp_pos _) hpos2)).mp hlog
  · refine ⟨isWardowskiFunction_wardowskiF1, hω, fun x y h0 ↦ ?_⟩
    have hpos1 : 0 < auxSum d S (T x) (T y) :=
      lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
    have hineq := hle x y
    have hpos2 : 0 < auxSum d S x y := by
      by_contra hle0
      have h0' : auxSum d S x y = 0 := le_antisymm (not_lt.mp hle0) (auxSum_nonneg hd S x y)
      rw [h0', mul_zero] at hineq
      linarith
    refine ⟨hpos2.ne', ?_⟩
    simp only [wardowskiF1_apply]
    have hlog := Real.log_le_log hpos1 hineq
    rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp] at hlog
    linarith

/-- Remark 1 (1), existential form: every $S^B$-contraction on a super-metric space
is an $S^F$-contraction with $F = \ln$. -/
theorem isSFContraction_log_of_isSBContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {T : W → W}
    (hSB : IsSBContraction d S T) : IsSFContraction d S wardowskiF1 T := by
  simp only [isSBContraction_iff, isSBContractionWith_iff, isSFContraction_iff] at hSB ⊢
  obtain ⟨β, hβ0, hβ1, hle⟩ := hSB
  refine ⟨-Real.log β,
    (isSFContractionWith_log_iff hd).mpr ⟨neg_pos.mpr (Real.log_neg hβ0 hβ1), fun x y ↦ ?_⟩⟩
  simpa only [neg_neg, Real.exp_log hβ0] using hle x y

/-- Remark 1 (2): for $F(t) = \ln t + t$, an $(S^F, \omega)$-contraction is equivalent
to $\omega > 0$ together with `auxSum d S x y ≠ 0` and the exponential ratio bound whenever
`auxSum d S (T x) (T y) ≠ 0`. -/
theorem isSFContractionWith_log_add_iff {s : ℝ} {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d)
    {S : W → W → W} {ω : ℝ} {T : W → W} :
    IsSFContractionWith d S wardowskiF2 ω T ↔
      0 < ω ∧ ∀ x y : W, auxSum d S (T x) (T y) ≠ 0 →
        auxSum d S x y ≠ 0 ∧
          (auxSum d S (T x) (T y) / auxSum d S x y) *
            (Real.exp (auxSum d S (T x) (T y)) / Real.exp (auxSum d S x y)) ≤ Real.exp (-ω) := by
  rw [isSFContractionWith_iff]
  refine ⟨fun ⟨_, hω, hle⟩ ↦ ⟨hω, fun x y h0 ↦ ?_⟩,
    fun ⟨hω, hle⟩ ↦ ⟨isWardowskiFunction_wardowskiF2, hω, fun x y h0 ↦ ?_⟩⟩
  · obtain ⟨hxy0, hineq⟩ := hle x y h0
    have hpos1 : 0 < auxSum d S (T x) (T y) :=
      lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
    have hpos2 : 0 < auxSum d S x y :=
      lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm hxy0)
    simp only [wardowskiF2_apply] at hineq
    have hlog_le : Real.log ((auxSum d S (T x) (T y) / auxSum d S x y) *
        (Real.exp (auxSum d S (T x) (T y)) / Real.exp (auxSum d S x y))) ≤
        Real.log (Real.exp (-ω)) := by
      rw [Real.log_mul (div_pos hpos1 hpos2).ne'
          (div_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
        Real.log_div hpos1.ne' hpos2.ne',
        Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp, Real.log_exp]
      linarith
    exact ⟨hxy0, (Real.log_le_log_iff
      (mul_pos (div_pos hpos1 hpos2) (div_pos (Real.exp_pos _) (Real.exp_pos _)))
      (Real.exp_pos _)).mp hlog_le⟩
  · obtain ⟨hxy0, hineq⟩ := hle x y h0
    have hpos1 : 0 < auxSum d S (T x) (T y) :=
      lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm h0)
    have hpos2 : 0 < auxSum d S x y :=
      lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm hxy0)
    have hlog := Real.log_le_log
      (mul_pos (div_pos hpos1 hpos2) (div_pos (Real.exp_pos _) (Real.exp_pos _))) hineq
    rw [Real.log_mul (div_pos hpos1 hpos2).ne'
        (div_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_div hpos1.ne' hpos2.ne',
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_exp] at hlog
    simp only [wardowskiF2_apply]
    exact ⟨hxy0, by linarith⟩

private lemma add_le_iterate_bound_sf {F : ℝ → ℝ} {ω : ℝ} {u : ℕ → ℝ}
    (hstep : ∀ n, ω + F (u (n + 1)) ≤ F (u n)) (n : ℕ) :
    F (u n) ≤ F (u 0) - (n : ℝ) * ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := hstep k
    push_cast
    linarith

private lemma tendsto_zero_of_wardowski_step {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    {ω : ℝ} (hω : 0 < ω) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, ω + F (u (n + 1)) ≤ F (u n)) :
    Tendsto u atTop (nhds 0) := by
  have htend_rhs : Tendsto (fun n : ℕ ↦ F (u 0) - (n : ℝ) * ω) atTop atBot := by
    have hmul : Tendsto (fun n : ℕ ↦ -((n : ℝ) * ω)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hω)
    simpa only [sub_eq_add_neg] using (tendsto_const_nhds (x := F (u 0))).add_atBot hmul
  exact (hF.tendsto_zero_iff_tendsto_atBot hu).mpr
    (tendsto_atBot_mono (add_le_iterate_bound_sf hstep) htend_rhs)

private lemma summable_of_wardowski_step {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    {ω : ℝ} (hω : 0 < ω) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, ω + F (u (n + 1)) ≤ F (u n)) : Summable u := by
  obtain ⟨k, hk, hrpow⟩ := hF.exists_rpow_mul_tendsto
  have hu_tend : Tendsto u atTop (nhds 0) := tendsto_zero_of_wardowski_step hF hω hu hstep
  have hu_within : Tendsto u atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend (Eventually.of_forall hu)
  have hprod : Tendsto (fun n : ℕ ↦ u n ^ k * F (u n)) atTop (nhds 0) := hrpow.comp hu_within
  have huk : Tendsto (fun n : ℕ ↦ u n ^ k) atTop (nhds 0) :=
    Tendsto.rpow_const_nhds_zero hu_tend hk.1
  have hrhs : Tendsto (fun n : ℕ ↦ u n ^ k * F (u 0) - u n ^ k * F (u n)) atTop (nhds 0) := by
    simpa only [zero_mul, sub_zero] using (huk.mul_const (F (u 0))).sub hprod
  have hmul_w : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k * ω) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (Real.rpow_nonneg (hu n).le k)) hω.le)
      (fun n ↦ by
        have hpow_pos : 0 < u n ^ k := Real.rpow_pos_of_pos (hu n) k
        nlinarith [add_le_iterate_bound_sf hstep n])
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k) atTop (nhds 0) := by
    simpa only [mul_div_cancel_right₀ _ hω.ne', zero_div] using hmul_w.div_const ω
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmul.eventually (gt_mem_nhds zero_lt_one))
  let M : ℕ := max N 1
  rw [← summable_nat_add_iff M]
  have hp_gt : 1 < 1 / k := one_lt_one_div hk.1 hk.2
  have hpseries : Summable (fun n : ℕ ↦ 1 / ((n + M : ℕ) : ℝ) ^ (1 / k)) :=
    (summable_nat_add_iff M).mpr (Real.summable_one_div_nat_rpow.mpr hp_gt)
  refine Summable.of_nonneg_of_le (fun n ↦ (hu (n + M)).le) (fun n ↦ ?_) hpseries
  have hnM : N ≤ n + M := le_trans (le_max_left N 1) (Nat.le_add_left M n)
  have hposM : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by
    have : 1 ≤ n + M := le_trans (le_max_right N 1) (Nat.le_add_left M n)
    exact_mod_cast this
  have hlt1 : ((n + M : ℕ) : ℝ) * u (n + M) ^ k ≤ 1 := (hN (n + M) hnM).le
  have hpow_le : u (n + M) ^ k ≤ 1 / ((n + M : ℕ) : ℝ) := (le_div_iff₀' hposM).mpr hlt1
  have hinv_le := Real.rpow_le_rpow (Real.rpow_nonneg (hu (n + M)).le k) hpow_le
    (div_nonneg zero_le_one hk.1.le)
  rw [← Real.rpow_mul (hu (n + M)).le, mul_one_div_cancel hk.1.ne', Real.rpow_one,
    Real.div_rpow zero_le_one hposM.le, Real.one_rpow] at hinv_le
  exact hinv_le

private lemma isAsymptoticallyRegular_of_auxSum_tendsto {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsUniformSuperMetric s d) {S : W → W → W} {T : W → W} {x₀ : W}
    (h1 : Tendsto (fun n ↦ d (T^[n + 1] x₀) (S (T^[n + 1] x₀) (T^[n] x₀))) atTop (nhds 0))
    (h2 : Tendsto (fun n ↦ d (T^[n] x₀) (S (T^[n + 1] x₀) (T^[n] x₀))) atTop (nhds 0)) :
    IsAsymptoticallyRegularAt d T x₀ := by
  rw [isAsymptoticallyRegularAt_iff]
  have h1' : Tendsto (fun n ↦ d (S (T^[n + 1] x₀) (T^[n] x₀)) (T^[n + 1] x₀)) atTop (nhds 0) := by
    simpa only [hd.1.symm] using h1
  have h2' : Tendsto (fun n ↦ d (S (T^[n + 1] x₀) (T^[n] x₀)) (T^[n] x₀)) atTop (nhds 0) := by
    simpa only [hd.1.symm] using h2
  have hsymm := hd.tendsto_zero_of_tendsto_zero h2' h1'
  simpa only [hd.1.symm] using hsymm

/-- Lemma 7 (under `SuperMetric.IsUniformSuperMetric`): every $S^F$-contraction
on a uniform super-metric space is asymptotically regular. -/
theorem isAsymptoticallyRegular_of_isSFContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsUniformSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsSFContraction d S F T) : IsAsymptoticallyRegular d T := by
  simp only [isSFContraction_iff, isSFContractionWith_iff] at hT
  obtain ⟨ω, hF, hω, hcontr⟩ := hT
  rw [isAsymptoticallyRegular_iff]
  intro x₀
  let u : ℕ → ℝ := fun n ↦ auxSum d S (T^[n + 1] x₀) (T^[n] x₀)
  by_cases hzero : ∃ n₀ : ℕ, u n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    obtain ⟨h1, h2⟩ := (auxSum_eq_zero_iff hd.1).mp hn₀
    have hfix : T (T^[n₀] x₀) = T^[n₀] x₀ := by
      have : T^[n₀ + 1] x₀ = T^[n₀] x₀ := h1.trans h2.symm
      simpa only [iterate_succ_apply'] using this
    have hev : ∀ n ≥ n₀, d (T^[n] x₀) (T^[n + 1] x₀) = 0 := fun n hn ↦ by
      have hconst : ∀ k : ℕ, T^[n₀ + k] x₀ = T^[n₀] x₀ := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih => rw [← Nat.add_assoc, iterate_succ_apply', ih, hfix]
      have hn' := hconst (n - n₀)
      have hn1' := hconst (n - n₀ + 1)
      rw [Nat.add_sub_of_le hn] at hn'
      rw [show n₀ + (n - n₀ + 1) = n + 1 by omega] at hn1'
      rw [hn', hn1', hd.1.self]
    rw [isAsymptoticallyRegularAt_iff]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hev n hn).symm⟩)
  · push Not at hzero
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦
      lt_of_le_of_ne (auxSum_nonneg hd.1 S _ _) (Ne.symm (hzero n))
    have hstep : ∀ n : ℕ, ω + F (u (n + 1)) ≤ F (u n) := fun n ↦ by
      have hpos : auxSum d S (T (T^[n + 1] x₀)) (T (T^[n] x₀)) ≠ 0 := by
        simpa only [u, iterate_succ_apply'] using hzero (n + 1)
      simpa only [u, iterate_succ_apply'] using (hcontr _ _ hpos).2
    have hu_tend : Tendsto u atTop (nhds 0) :=
      tendsto_zero_of_wardowski_step hF hω hu_pos hstep
    have hd1 : Tendsto (fun n ↦ d (T^[n + 1] x₀) (S (T^[n + 1] x₀) (T^[n] x₀))) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tend
        (fun n ↦ hd.1.nonneg _ _) (fun n ↦ by
          change d (T^[n + 1] x₀) (S (T^[n + 1] x₀) (T^[n] x₀)) ≤
            auxSum d S (T^[n + 1] x₀) (T^[n] x₀)
          rw [auxSum_apply]
          linarith [hd.1.nonneg (T^[n] x₀) (S (T^[n + 1] x₀) (T^[n] x₀))])
    have hd2 : Tendsto (fun n ↦ d (T^[n] x₀) (S (T^[n + 1] x₀) (T^[n] x₀))) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tend
        (fun n ↦ hd.1.nonneg _ _) (fun n ↦ by
          change d (T^[n] x₀) (S (T^[n + 1] x₀) (T^[n] x₀)) ≤
            auxSum d S (T^[n + 1] x₀) (T^[n] x₀)
          rw [auxSum_apply]
          linarith [hd.1.nonneg (T^[n + 1] x₀) (S (T^[n + 1] x₀) (T^[n] x₀))])
    exact isAsymptoticallyRegular_of_auxSum_tendsto hd hd1 hd2

/-- On a uniform super-metric space, every asymptotically regular map satisfies
`d (T^[n] x₀) (T^[n + k] x₀) → 0` as `n → ∞` for every fixed step `k : ℕ`. -/
theorem tendsto_iterate_add_of_isAsymptoticallyRegular {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsUniformSuperMetric s d) {T : W → W}
    (hreg : IsAsymptoticallyRegular d T) (x₀ : W) (k : ℕ) :
    Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + k] x₀)) atTop (nhds 0) := by
  rw [isAsymptoticallyRegular_iff] at hreg
  induction k with
  | zero =>
    simp only [Nat.add_zero, hd.1.self]
    exact tendsto_const_nhds
  | succ m ih =>
    have hstep : Tendsto (fun n ↦ d (T^[n + m] x₀) (T^[n + m + 1] x₀)) atTop (nhds 0) := by
      have hshift : Tendsto (fun n ↦ n + m) atTop atTop := tendsto_add_atTop_nat m
      exact ((isAsymptoticallyRegularAt_iff.mp (hreg x₀)).comp hshift)
    have hsymm_ih : Tendsto (fun n ↦ d (T^[n + m] x₀) (T^[n] x₀)) atTop (nhds 0) := by
      simpa only [hd.1.symm] using ih
    have hres := hd.tendsto_zero_of_tendsto_zero hstep hsymm_ih
    simpa only [hd.1.symm, Nat.add_assoc] using hres

/-- Lemma 8 (repaired under explicit `IsCauchySeq` for the Picard orbit):
any Cauchy Picard orbit in a complete super-metric space converges. Notice that without an explicit
Cauchy or summable-step hypothesis, asymptotic regularity alone is insufficient even in `(ℝ, dist)`
(e.g. partial sums of `1 / n`). -/
theorem convergesTo_of_cauchySeq_orbit {d : W → W → ℝ} (hcomp : SuperMetric.IsComplete d)
    {T : W → W} {x₀ : W} (hcauchy : SuperMetric.IsCauchySeq d (fun n ↦ T^[n] x₀)) :
    ∃ l : W, SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l :=
  hcomp _ hcauchy

/-- When consecutive orbit distances are summable in a space satisfying a metric-type triangle
inequality `d a b ≤ d a c + d c b`, the orbit is Cauchy and converges. -/
theorem convergesTo_of_summable_step {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) (hcomp : SuperMetric.IsComplete d)
    (htri : ∀ a b c : W, d a b ≤ d a c + d c b) {T : W → W} {x₀ : W}
    (hsum : Summable (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀))) :
    ∃ l : W, SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l := by
  have hdist_le : ∀ m k : ℕ,
      d (T^[m] x₀) (T^[m + k] x₀) ≤ ∑ i ∈ Finset.range k, d (T^[m + i] x₀) (T^[m + i + 1] x₀) := by
    intro m k
    induction k with
    | zero => simp [hd.self]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      exact (htri _ _ _).trans (add_le_add ih le_rfl)
  have hεN : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (T^[m] x₀) (T^[n] x₀) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [hd.symm]
      exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h1 := hdist_le m k
    have hsum_eq : ∑ i ∈ Finset.range k, d (T^[m + i] x₀) (T^[m + i + 1] x₀) =
        (∑ i ∈ Finset.range (m + k), d (T^[i] x₀) (T^[i + 1] x₀)) -
          ∑ i ∈ Finset.range m, d (T^[i] x₀) (T^[i + 1] x₀) := by
      rw [Finset.sum_range_add]
      ring
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range k, d (T^[m + i] x₀) (T^[m + i + 1] x₀) :=
      Finset.sum_nonneg fun _ _ ↦ hd.nonneg _ _
    have hlt := hN (m + k) (hm.trans (Nat.le_add_right m k)) m hm
    rw [Real.dist_eq, ← hsum_eq, abs_of_nonneg hnonneg] at hlt
    exact h1.trans_lt hlt
  exact hcomp _ (hd.isCauchySeq_of_triangle_bound zero_le_one
    (fun a b c ↦ by simpa only [one_mul] using htri a b c) hεN)

/-- Helper lemma: in any super-metric space, if `d (T^[n] x₀) l → 0` and
`HasOrbitalSequentialContinuity d T`, then `l` is a fixed point of `T`. -/
theorem isFixedPt_of_hasOrbitalSequentialContinuity {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {T : W → W}
    (hcont : HasOrbitalSequentialContinuity d T) {x₀ l : W}
    (hl : SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l) : IsFixedPt T l := by
  rw [hasOrbitalSequentialContinuity_iff] at hcont
  rw [SuperMetric.convergesTo_iff] at hl
  have h1 : Tendsto (fun n ↦ d (T^[n + 1] x₀) l) atTop (nhds 0) :=
    hl.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ d (T^[n + 1] x₀) (T l)) atTop (nhds 0) := by
    simpa only [iterate_succ_apply'] using hcont x₀ l hl
  exact (hd.convergesTo_unique h1 h2).symm

/-- Fixed-point uniqueness for $S^F$-contractions in any super-metric space. -/
theorem eq_of_isFixedPt_isSFContraction {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsSFContraction d S F T) {u v : W} (hu : IsFixedPt T u) (hv : IsFixedPt T v) :
    u = v := by
  by_contra huv
  simp only [isSFContraction_iff, isSFContractionWith_iff] at hT
  obtain ⟨ω, _, hω, hcontr⟩ := hT
  have haux : auxSum d S (T u) (T v) ≠ 0 := by
    rw [hu.eq, hv.eq]
    exact (auxSum_pos_of_ne hd S huv).ne'
  have hineq := (hcontr u v haux).2
  rw [hu.eq, hv.eq] at hineq
  linarith

/-- Theorem 9 (orbit-convergence formulation): every $S^F$-contraction with
orbital sequential continuity on a super-metric space in which all Picard orbits converge is a
Picard operator. -/
theorem isPicardOperator_of_isSFContraction_of_converges {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsSFContraction d S F T) (hcont : HasOrbitalSequentialContinuity d T)
    (horbit : ∀ x₀ : W, ∃ l : W, SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l)
    [Nonempty W] : SuperMetric.IsPicardOperator d T := by
  obtain ⟨x₀⟩ := ‹Nonempty W›
  obtain ⟨u, hu_conv⟩ := horbit x₀
  have hu_fix : IsFixedPt T u := isFixedPt_of_hasOrbitalSequentialContinuity hd hcont hu_conv
  refine ⟨u, ⟨hu_fix, fun y₀ ↦ ?_⟩, fun v ⟨hv_fix, _⟩ ↦
    eq_of_isFixedPt_isSFContraction hd hT hv_fix hu_fix⟩
  obtain ⟨l, hl_conv⟩ := horbit y₀
  have hl_fix : IsFixedPt T l := isFixedPt_of_hasOrbitalSequentialContinuity hd hcont hl_conv
  rwa [eq_of_isFixedPt_isSFContraction hd hT hl_fix hu_fix] at hl_conv

/-- Theorem 9 under a triangle inequality `d a b ≤ d a c + d c b`:
Wardowski summability implies summability of consecutive orbit steps and Picard convergence. -/
theorem isPicardOperator_of_isSFContraction_of_triangle {s : ℝ} {d : W → W → ℝ}
    (hd : SuperMetric.IsSuperMetric s d) (hcomp : SuperMetric.IsComplete d)
    (htri : ∀ a b c : W, d a b ≤ d a c + d c b) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsSFContraction d S F T) (hcont : HasOrbitalSequentialContinuity d T) [Nonempty W] :
    SuperMetric.IsPicardOperator d T := by
  refine isPicardOperator_of_isSFContraction_of_converges hd hT hcont (fun x₀ ↦ ?_)
  have hT' := hT
  simp only [isSFContraction_iff, isSFContractionWith_iff] at hT'
  obtain ⟨ω, hF, hω, hcontr⟩ := hT'
  let u : ℕ → ℝ := fun n ↦ auxSum d S (T^[n + 1] x₀) (T^[n] x₀)
  by_cases hzero : ∃ n₀ : ℕ, u n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    obtain ⟨h1, h2⟩ := (auxSum_eq_zero_iff hd).mp hn₀
    have hfix : T (T^[n₀] x₀) = T^[n₀] x₀ := by
      have : T^[n₀ + 1] x₀ = T^[n₀] x₀ := h1.trans h2.symm
      simpa only [iterate_succ_apply'] using this
    have hconst : ∀ k : ℕ, T^[n₀ + k] x₀ = T^[n₀] x₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih => rw [← Nat.add_assoc, iterate_succ_apply', ih, hfix]
    refine ⟨T^[n₀] x₀, ?_⟩
    rw [SuperMetric.convergesTo_iff]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
    have hn' := hconst (n - n₀)
    rw [Nat.add_sub_of_le hn] at hn'
    dsimp only
    rw [hn', hd.self]
  · push Not at hzero
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦
      lt_of_le_of_ne (auxSum_nonneg hd S _ _) (Ne.symm (hzero n))
    have hstep : ∀ n : ℕ, ω + F (u (n + 1)) ≤ F (u n) := fun n ↦ by
      have hpos : auxSum d S (T (T^[n + 1] x₀)) (T (T^[n] x₀)) ≠ 0 := by
        simpa only [u, iterate_succ_apply'] using hzero (n + 1)
      simpa only [u, iterate_succ_apply'] using (hcontr _ _ hpos).2
    have hsum_u : Summable u := summable_of_wardowski_step hF hω hu_pos hstep
    have hsum_step : Summable (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ hd.nonneg _ _) (fun n ↦ ?_) hsum_u
      calc d (T^[n] x₀) (T^[n + 1] x₀)
          ≤ d (T^[n] x₀) (S (T^[n + 1] x₀) (T^[n] x₀)) +
              d (S (T^[n + 1] x₀) (T^[n] x₀)) (T^[n + 1] x₀) := htri _ _ _
        _ = u n := by
            dsimp only [u]
            rw [hd.symm (S _ _) (T^[n + 1] x₀), add_comm, auxSum_apply]
    exact convergesTo_of_summable_step hd hcomp htri hsum_step

/-- Theorem 4 / Corollary 10 (Bessem Samet): $S^B$-contraction fixed-point theorem on a complete
metric space with orbital sequential continuity. -/
theorem isPicardOperator_of_isSBContraction_metric [MetricSpace W] [CompleteSpace W] [Nonempty W]
    {S : W → W → W} {T : W → W} (hSB : IsSBContraction (dist : W → W → ℝ) S T)
    (hcont : HasOrbitalSequentialContinuity (dist : W → W → ℝ) T) :
    SuperMetric.IsPicardOperator (dist : W → W → ℝ) T :=
  isPicardOperator_of_isSFContraction_of_triangle SuperMetric.isSuperMetric_dist
    (SuperMetric.isComplete_dist_iff.mpr inferInstance) (fun a b c ↦ dist_triangle a c b)
    (isSFContraction_log_of_isSBContraction SuperMetric.isSuperMetric_dist hSB) hcont

/-- Corollary 11 (orbit-convergence formulation): every $d$-sequentially continuous
$S^F$-contraction on a nonempty super-metric space in which all Picard orbits converge is a
Picard operator. -/
theorem isPicardOperator_of_continuous_isSFContraction_of_converges {s : ℝ}
    {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsSFContraction d S F T)
    (hcont : ∀ (x : ℕ → W) (v : W),
      Tendsto (fun n ↦ d (x n) v) atTop (nhds 0) →
        Tendsto (fun n ↦ d (T (x n)) (T v)) atTop (nhds 0))
    (horbit : ∀ x₀ : W, ∃ l : W, SuperMetric.ConvergesTo d (fun n ↦ T^[n] x₀) l)
    [Nonempty W] : SuperMetric.IsPicardOperator d T :=
  isPicardOperator_of_isSFContraction_of_converges hd hT
    (hasOrbitalSequentialContinuity_iff.mpr fun u v huv ↦ hcont (fun n ↦ T^[n] u) v huv)
    horbit

/-- Corollary 11 (triangle-inequality formulation): every $d$-sequentially continuous
$S^F$-contraction on a nonempty complete super-metric space satisfying `d a b ≤ d a c + d c b`
is a Picard operator. -/
theorem isPicardOperator_of_continuous_isSFContraction_of_triangle {s : ℝ}
    {d : W → W → ℝ} (hd : SuperMetric.IsSuperMetric s d) (hcomp : SuperMetric.IsComplete d)
    (htri : ∀ a b c : W, d a b ≤ d a c + d c b) {S : W → W → W} {F : ℝ → ℝ} {T : W → W}
    (hT : IsSFContraction d S F T)
    (hcont : ∀ (x : ℕ → W) (v : W),
      Tendsto (fun n ↦ d (x n) v) atTop (nhds 0) →
        Tendsto (fun n ↦ d (T (x n)) (T v)) atTop (nhds 0))
    [Nonempty W] : SuperMetric.IsPicardOperator d T :=
  isPicardOperator_of_isSFContraction_of_triangle hd hcomp htri hT
    (hasOrbitalSequentialContinuity_iff.mpr fun u v huv ↦ hcont (fun n ↦ T^[n] u) v huv)

/-- Corollary 11 (for metric spaces): every continuous $S^F$-contraction on a nonempty complete
metric space is a Picard operator. -/
theorem isPicardOperator_of_continuous_isSFContraction [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {S : W → W → W} {F : ℝ → ℝ} {T : W → W} (hT : IsSFContraction dist S F T)
    (hcont : Continuous T) : SuperMetric.IsPicardOperator (dist : W → W → ℝ) T :=
  isPicardOperator_of_isSFContraction_of_triangle SuperMetric.isSuperMetric_dist
    (SuperMetric.isComplete_dist_iff.mpr inferInstance) (fun a b c ↦ dist_triangle a c b) hT
    (hasOrbitalSequentialContinuity_of_continuous hcont)

/-- Corollary 12 (Wardowski): Wardowski's fixed-point theorem deduced from Theorem 9 /
Corollary 11 by setting $S(\xi, \zeta) = \xi$. -/
theorem existsUnique_fixedPt_of_isFContraction [MetricSpace W] [CompleteSpace W] [Nonempty W]
    {F : ℝ → ℝ} {T : W → W} (hT : IsFContraction F T) : ∃! u : W, IsFixedPt T u := by
  have hcontT : Continuous T := hT.continuous
  obtain ⟨ω, hF, hω, hcontr⟩ := hT
  have hSF : IsSFContraction (dist : W → W → ℝ) (fun x _ ↦ x) F T := by
    rw [isSFContraction_iff]
    refine ⟨ω, isSFContractionWith_iff.mpr ⟨hF, hω, fun x y hne ↦ ?_⟩⟩
    simp only [auxSum_left (dist : W → W → ℝ) _ _ (dist_self _)] at hne ⊢
    rw [dist_comm] at hne
    have hpos : 0 < dist (T x) (T y) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    obtain ⟨hxy, hle⟩ := hcontr x y hpos
    rw [dist_comm] at hle
    exact ⟨by simpa only [dist_comm] using hxy.ne', by simpa only [dist_comm x y] using hle⟩
  have hpic := isPicardOperator_of_continuous_isSFContraction hSF hcontT
  obtain ⟨u, ⟨hu, _⟩, _⟩ := hpic
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  exact eq_of_isFixedPt_isSFContraction SuperMetric.isSuperMetric_dist hSF hv hu

end SectionTwoLemmas

/-! ### Section 1 Classical Fixed-Point Theorems -/

section SectionOneTheorems

variable {W : Type*}

/-- Section 1 Theorem (`\cite{reich}`): Reich's fixed-point theorem on a nonempty complete metric
space for $a, b, c \ge 0$ with $a + b + c < 1$. -/
theorem existsUnique_fixedPt_of_isReichContraction [MetricSpace W] [CompleteSpace W] [Nonempty W]
    {a b c : ℝ} {T : W → W} (hT : IsReichContraction a b c T) :
    ∃! u : W, IsFixedPt T u := by
  rw [isReichContraction_iff] at hT
  obtain ⟨ha, hb, hc, habc, hineq⟩ := hT
  let a' := (a + b) / 2
  have ha' : 0 ≤ a' := by positivity
  have hc_lt : c + 2 * a' < 1 := by simp only [a']; linarith
  have hcrr : IsCiricReichRusContraction c a' T := by
    refine ⟨hc, ha', hc_lt, fun x y ↦ ?_⟩
    have h1 := hineq x y
    have h2 := hineq y x
    rw [dist_comm (T y) (T x), dist_comm y x] at h2
    have havg : dist (T x) (T y) ≤ c * dist x y + a' * (dist x (T x) + dist y (T y)) := by
      simp only [a']; linarith
    exact havg
  exact hcrr.existsUnique_fixedPt

/-- Section 1 Theorem (`\cite{bianchini}`): Bianchini's fixed-point theorem on a nonempty complete
metric space. -/
theorem existsUnique_fixedPt_of_isBianchiniContraction [MetricSpace W] [CompleteSpace W]
    [Nonempty W] {T : W → W} (hT : IsBianchiniContraction T) :
    ∃! u : W, IsFixedPt T u := by
  simp only [isBianchiniContraction_iff, isBianchiniContractionWith_iff] at hT
  obtain ⟨β, hβ0, hβ1, hle⟩ := hT
  have hstep : ∀ x : W, dist (T x) (T (T x)) ≤ β * dist x (T x) := fun x ↦ by
    have h := hle x (T x)
    rcases le_total (dist x (T x)) (dist (T x) (T (T x))) with hmax | hmax
    · rw [max_eq_right hmax] at h
      by_contra hlt
      push Not at hlt
      have hpos : 0 < dist (T x) (T (T x)) :=
        lt_of_le_of_lt (mul_nonneg hβ0.le dist_nonneg) hlt
      nlinarith
    · simpa only [max_eq_left hmax] using h
  have hstep_pow : ∀ (x₀ : W) (n : ℕ),
      dist (T^[n] x₀) (T^[n + 1] x₀) ≤ β ^ n * dist x₀ (T x₀) := fun x₀ n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      calc dist (T^[k + 1] x₀) (T^[k + 2] x₀)
          = dist (T (T^[k] x₀)) (T (T (T^[k] x₀))) := by
              rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply']
        _ ≤ β * dist (T^[k] x₀) (T (T^[k] x₀)) := hstep (T^[k] x₀)
        _ = β * dist (T^[k] x₀) (T^[k + 1] x₀) := by rw [iterate_succ_apply']
        _ ≤ β * (β ^ k * dist x₀ (T x₀)) := mul_le_mul_of_nonneg_left ih hβ0.le
        _ = β ^ (k + 1) * dist x₀ (T x₀) := by ring
  have hsummable_step : ∀ x₀ : W, Summable (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) := fun x₀ ↦
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (hstep_pow x₀)
      ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right _)
  obtain ⟨x₀⟩ := ‹Nonempty W›
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (hsummable_step x₀))
  have hlim_zero : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) :=
    (hsummable_step x₀).tendsto_atTop_zero
  have hlim_u : Tendsto (fun n ↦ dist (T^[n] x₀) u) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hu
  have hTu : dist (T u) u = 0 := by
    refine le_antisymm ?_ dist_nonneg
    have hbound : ∀ n : ℕ, dist (T^[n + 1] x₀) (T u) ≤
        β * max (dist (T^[n] x₀) (T^[n + 1] x₀)) (dist u (T u)) := fun n ↦ by
      simpa only [iterate_succ_apply'] using hle (T^[n] x₀) u
    have htri : ∀ n : ℕ, dist u (T u) ≤
        dist u (T^[n + 1] x₀) + β * max (dist (T^[n] x₀) (T^[n + 1] x₀)) (dist u (T u)) :=
      fun n ↦ (dist_triangle u (T^[n + 1] x₀) (T u)).trans (add_le_add_right (hbound n) _)
    have hrhs : Tendsto (fun n : ℕ ↦
        dist u (T^[n + 1] x₀) + β * max (dist (T^[n] x₀) (T^[n + 1] x₀)) (dist u (T u)))
        atTop (nhds (0 + β * max 0 (dist u (T u)))) := by
      have hu1 : Tendsto (fun n ↦ dist u (T^[n + 1] x₀)) atTop (nhds 0) := by
        simpa only [Function.comp_def, dist_comm] using hlim_u.comp (tendsto_add_atTop_nat 1)
      exact hu1.add (tendsto_const_nhds.mul (hlim_zero.max tendsto_const_nhds))
    have hle_lim : dist u (T u) ≤ β * dist u (T u) := by
      have := ge_of_tendsto hrhs (Eventually.of_forall htri)
      simpa only [zero_add, max_eq_right (dist_nonneg (x := u) (y := T u))] using this
    rw [dist_comm]
    nlinarith [dist_nonneg (x := u) (y := T u)]
  have hu_fix : IsFixedPt T u := dist_eq_zero.mp hTu
  refine ⟨u, hu_fix, fun v hv ↦ ?_⟩
  by_contra hne
  have h := hle v u
  rw [hv.eq, hu_fix.eq] at h
  simp only [dist_self, max_self, mul_zero] at h
  exact hne (dist_eq_zero.mp (le_antisymm h dist_nonneg))

/-- Section 1 Theorem (`\cite{batra}`): every Kannan $F$-contraction on a nonempty complete
metric space is a Picard operator. -/
theorem isPicardOperator_of_isKannanFContraction [MetricSpace W] [CompleteSpace W] [Nonempty W]
    {F : ℝ → ℝ} {T : W → W} (hT : IsKannanFContraction F T) :
    SuperMetric.IsPicardOperator (dist : W → W → ℝ) T := by
  simp only [isKannanFContraction_iff, isKannanFContractionWith_iff] at hT
  obtain ⟨ω, hF, hω, hcond1, hcond2⟩ := hT
  have hstep_dec : ∀ x : W, T x ≠ T (T x) →
      ω + F (dist (T x) (T (T x))) ≤ F (dist x (T x)) := fun x hne ↦ by
    have hpos1 : 0 < dist (T x) (T (T x)) := dist_pos.mpr hne
    have h2 := hcond2 x (T x) hne
    have havg_pos : 0 < (dist x (T x) + dist (T x) (T (T x))) / 2 := by
      linarith [dist_nonneg (x := x) (y := T x), hpos1]
    have hlt_avg : dist (T x) (T (T x)) < (dist x (T x) + dist (T x) (T (T x))) / 2 :=
      hF.lt_of_add_le hω h2 hpos1 havg_pos
    have hle_avg : (dist x (T x) + dist (T x) (T (T x))) / 2 ≤ dist x (T x) := by linarith
    exact h2.trans ((hF.le_iff_le havg_pos (by linarith)).mpr hle_avg)
  have horbit_conv : ∀ x₀ : W, ∃ l : W, Tendsto (fun n ↦ T^[n] x₀) atTop (nhds l) := fun x₀ ↦ by
    let u : ℕ → ℝ := fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)
    by_cases hzero : ∃ n₀ : ℕ, u n₀ = 0
    · obtain ⟨n₀, hn₀⟩ := hzero
      have hfix : T (T^[n₀] x₀) = T^[n₀] x₀ := by
        have h1 : T^[n₀ + 1] x₀ = T^[n₀] x₀ := (dist_eq_zero.mp hn₀).symm
        simpa only [iterate_succ_apply'] using h1
      have hconst : ∀ k : ℕ, T^[n₀ + k] x₀ = T^[n₀] x₀ := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih => rw [← Nat.add_assoc, iterate_succ_apply', ih, hfix]
      refine ⟨T^[n₀] x₀, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)⟩
      have hn' := hconst (n - n₀)
      rw [Nat.add_sub_of_le hn] at hn'
      exact hn'.symm
    · push Not at hzero
      have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ lt_of_le_of_ne dist_nonneg (Ne.symm (hzero n))
      have hstep : ∀ n : ℕ, ω + F (u (n + 1)) ≤ F (u n) := fun n ↦ by
        have hne : T (T^[n] x₀) ≠ T (T (T^[n] x₀)) := by
          intro heq
          apply hzero (n + 1)
          change dist (T^[n + 1] x₀) (T^[n + 2] x₀) = 0
          rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ← heq, dist_self]
        simpa only [u, iterate_succ_apply'] using hstep_dec (T^[n] x₀) hne
      exact cauchySeq_tendsto_of_complete
        (cauchySeq_of_summable_dist (summable_of_wardowski_step hF hω hu_pos hstep))
  have hlimit_fix : ∀ x₀ l : W, Tendsto (fun n ↦ T^[n] x₀) atTop (nhds l) → IsFixedPt T l := by
    intro x₀ l hl
    by_contra hne
    have hpos : 0 < dist l (T l) := dist_pos.mpr (Ne.symm hne)
    have hlim_u : Tendsto (fun n ↦ dist (T^[n] x₀) l) atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hl
    have hstep0 : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) := by
      have hlim_u1 : Tendsto (fun n ↦ dist (T^[n + 1] x₀) l) atTop (nhds 0) :=
        hlim_u.comp (tendsto_add_atTop_nat 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hlim_u.add hlim_u1)
        (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      change dist (T^[n] x₀) (T^[n + 1] x₀) ≤ dist (T^[n] x₀) l + dist (T^[n + 1] x₀) l
      rw [dist_comm (T^[n + 1] x₀) l]
      exact dist_triangle (T^[n] x₀) l (T^[n + 1] x₀)
    have hlim_half : ∀ᶠ n in atTop, dist (T^[n] x₀) (T^[n + 1] x₀) < dist l (T l) / 4 :=
      hstep0.eventually (gt_mem_nhds (by positivity))
    have hlim_dist : ∀ᶠ n in atTop, dist (T^[n + 1] x₀) l < dist l (T l) / 4 :=
      (hlim_u.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (by positivity))
    obtain ⟨n, hn1, hn2⟩ := (hlim_half.and hlim_dist).exists
    have hTne : T (T^[n] x₀) ≠ T l := by
      intro heq
      rw [← iterate_succ_apply' T n x₀] at heq
      rw [heq, dist_comm] at hn2
      linarith
    have hcond := hcond2 (T^[n] x₀) l hTne
    simp only [iterate_succ_apply'] at hn1 hn2
    have havg_pos : 0 < (dist (T^[n] x₀) (T (T^[n] x₀)) + dist l (T l)) / 2 := by
      linarith [dist_nonneg (x := T^[n] x₀) (y := T (T^[n] x₀)), hpos]
    have hlt_avg := hF.lt_of_add_le hω hcond (dist_pos.mpr hTne) havg_pos
    have htri : dist l (T l) ≤ dist l (T (T^[n] x₀)) + dist (T (T^[n] x₀)) (T l) :=
      dist_triangle l (T (T^[n] x₀)) (T l)
    rw [dist_comm l (T (T^[n] x₀))] at htri
    linarith
  have huniq : ∀ u v : W, IsFixedPt T u → IsFixedPt T v → u = v := by
    intro u v hu hv
    by_contra huv
    have hne : T u ≠ T v := by rwa [hu.eq, hv.eq]
    have hcase := hcond1 u v hne
    rcases hcase with h | h
    · exact h hu.eq
    · exact h hv.eq
  obtain ⟨x₀⟩ := ‹Nonempty W›
  obtain ⟨u, hu_tend⟩ := horbit_conv x₀
  have hu_fix := hlimit_fix x₀ u hu_tend
  refine ⟨u, ⟨hu_fix, fun y₀ ↦ ?_⟩, fun v ⟨hv_fix, _⟩ ↦ huniq v u hv_fix hu_fix⟩
  obtain ⟨l, hl_tend⟩ := horbit_conv y₀
  have hl_fix := hlimit_fix y₀ l hl_tend
  rw [huniq l u hl_fix hu_fix] at hl_tend
  exact SuperMetric.convergesTo_dist_iff.mpr hl_tend

end SectionOneTheorems

end Papers.arxiv_2603_10556


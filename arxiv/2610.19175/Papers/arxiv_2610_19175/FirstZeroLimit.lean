/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2610_19175.Defs

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Recovering the First Positive Zero Ordinate from Secondary Zeta Ratios

This module formalizes Section 7 of Artur Kawalec, *Even and Odd Integer Values of the Secondary
Zeta Function* (`arXiv:2610.19175v1`), establishing:

* The multiplicity-grouped series decomposition of the real secondary zeta function
  $Z(s) = \sum_{n \ge 0} m_n \gamma_n^{-s}$ and the first-ordinate factorization
  $Z(s) = m_0 \gamma_0^{-s} (1 + R_s)$ for $s > 1$ (in $0$-indexed notation where $\gamma_0$ is
  the first positive ordinate and $m_0$ is its multiplicity).
* Positivity and strict anti-monotonicity of the higher-zero tail ratio $R_s$ on $(1, \infty)$,
  together with the lower bound $\gamma_0 < Z(s) / Z(s + 1)$ for all $s > 1$ (and in particular
  $\gamma_0 < Z(2k) / Z(2k + 1)$ for all $k \ge 1$).
* Exponential decay $R_s \to 0$ as $s \to +\infty$ and the asymptotic ratio limits
  $\lim_{s \to +\infty} Z(s) / Z(s + 1) = \gamma_0$ and
  $\lim_{k \to \infty} Z(2k) / Z(2k + 1) = \gamma_0$.
* The Gamma and central binomial prefactor identities
  $$\frac{\pi (2k - 1)!!}{2^k (k - 1)!} = \frac{\pi k}{4^k}\binom{2k}{k}
    = \sqrt{\pi}\,\frac{\Gamma(k + \tfrac{1}{2})}{\Gamma(k)}$$
  for every integer $k \ge 1$.

The prefactor identities and all `*_of_rh` conditional companions are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), while the unconditionalized headline theorems
discharge `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/

public section

open Filter Real Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2610_19175

/-! ### 1. Multiplicity decomposition and first-ordinate factorization -/

private lemma summable_sigma_distinctZeroOrdinate_rpow
    (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Σ n : ℕ, Fin (distinctZeroMult n) ↦
      (distinctZeroOrdinate p.1) ^ (-s)) := by
  have hsum : Summable (fun p : Σ n : ℕ, Fin (distinctZeroMult n) ↦
      zeroOrdinate ((upperHalfZeroEquivSigmaDistinct hRH).symm p) ^ (-s)) :=
    (upperHalfZeroEquivSigmaDistinct hRH).symm.summable_iff.mpr (summable_zeroOrdinate_rpow hs)
  simpa only [zeroOrdinate_upperHalfZeroEquivSigmaDistinct_symm] using hsum

private lemma summable_distinctZeroMult_mul_rpow
    (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ (distinctZeroMult n : ℝ) * (distinctZeroOrdinate n) ^ (-s)) := by
  have hsigma := (summable_sigma_distinctZeroOrdinate_rpow hRH hs).sigma
  refine hsigma.congr fun n ↦ ?_
  simp [tsum_fintype]

/-- Under the Riemann hypothesis (explicit hypothesis form), the real secondary zeta function
decomposes over the strictly increasing distinct positive zero ordinates weighted by their
vanishing multiplicities. -/
theorem secondaryZetaReal_eq_tsum_distinct_of_rh (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    secondaryZetaReal s =
      ∑' n : ℕ, (distinctZeroMult n : ℝ) * (distinctZeroOrdinate n) ^ (-s) := by
  rw [secondaryZetaReal_def,
    ← (upperHalfZeroEquivSigmaDistinct hRH).symm.tsum_eq
      (fun i : Complex.UpperHalfZetaZeroIdx ↦ (zeroOrdinate i) ^ (-s))]
  simp_rw [zeroOrdinate_upperHalfZeroEquivSigmaDistinct_symm]
  rw [(summable_sigma_distinctZeroOrdinate_rpow hRH hs).tsum_sigma'
    (fun _ ↦ Summable.of_finite)]
  congr 1
  ext n
  simp [tsum_fintype]

/-- The real secondary zeta function decomposes over the strictly increasing distinct positive
zero ordinates weighted by their vanishing multiplicities (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_eq_tsum_distinct {s : ℝ} (hs : 1 < s) :
    secondaryZetaReal s =
      ∑' n : ℕ, (distinctZeroMult n : ℝ) * (distinctZeroOrdinate n) ^ (-s) :=
  secondaryZetaReal_eq_tsum_distinct_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

private lemma distinctZeroMult_zero_pos : (0 : ℝ) < (distinctZeroMult 0 : ℝ) :=
  Nat.cast_pos.mpr (distinctZeroMult_pos 0)

private lemma distinctZeroMult_zero_ne_zero : (distinctZeroMult 0 : ℝ) ≠ 0 :=
  distinctZeroMult_zero_pos.ne'

private lemma firstZeroRemainder_term_eq (n : ℕ) (s : ℝ) :
    ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
        (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s =
      ((distinctZeroMult 0 : ℝ)⁻¹ * firstZeroOrdinate ^ s) *
        ((distinctZeroMult (n + 1) : ℝ) * (distinctZeroOrdinate (n + 1)) ^ (-s)) := by
  have hγ1 : 0 ≤ firstZeroOrdinate := firstZeroOrdinate_pos.le
  have hγn : 0 ≤ distinctZeroOrdinate (n + 1) := (distinctZeroOrdinate_pos (n + 1)).le
  rw [Real.div_rpow hγ1 hγn, Real.rpow_neg hγn, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Under the Riemann hypothesis (explicit hypothesis form), the higher-zero tail series defining
`firstZeroRemainder s` converges for every real $s > 1$. -/
theorem summable_firstZeroRemainder_of_rh (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦
      ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
        (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s) := by
  have hshift : Summable (fun n : ℕ ↦
      (distinctZeroMult (n + 1) : ℝ) * (distinctZeroOrdinate (n + 1)) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr (summable_distinctZeroMult_mul_rpow hRH hs)
  have hmul := hshift.mul_left ((distinctZeroMult 0 : ℝ)⁻¹ * firstZeroOrdinate ^ s)
  exact hmul.congr fun n ↦ (firstZeroRemainder_term_eq n s).symm

/-- The higher-zero tail series defining `firstZeroRemainder s` converges for every real $s > 1$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem summable_firstZeroRemainder {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦
      ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
        (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s) :=
  summable_firstZeroRemainder_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- Factorization of the real secondary zeta function around the first positive zero ordinate:
$Z(s) = m_0 \gamma_0^{-s} (1 + R_s)$ for $s > 1$ under explicit `RiemannHypothesis`. -/
theorem secondaryZetaReal_eq_mul_one_add_firstZeroRemainder_of_rh
    (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    secondaryZetaReal s =
      (distinctZeroMult 0 : ℝ) * firstZeroOrdinate ^ (-s) * (1 + firstZeroRemainder s) := by
  have hsum := summable_distinctZeroMult_mul_rpow hRH hs
  have hrem := summable_firstZeroRemainder_of_rh hRH hs
  rw [secondaryZetaReal_eq_tsum_distinct_of_rh hRH hs, hsum.tsum_eq_zero_add,
    ← firstZeroOrdinate_def, firstZeroRemainder_def, mul_add, mul_one, ← hrem.tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [firstZeroRemainder_term_eq n s]
  have hm0 : (distinctZeroMult 0 : ℝ) ≠ 0 := distinctZeroMult_zero_ne_zero
  have hγ1 : firstZeroOrdinate ^ (-s) * firstZeroOrdinate ^ s = 1 := by
    rw [← Real.rpow_add firstZeroOrdinate_pos, neg_add_cancel, Real.rpow_zero]
  calc (distinctZeroMult (n + 1) : ℝ) * (distinctZeroOrdinate (n + 1)) ^ (-s)
      = ((distinctZeroMult 0 : ℝ) * (distinctZeroMult 0 : ℝ)⁻¹) *
          (firstZeroOrdinate ^ (-s) * firstZeroOrdinate ^ s) *
          ((distinctZeroMult (n + 1) : ℝ) * (distinctZeroOrdinate (n + 1)) ^ (-s)) := by
        rw [mul_inv_cancel₀ hm0, hγ1, one_mul, one_mul]
    _ = (distinctZeroMult 0 : ℝ) * firstZeroOrdinate ^ (-s) *
          (((distinctZeroMult 0 : ℝ)⁻¹ * firstZeroOrdinate ^ s) *
            ((distinctZeroMult (n + 1) : ℝ) * (distinctZeroOrdinate (n + 1)) ^ (-s))) := by
        ring

/-- Factorization of the real secondary zeta function around the first positive zero ordinate:
$Z(s) = m_0 \gamma_0^{-s} (1 + R_s)$ for $s > 1$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_eq_mul_one_add_firstZeroRemainder {s : ℝ} (hs : 1 < s) :
    secondaryZetaReal s =
      (distinctZeroMult 0 : ℝ) * firstZeroOrdinate ^ (-s) * (1 + firstZeroRemainder s) :=
  secondaryZetaReal_eq_mul_one_add_firstZeroRemainder_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-! ### 2. Positivity, strict monotonicity, and lower bound by the first ordinate -/

private lemma firstZeroRemainder_term_pos (n : ℕ) (s : ℝ) :
    0 < ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
      (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s := by
  refine mul_pos (div_pos (Nat.cast_pos.mpr (distinctZeroMult_pos (n + 1)))
    distinctZeroMult_zero_pos) ?_
  exact Real.rpow_pos_of_pos (div_pos firstZeroOrdinate_pos (distinctZeroOrdinate_pos (n + 1))) s

/-- Under the Riemann hypothesis (explicit hypothesis form), the higher-zero tail ratio $R_s$ is
strictly positive for every $s > 1$. -/
theorem firstZeroRemainder_pos_of_rh (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    0 < firstZeroRemainder s := by
  rw [firstZeroRemainder_def]
  exact (summable_firstZeroRemainder_of_rh hRH hs).tsum_pos
    (fun n ↦ (firstZeroRemainder_term_pos n s).le) 0 (firstZeroRemainder_term_pos 0 s)

/-- The higher-zero tail ratio $R_s$ is strictly positive for every $s > 1$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem firstZeroRemainder_pos {s : ℝ} (hs : 1 < s) :
    0 < firstZeroRemainder s :=
  firstZeroRemainder_pos_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- Under the Riemann hypothesis (explicit hypothesis form), the real secondary zeta function
$Z(s)$ is strictly positive for every $s > 1$. -/
theorem secondaryZetaReal_pos_of_rh (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    0 < secondaryZetaReal s := by
  rw [secondaryZetaReal_eq_mul_one_add_firstZeroRemainder_of_rh hRH hs]
  refine mul_pos (mul_pos distinctZeroMult_zero_pos
    (Real.rpow_pos_of_pos firstZeroOrdinate_pos (-s))) ?_
  linarith [firstZeroRemainder_pos_of_rh hRH hs]

/-- The real secondary zeta function $Z(s)$ is strictly positive for every $s > 1$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_pos {s : ℝ} (hs : 1 < s) :
    0 < secondaryZetaReal s :=
  secondaryZetaReal_pos_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- Under the Riemann hypothesis (explicit hypothesis form), $s \mapsto R_s$ is strictly antitone
on $(1, \infty)$. -/
theorem strictAntiOn_firstZeroRemainder_of_rh (hRH : RiemannHypothesis) :
    StrictAntiOn firstZeroRemainder (Ioi (1 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hs12
  rw [firstZeroRemainder_def, firstZeroRemainder_def]
  refine (summable_firstZeroRemainder_of_rh hRH hs₁).tsum_lt_tsum_of_nonneg (i := 0)
    (fun n ↦ (firstZeroRemainder_term_pos n s₂).le) (fun n ↦ ?_) ?_
  · have hbase_pos : 0 < firstZeroOrdinate / distinctZeroOrdinate (n + 1) :=
      div_pos firstZeroOrdinate_pos (distinctZeroOrdinate_pos (n + 1))
    have hbase_lt : firstZeroOrdinate / distinctZeroOrdinate (n + 1) < 1 := by
      rw [div_lt_one (distinctZeroOrdinate_pos (n + 1)), firstZeroOrdinate_def]
      exact strictMono_distinctZeroOrdinate (Nat.zero_lt_succ n)
    have hrpow_lt := Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hs12
    have hmult_pos : 0 < (distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ) :=
      div_pos (Nat.cast_pos.mpr (distinctZeroMult_pos (n + 1))) distinctZeroMult_zero_pos
    exact (mul_lt_mul_of_pos_left hrpow_lt hmult_pos).le
  · have hbase_pos : 0 < firstZeroOrdinate / distinctZeroOrdinate 1 :=
      div_pos firstZeroOrdinate_pos (distinctZeroOrdinate_pos 1)
    have hbase_lt : firstZeroOrdinate / distinctZeroOrdinate 1 < 1 := by
      rw [div_lt_one (distinctZeroOrdinate_pos 1), firstZeroOrdinate_def]
      exact strictMono_distinctZeroOrdinate Nat.zero_lt_one
    have hrpow_lt := Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hs12
    have hmult_pos : 0 < (distinctZeroMult 1 : ℝ) / (distinctZeroMult 0 : ℝ) :=
      div_pos (Nat.cast_pos.mpr (distinctZeroMult_pos 1)) distinctZeroMult_zero_pos
    exact mul_lt_mul_of_pos_left hrpow_lt hmult_pos

/-- $s \mapsto R_s$ is strictly antitone on $(1, \infty)$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem strictAntiOn_firstZeroRemainder :
    StrictAntiOn firstZeroRemainder (Ioi (1 : ℝ)) :=
  strictAntiOn_firstZeroRemainder_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Under the Riemann hypothesis (explicit hypothesis form), $R_{s+1} < R_s$ for every real
$s > 1$. -/
theorem firstZeroRemainder_succ_lt_of_rh (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    firstZeroRemainder (s + 1) < firstZeroRemainder s := by
  have hs1 : s + 1 ∈ Ioi (1 : ℝ) := by
    rw [mem_Ioi]
    linarith
  exact strictAntiOn_firstZeroRemainder_of_rh hRH hs hs1 (lt_add_one s)

/-- $R_{s+1} < R_s$ for every real $s > 1$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem firstZeroRemainder_succ_lt {s : ℝ} (hs : 1 < s) :
    firstZeroRemainder (s + 1) < firstZeroRemainder s :=
  firstZeroRemainder_succ_lt_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- Exact ratio identity $Z(s) / Z(s + 1) = \gamma_0 (1 + R_s) / (1 + R_{s+1})$ for $s > 1$
under explicit `RiemannHypothesis`. -/
theorem secondaryZetaReal_ratio_eq_of_rh (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    secondaryZetaReal s / secondaryZetaReal (s + 1) =
      firstZeroOrdinate * ((1 + firstZeroRemainder s) / (1 + firstZeroRemainder (s + 1))) := by
  rw [secondaryZetaReal_eq_mul_one_add_firstZeroRemainder_of_rh hRH hs,
    secondaryZetaReal_eq_mul_one_add_firstZeroRemainder_of_rh hRH (by linarith : 1 < s + 1)]
  have hm0 : (distinctZeroMult 0 : ℝ) ≠ 0 := distinctZeroMult_zero_ne_zero
  have hγs1 : firstZeroOrdinate ^ (-(s + 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos firstZeroOrdinate_pos (-(s + 1))).ne'
  have hpow_rel :
      firstZeroOrdinate ^ (-s) = firstZeroOrdinate * firstZeroOrdinate ^ (-(s + 1)) := by
    calc firstZeroOrdinate ^ (-s)
        = firstZeroOrdinate ^ ((1 : ℝ) + -(s + 1)) := by ring_nf
      _ = firstZeroOrdinate ^ (1 : ℝ) * firstZeroOrdinate ^ (-(s + 1)) :=
          Real.rpow_add firstZeroOrdinate_pos _ _
      _ = firstZeroOrdinate * firstZeroOrdinate ^ (-(s + 1)) := by rw [Real.rpow_one]
  rw [hpow_rel]
  field_simp [hm0, hγs1]

/-- Exact ratio identity $Z(s) / Z(s + 1) = \gamma_0 (1 + R_s) / (1 + R_{s+1})$ for $s > 1$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_ratio_eq {s : ℝ} (hs : 1 < s) :
    secondaryZetaReal s / secondaryZetaReal (s + 1) =
      firstZeroOrdinate * ((1 + firstZeroRemainder s) / (1 + firstZeroRemainder (s + 1))) :=
  secondaryZetaReal_ratio_eq_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- Under the Riemann hypothesis (explicit hypothesis form), every consecutive ratio
$Z(s) / Z(s + 1)$ ($s > 1$) lies strictly above the first positive zero ordinate $\gamma_0$. -/
theorem firstZeroOrdinate_lt_secondaryZetaReal_ratio_of_rh
    (hRH : RiemannHypothesis) {s : ℝ} (hs : 1 < s) :
    firstZeroOrdinate < secondaryZetaReal s / secondaryZetaReal (s + 1) := by
  rw [secondaryZetaReal_ratio_eq_of_rh hRH hs]
  have hR1_pos : 0 < 1 + firstZeroRemainder (s + 1) := by
    linarith [firstZeroRemainder_pos_of_rh hRH (by linarith : 1 < s + 1)]
  have hquot_gt : 1 < (1 + firstZeroRemainder s) / (1 + firstZeroRemainder (s + 1)) := by
    rw [one_lt_div hR1_pos]
    linarith [firstZeroRemainder_succ_lt_of_rh hRH hs]
  nlinarith [firstZeroOrdinate_pos]

/-- Every consecutive ratio $Z(s) / Z(s + 1)$ ($s > 1$) lies strictly above the first positive
zero ordinate $\gamma_0$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem firstZeroOrdinate_lt_secondaryZetaReal_ratio {s : ℝ} (hs : 1 < s) :
    firstZeroOrdinate < secondaryZetaReal s / secondaryZetaReal (s + 1) :=
  firstZeroOrdinate_lt_secondaryZetaReal_ratio_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero hs

/-- Under the Riemann hypothesis (explicit hypothesis form), every even-to-odd ratio
$Z(2k) / Z(2k + 1)$ ($k \ge 1$) lies strictly above the first positive zero ordinate $\gamma_0$. -/
theorem firstZeroOrdinate_lt_secondaryZetaReal_even_odd_ratio_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    firstZeroOrdinate < secondaryZetaReal (2 * k) / secondaryZetaReal (2 * k + 1) := by
  have hs : (1 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 1 < 2 * k)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    firstZeroOrdinate_lt_secondaryZetaReal_ratio_of_rh hRH hs

/-- Every even-to-odd ratio $Z(2k) / Z(2k + 1)$ ($k \ge 1$) lies strictly above the first positive
zero ordinate $\gamma_0$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem firstZeroOrdinate_lt_secondaryZetaReal_even_odd_ratio {k : ℕ} (hk : 1 ≤ k) :
    firstZeroOrdinate < secondaryZetaReal (2 * k) / secondaryZetaReal (2 * k + 1) :=
  firstZeroOrdinate_lt_secondaryZetaReal_even_odd_ratio_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-! ### 3. Asymptotic convergence to the first positive zero ordinate -/

private lemma firstZeroRemainder_le_geom (hRH : RiemannHypothesis) {s : ℝ} (hs : 2 ≤ s) :
    firstZeroRemainder s ≤
      (firstZeroOrdinate / distinctZeroOrdinate 1) ^ (s - 2) * firstZeroRemainder 2 := by
  have hs1 : 1 < s := by linarith
  have htwo : (1 : ℝ) < 2 := one_lt_two
  rw [firstZeroRemainder_def, firstZeroRemainder_def,
    ← (summable_firstZeroRemainder_of_rh hRH htwo).tsum_mul_left]
  refine (summable_firstZeroRemainder_of_rh hRH hs1).tsum_le_tsum (fun n ↦ ?_)
    ((summable_firstZeroRemainder_of_rh hRH htwo).mul_left _)
  have hbase_pos : 0 < firstZeroOrdinate / distinctZeroOrdinate (n + 1) :=
    div_pos firstZeroOrdinate_pos (distinctZeroOrdinate_pos (n + 1))
  have hbase_le :
      firstZeroOrdinate / distinctZeroOrdinate (n + 1) ≤
        firstZeroOrdinate / distinctZeroOrdinate 1 := by
    refine div_le_div_of_nonneg_left firstZeroOrdinate_pos.le (distinctZeroOrdinate_pos 1) ?_
    exact strictMono_distinctZeroOrdinate.monotone (Nat.succ_le_succ (Nat.zero_le n))
  have hrpow_le :
      (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (s - 2) ≤
        (firstZeroOrdinate / distinctZeroOrdinate 1) ^ (s - 2) :=
    Real.rpow_le_rpow hbase_pos.le hbase_le (sub_nonneg.mpr hs)
  have hsplit :
      (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s =
        (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (s - 2) *
          (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (2 : ℝ) := by
    rw [← Real.rpow_add hbase_pos, sub_add_cancel]
  have hmult_nonneg : 0 ≤ (distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
          (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ s
      = ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
          ((firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (s - 2) *
            (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (2 : ℝ)) := by
        rw [hsplit]
    _ ≤ ((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
          ((firstZeroOrdinate / distinctZeroOrdinate 1) ^ (s - 2) *
            (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hmult_nonneg
        exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hbase_pos.le _)
    _ = (firstZeroOrdinate / distinctZeroOrdinate 1) ^ (s - 2) *
          (((distinctZeroMult (n + 1) : ℝ) / (distinctZeroMult 0 : ℝ)) *
            (firstZeroOrdinate / distinctZeroOrdinate (n + 1)) ^ (2 : ℝ)) := by
        ring

/-- Under the Riemann hypothesis (explicit hypothesis form), the higher-zero tail ratio decays to
zero: $\lim_{s \to +\infty} R_s = 0$. -/
theorem tendsto_firstZeroRemainder_atTop_of_rh (hRH : RiemannHypothesis) :
    Tendsto firstZeroRemainder atTop (𝓝 0) := by
  have hbase_pos : 0 < firstZeroOrdinate / distinctZeroOrdinate 1 :=
    div_pos firstZeroOrdinate_pos (distinctZeroOrdinate_pos 1)
  have hbase_lt : firstZeroOrdinate / distinctZeroOrdinate 1 < 1 := by
    rw [div_lt_one (distinctZeroOrdinate_pos 1), firstZeroOrdinate_def]
    exact strictMono_distinctZeroOrdinate Nat.zero_lt_one
  have hshift : Tendsto (fun s : ℝ ↦ s - 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-2) tendsto_id
  have hpow : Tendsto (fun s : ℝ ↦ (firstZeroOrdinate / distinctZeroOrdinate 1) ^ (s - 2))
      atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hbase_lt).comp hshift
  have hupper : Tendsto
      (fun s : ℝ ↦ (firstZeroOrdinate / distinctZeroOrdinate 1) ^ (s - 2) * firstZeroRemainder 2)
      atTop (𝓝 0) := by
    simpa using hpow.mul_const (firstZeroRemainder 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact (firstZeroRemainder_pos_of_rh hRH hs).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact firstZeroRemainder_le_geom hRH hs

/-- The higher-zero tail ratio decays to zero: $\lim_{s \to +\infty} R_s = 0$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem tendsto_firstZeroRemainder_atTop :
    Tendsto firstZeroRemainder atTop (𝓝 0) :=
  tendsto_firstZeroRemainder_atTop_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Under the Riemann hypothesis (explicit hypothesis form),
$\lim_{s \to +\infty} Z(s) / Z(s + 1) = \gamma_0$. -/
theorem tendsto_secondaryZetaReal_ratio_atTop_of_rh (hRH : RiemannHypothesis) :
    Tendsto (fun s : ℝ ↦ secondaryZetaReal s / secondaryZetaReal (s + 1))
      atTop (𝓝 firstZeroOrdinate) := by
  have hR0 := tendsto_firstZeroRemainder_atTop_of_rh hRH
  have hR1 : Tendsto (fun s : ℝ ↦ firstZeroRemainder (s + 1)) atTop (𝓝 0) :=
    hR0.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hnum : Tendsto (fun s : ℝ ↦ 1 + firstZeroRemainder s) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hR0
  have hden : Tendsto (fun s : ℝ ↦ 1 + firstZeroRemainder (s + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hR1
  have hlim : Tendsto
      (fun s : ℝ ↦
        firstZeroOrdinate * ((1 + firstZeroRemainder s) / (1 + firstZeroRemainder (s + 1))))
      atTop (𝓝 firstZeroOrdinate) := by
    simpa using tendsto_const_nhds.mul (hnum.div hden one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  exact (secondaryZetaReal_ratio_eq_of_rh hRH hs).symm

/-- $\lim_{s \to +\infty} Z(s) / Z(s + 1) = \gamma_0$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem tendsto_secondaryZetaReal_ratio_atTop :
    Tendsto (fun s : ℝ ↦ secondaryZetaReal s / secondaryZetaReal (s + 1))
      atTop (𝓝 firstZeroOrdinate) :=
  tendsto_secondaryZetaReal_ratio_atTop_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Under the Riemann hypothesis (explicit hypothesis form),
$\lim_{k \to \infty} Z(2k) / Z(2k + 1) = \gamma_0$. -/
theorem tendsto_secondaryZetaReal_even_odd_ratio_of_rh (hRH : RiemannHypothesis) :
    Tendsto (fun k : ℕ ↦ secondaryZetaReal (2 * k) / secondaryZetaReal (2 * k + 1))
      atTop (𝓝 firstZeroOrdinate) := by
  have h2k : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hcomp := (tendsto_secondaryZetaReal_ratio_atTop_of_rh hRH).comp h2k
  refine hcomp.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]

/-- $\lim_{k \to \infty} Z(2k) / Z(2k + 1) = \gamma_0$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem tendsto_secondaryZetaReal_even_odd_ratio :
    Tendsto (fun k : ℕ ↦ secondaryZetaReal (2 * k) / secondaryZetaReal (2 * k + 1))
      atTop (𝓝 firstZeroOrdinate) :=
  tendsto_secondaryZetaReal_even_odd_ratio_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-! ### 4. Gamma and central binomial prefactor identities -/

private lemma doubleFactorial_two_mul_sub_one_nat {k : ℕ} (hk : 1 ≤ k) :
    k * ((2 * k).choose k) * (k - 1)! = 2 ^ k * (2 * k - 1)‼ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hchoose := Nat.choose_mul_factorial_mul_factorial
    (Nat.le_mul_of_pos_left (m + 1) zero_lt_two)
  have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  rw [hsub] at hchoose
  have hfact : (2 * (m + 1))! = 2 ^ (m + 1) * (m + 1)! * (2 * (m + 1) - 1)‼ := by
    have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hidx, Nat.factorial_eq_mul_doubleFactorial (2 * m + 1), ← hidx,
      Nat.doubleFactorial_two_mul (m + 1)]
    congr 1
  have hm_pos : 0 < (m + 1)! := Nat.factorial_pos (m + 1)
  have hcancel : (2 * (m + 1)).choose (m + 1) * (m + 1)! = 2 ^ (m + 1) * (2 * (m + 1) - 1)‼ := by
    apply Nat.eq_of_mul_eq_mul_right hm_pos
    rw [hchoose, hfact]
    ring
  calc (m + 1) * (2 * (m + 1)).choose (m + 1) * m !
      = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m !) := by ring
    _ = (2 * (m + 1)).choose (m + 1) * (m + 1)! := by rw [← Nat.factorial_succ]
    _ = 2 ^ (m + 1) * (2 * (m + 1) - 1)‼ := hcancel

/-- Central binomial form of the even-to-odd integral prefactor for every $k \ge 1$:
$$\frac{\pi (2k - 1)!!}{2^k (k - 1)!} = \frac{\pi k}{4^k}\binom{2k}{k}.$$ -/
theorem pi_mul_doubleFactorial_div_eq_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    Real.pi * ((2 * k - 1).doubleFactorial : ℝ) / (2 ^ k * ((k - 1).factorial : ℝ)) =
      Real.pi * (k : ℝ) / (4 ^ k) * ((2 * k).choose k : ℝ) := by
  have hnat :
      ((k * ((2 * k).choose k) * (k - 1)! : ℕ) : ℝ) =
        ((2 ^ k * (2 * k - 1)‼ : ℕ) : ℝ) :=
    congrArg Nat.cast (doubleFactorial_two_mul_sub_one_nat hk)
  push_cast at hnat
  have h2pow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h4pow : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hfact : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h4pow]
  calc Real.pi * ((2 * k - 1).doubleFactorial : ℝ) / (2 ^ k * ((k - 1).factorial : ℝ))
      = Real.pi * ((2 : ℝ) ^ k * ((2 * k - 1).doubleFactorial : ℝ)) /
          (((2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((k - 1).factorial : ℝ)) := by
        field_simp [h2pow, hfact]
    _ = Real.pi * ((k : ℝ) * ((2 * k).choose k : ℝ) * ((k - 1).factorial : ℝ)) /
          (((2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((k - 1).factorial : ℝ)) := by
        rw [← hnat]
    _ = Real.pi * (k : ℝ) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((2 * k).choose k : ℝ) := by
        field_simp [h2pow, hfact]

/-- Gamma-function form of the even-to-odd integral prefactor for every $k \ge 1$:
$$\frac{\pi (2k - 1)!!}{2^k (k - 1)!}
  = \sqrt{\pi}\,\frac{\Gamma(k + \tfrac{1}{2})}{\Gamma(k)}.$$ -/
theorem pi_mul_doubleFactorial_div_eq_gamma_ratio {k : ℕ} (hk : 1 ≤ k) :
    Real.pi * ((2 * k - 1).doubleFactorial : ℝ) / (2 ^ k * ((k - 1).factorial : ℝ)) =
      Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one, Real.Gamma_nat_add_half (m + 1), Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial m]
  have h2pow : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
  have hfact : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsqrt : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc Real.pi * ((2 * (m + 1) - 1)‼ : ℝ) / (2 ^ (m + 1) * (m ! : ℝ))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) * ((2 * (m + 1) - 1)‼ : ℝ) /
          (2 ^ (m + 1) * (m ! : ℝ)) := by
        rw [hsqrt]
    _ = Real.sqrt Real.pi * (((2 * (m + 1) - 1)‼ : ℝ) * Real.sqrt Real.pi / 2 ^ (m + 1)) /
          (m ! : ℝ) := by
        field_simp [h2pow, hfact]

/-- Direct equality between the central binomial and Gamma forms of the even-to-odd prefactor
for every $k \ge 1$. -/
theorem pi_mul_centralBinom_div_eq_gamma_ratio {k : ℕ} (hk : 1 ≤ k) :
    Real.pi * (k : ℝ) / (4 ^ k) * ((2 * k).choose k : ℝ) =
      Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (k : ℝ) :=
  (pi_mul_doubleFactorial_div_eq_centralBinom hk).symm.trans
    (pi_mul_doubleFactorial_div_eq_gamma_ratio hk)

end Papers.arxiv_2610_19175

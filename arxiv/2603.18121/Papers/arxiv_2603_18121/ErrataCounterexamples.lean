module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Pasteka, "One one type of
   ud-preserving mapping", arXiv:2603.18121 (v3), https://arxiv.org/abs/2603.18121. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2603_18121.Mapping

import TauCeti.Data.Fin.Basic

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies

This module constructs explicit genuine-carrier counterexamples on canonical mixed-radix Cantor
expansions (`Real.cantorDigit`, `Real.cantorSeriesSum`, `udPermMap`) satisfying all standing
hypotheses of Milan Paštéka, *On one type of ud-preserving mapping* (`arXiv:2603.18121v3`) —
pairwise coprime radix sequences $m : \mathbb{N} \to \mathbb{N}$, full-length cyclic coordinate
permutations $\pi_i \in \mathrm{Perm}(\mathrm{Fin}(m_i))$ (`Equiv.Perm.cycleType`,
`(π i).cycleType = {m i}`), and genuine points in $[0, 1)$ and $[0, 1]$ — for the four statement
discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- Canonical odd prime radix sequence: `oddPrimeRadix`, `oddPrimeRadix_zero`,
  `three_le_oddPrimeRadix`, `pairwise_coprime_oddPrimeRadix`.
- Carry-producing cyclic shift counterexample at $\alpha = 1/3$ via `(finRotate _)⁻¹`:
  `udPermMap_finRotate_inv_one_third`, `iterate_udPermMap_finRotate_inv_one_third`,
  `counterexample_eq_suma`, `counterexample_point_seven`, `counterexample_thm_iter`.
- Euclidean discontinuity under all full-length cyclic systems: `not_continuousOn_udPermMap`,
  `not_uniformContinuousOn_udPermMap`.
- Full-cycle system differentiable at $0$ with derivative $-1$: `fifthPrimeRadix`,
  `pairwise_coprime_fifthPrimeRadix`, `zigzagAntitonePerm`, `cycleType_zigzagAntitonePerm`,
  `hasDerivWithinAt_udPermMap_zigzagAntitonePerm_zero`, `counterexample_point_nine_sign`.
- Secant-quotient negativity at maximal digits $a_s = m_s - 1$: `maxOddPrimeDigit`,
  `maxOddPrimeDigit_eq_cantorDigit_one`, `counterexample_point_eleven_secant`.

## Source correspondence

Corresponds to the statement-discrepancy analyses for
`Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`):
- Section 2, Eq. (4) (L189–192), Theorem 1 (L193–195), and
  Point 9 (L271–273): `udPermMap_finRotate_inv_one_third`,
  `iterate_udPermMap_finRotate_inv_one_third`, `counterexample_eq_suma`,
  `counterexample_point_seven`, `counterexample_thm_iter`.
- Section 2, Point 2 (L185–186): `not_continuousOn_udPermMap`,
  `not_uniformContinuousOn_udPermMap`.
- Section 3, Point 11 (L371–374):
  `hasDerivWithinAt_udPermMap_zigzagAntitonePerm_zero`, `counterexample_point_nine_sign`.
- Section 3, Point 13 (L391–393, referencing Point 12 at L384–387 and Eq. (11)
  at L365–369): `counterexample_point_eleven_secant`.

## Formalization Notes

Documents and verifies on genuine carriers the four statement discrepancies in
`Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`):
1. Under `(finRotate _)⁻¹` ($x \mapsto x - 1 \bmod m_i$) on `oddPrimeRadix` ($3, 5, 7, \dots$),
   $\alpha = 1/3 \in [0, 1)$ has canonical digits $(1, 0, 0, \dots)$ mapped to
   $(0, m_1 - 1, m_2 - 1, \dots)$, which sums back to $1/3$ via carry propagation, making $1/3$ a
   fixed point of $T_{\boldsymbol{\pi}}$ (outside $\mathbb{I}$ in v3) that refutes unrestricted
   coordinatewise iteration in Eq. (4), singleton zero-density (Point 9), and Theorem 1.
2. For every pairwise coprime radix sequence $m$ and full-length cyclic family $\pi$,
   $T_{\boldsymbol{\pi}}$ fails to be continuous (hence fails to be uniformly continuous) on
   $[0, 1]$ in the Euclidean topology (Point 2).
3. In Point 11, when $a_s = 0$ and $\ell_s = 1$, the secant denominator is
   $0 - 1 = -1$, so the derivative equals $\pi_s(1) - \pi_s(0)$ rather than $\pi_s(0) - \pi_s(1)$;
   `zigzagAntitonePerm` realizes a full-cycle system differentiable at $0$ with derivative $-1$
   while $\pi_s(0) - \pi_s(1) = 1$.
4. In Point 13, for $S = \mathbb{N}$, $\pi_s = (0\,1\,\dots\,m_s - 1)$, and the constant maximal
   digit sequence $a_s = m_s - 1$, every $\ell_s \ne a_s$ yields a strictly negative secant
   quotient, which cannot converge to $1$.
-/

public section

namespace Papers.arxiv_2603_18121

open Filter Function Set PaperLib
open scoped Topology

/-! ### Section 1: Canonical odd prime radix sequence -/

/-- The sequence of odd primes `3, 5, 7, 11, ...`, defined by `Nat.nth Nat.Prime (i + 1)`. -/
noncomputable def oddPrimeRadix (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 1)

/-- Definitional unfolding of `oddPrimeRadix`. -/
theorem oddPrimeRadix_def (i : ℕ) : oddPrimeRadix i = Nat.nth Nat.Prime (i + 1) := by rfl

/-- The initial radix `oddPrimeRadix 0` equals `3`. -/
@[simp]
theorem oddPrimeRadix_zero : oddPrimeRadix 0 = 3 := Nat.nth_prime_one_eq_three

private lemma prime_oddPrimeRadix (i : ℕ) : (oddPrimeRadix i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)

/-- Every radix `oddPrimeRadix i` is at least `3`. -/
theorem three_le_oddPrimeRadix (i : ℕ) : 3 ≤ oddPrimeRadix i := by
  rw [oddPrimeRadix_def, ← Nat.nth_prime_one_eq_three]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_left 1 i)

private lemma two_le_oddPrimeRadix (i : ℕ) : 2 ≤ oddPrimeRadix i :=
  le_trans (by decide : 2 ≤ 3) (three_le_oddPrimeRadix i)

private lemma one_le_oddPrimeRadix (i : ℕ) : 1 ≤ oddPrimeRadix i :=
  le_trans (by decide : 1 ≤ 3) (three_le_oddPrimeRadix i)

/-- Distinct terms of `oddPrimeRadix` are pairwise coprime. -/
theorem pairwise_coprime_oddPrimeRadix : Pairwise (Nat.Coprime on oddPrimeRadix) :=
  fun i j hij ↦ by
  have hne : oddPrimeRadix i ≠ oddPrimeRadix j := fun heq ↦
    hij (Nat.add_right_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq))
  exact (prime_oddPrimeRadix i).coprime_iff_not_dvd.mpr fun hdvd ↦
    hne ((Nat.prime_dvd_prime_iff_eq (prime_oddPrimeRadix i) (prime_oddPrimeRadix j)).mp hdvd)

private lemma singleDigit_cantorSeriesSum {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {k a : ℕ}
    (ha : a < m k) :
    Real.cantorSeriesSum m (fun j ↦ if j = k then a else 0) =
      (a : ℝ) / (Real.cantorBaseProd m (k + 1) : ℝ) ∧
      Real.cantorSeriesSum m (fun j ↦ if j = k then a else 0) ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j : ℕ, Real.cantorDigit m (Real.cantorSeriesSum m (fun j ↦ if j = k then a else 0)) j =
        if j = k then a else 0 := by
  let d : ℕ → ℕ := fun j ↦ if j = k then a else 0
  have hd : ∀ j, d j < m j := fun j ↦ by
    dsimp only [d]; split_ifs with hjk
    · exact hjk ▸ ha
    · exact Nat.zero_lt_of_lt (hm j)
  have hfreq : ∃ᶠ j in Filter.atTop, d j < m j - 1 := by
    rw [Filter.frequently_atTop]; intro M; refine ⟨max M (k + 1), le_max_left _ _, ?_⟩
    have := le_max_right M (k + 1); have := hm (max M (k + 1))
    dsimp only [d]; split_ifs <;> omega
  have hval : Real.cantorSeriesSum m d = (a : ℝ) / (Real.cantorBaseProd m (k + 1) : ℝ) := by
    rw [Real.cantorSeriesSum_eq_sum_add_tail hm hd (k + 1), Finset.sum_range_succ]
    have hp : (∑ j ∈ Finset.range k, (d j : ℝ) / (Real.cantorBaseProd m (j + 1) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [d, ne_of_lt (Finset.mem_range.mp hj)]
    have hz : ∀ r : ℕ, d (k + 1 + r) = 0 := fun r ↦ by dsimp only [d]; split_ifs <;> omega
    simp_rw [hp, hz, Nat.cast_zero, zero_div, tsum_zero, zero_add, add_zero]
    simp [d]
  exact ⟨hval, Real.cantorDigit_eq_of_cantorSeriesSum_eq hm hd hfreq⟩

/-! ### Section 2: Counterexample 1 — Carry-producing cyclic shift at `1 / 3` -/

private lemma finRotate_inv_zero_val {k : ℕ} (hk : 0 < k) :
    ((finRotate k)⁻¹ ⟨0, hk⟩).val = k - 1 := by
  have h : (finRotate k)⁻¹ ⟨0, hk⟩ = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    rw [Equiv.Perm.inv_def, (Equiv.symm_apply_eq (finRotate k)).mpr]
    refine Fin.ext ?_
    rw [Fin.coe_finRotate_eq_ite]
    simp [Nat.sub_add_cancel hk]
  exact congrArg Fin.val h

private lemma finRotate_inv_succ_val {k a : ℕ} (ha : a + 1 < k) :
    ((finRotate k)⁻¹ ⟨a + 1, ha⟩).val = a := by
  have h : (finRotate k)⁻¹ ⟨a + 1, ha⟩ = ⟨a, Nat.lt_of_succ_lt ha⟩ := by
    rw [Equiv.Perm.inv_def, (Equiv.symm_apply_eq (finRotate k)).mpr]
    exact Fin.ext (Fin.coe_finRotate_of_add_one_lt (i := ⟨a, Nat.lt_of_succ_lt ha⟩) ha).symm
  exact congrArg Fin.val h

private lemma cantorBaseProd_oddPrimeRadix_one : Real.cantorBaseProd oddPrimeRadix 1 = 3 := by
  rw [Real.cantorBaseProd_succ, Real.cantorBaseProd_zero, one_mul, oddPrimeRadix_zero]

private lemma cantorDigit_oddPrimeRadix_one_third :
    Real.cantorDigit oddPrimeRadix (1 / 3) 0 = 1 ∧
      ∀ j : ℕ, j ≠ 0 → Real.cantorDigit oddPrimeRadix (1 / 3) j = 0 := by
  obtain ⟨hval, _, hdig⟩ := singleDigit_cantorSeriesSum two_le_oddPrimeRadix
    (k := 0) (a := 1) (by rw [oddPrimeRadix_zero]; decide)
  rw [cantorBaseProd_oddPrimeRadix_one] at hval
  have hval' : Real.cantorSeriesSum oddPrimeRadix (fun j ↦ if j = 0 then 1 else 0) = 1 / 3 := by
    norm_num at hval ⊢; exact hval
  rw [hval'] at hdig
  exact ⟨by simpa using hdig 0, fun j hj ↦ by simpa [hj] using hdig j⟩

/-- Under `(finRotate (oddPrimeRadix i))⁻¹` along `oddPrimeRadix`, the point `1 / 3 ∈ [0, 1)` is
a fixed point of `udPermMap`. -/
theorem udPermMap_finRotate_inv_one_third :
    udPermMap oddPrimeRadix (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹) (1 / 3) = 1 / 3 := by
  set π : (i : ℕ) → Equiv.Perm (Fin (oddPrimeRadix i)) :=
    fun i ↦ (finRotate (oddPrimeRadix i))⁻¹
  obtain ⟨hdig0, hdig_ne⟩ := cantorDigit_oddPrimeRadix_one_third
  rw [udPermMap_eq_sum_add_tail two_le_oddPrimeRadix π (1 / 3) 1, Finset.sum_range_one]
  have hp0 : applyPermDigit oddPrimeRadix π 0 (Real.cantorDigit oddPrimeRadix (1 / 3) 0) = 0 := by
    rw [hdig0, applyPermDigit_of_lt π (by rw [oddPrimeRadix_zero]; decide)]
    exact finRotate_inv_succ_val (a := 0) (by rw [oddPrimeRadix_zero]; decide)
  have htail_eq : ∀ k : ℕ, applyPermDigit oddPrimeRadix π (1 + k)
      (Real.cantorDigit oddPrimeRadix (1 / 3) (1 + k)) = oddPrimeRadix (1 + k) - 1 := fun k ↦ by
    have hpos : 0 < oddPrimeRadix (1 + k) := Nat.zero_lt_of_lt (three_le_oddPrimeRadix (1 + k))
    rw [hdig_ne (1 + k) (by omega), applyPermDigit_of_lt π hpos]
    exact finRotate_inv_zero_val hpos
  simp_rw [hp0, htail_eq, Nat.cast_zero, zero_div, zero_add]
  rw [Real.tsum_cantor_tail_max two_le_oddPrimeRadix 1, cantorBaseProd_oddPrimeRadix_one]
  norm_num

/-- Every iterate of `udPermMap oddPrimeRadix (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹)` fixes
`1 / 3`. -/
theorem iterate_udPermMap_finRotate_inv_one_third (n : ℕ) :
    (udPermMap oddPrimeRadix (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹))^[n] (1 / 3) = 1 / 3 :=
  Function.iterate_fixed udPermMap_finRotate_inv_one_third n

/-- Counterexample to unrestricted coordinatewise iteration: the second iterate of `udPermMap` at
`1 / 3` under `(finRotate _)⁻¹` does not equal the Cantor series obtained by applying
`(finRotate _)⁻¹ ^ 2` to each canonical digit of `1 / 3`. -/
theorem counterexample_eq_suma :
    (udPermMap oddPrimeRadix (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹))^[2] (1 / 3) ≠
      Real.cantorSeriesSum oddPrimeRadix
        (fun j ↦ applyPermDigit oddPrimeRadix
          (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹ ^ 2) j
          (Real.cantorDigit oddPrimeRadix (1 / 3) j)) := by
  rw [iterate_udPermMap_finRotate_inv_one_third 2]
  set π₂ : (i : ℕ) → Equiv.Perm (Fin (oddPrimeRadix i)) :=
    fun i ↦ (finRotate (oddPrimeRadix i))⁻¹ ^ 2
  have hd₂ : ∀ j, applyPermDigit oddPrimeRadix π₂ j
      (Real.cantorDigit oddPrimeRadix (1 / 3) j) < oddPrimeRadix j :=
    fun j ↦ applyPermDigit_lt π₂ (Real.cantorDigit_lt one_le_oddPrimeRadix (1 / 3) j)
  have hdecomp := Real.cantorSeriesSum_eq_sum_add_tail two_le_oddPrimeRadix hd₂ 1
  rw [Finset.sum_range_one] at hdecomp
  have h0 : applyPermDigit oddPrimeRadix π₂ 0 (Real.cantorDigit oddPrimeRadix (1 / 3) 0) = 2 := by
    rw [cantorDigit_oddPrimeRadix_one_third.1,
      applyPermDigit_of_lt π₂ (by rw [oddPrimeRadix_zero]; decide)]
    have hpos : 0 < oddPrimeRadix 0 := Nat.zero_lt_of_lt (three_le_oddPrimeRadix 0)
    have hstep1 : (finRotate (oddPrimeRadix 0))⁻¹ ⟨1, by rw [oddPrimeRadix_zero]; decide⟩ =
        ⟨0, hpos⟩ :=
      Fin.ext (finRotate_inv_succ_val (a := 0) (by rw [oddPrimeRadix_zero]; decide))
    simp only [π₂, pow_two, Equiv.Perm.mul_apply]
    rw [hstep1, finRotate_inv_zero_val hpos, oddPrimeRadix_zero]
  have htail_nn : 0 ≤ ∑' k : ℕ, (applyPermDigit oddPrimeRadix π₂ (1 + k)
      (Real.cantorDigit oddPrimeRadix (1 / 3) (1 + k)) : ℝ) /
      (Real.cantorBaseProd oddPrimeRadix (1 + k + 1) : ℝ) := tsum_nonneg fun _ ↦ by positivity
  rw [h0, cantorBaseProd_oddPrimeRadix_one] at hdecomp
  intro heq; linarith

/-- Counterexample to unrestricted singleton zero-density: the visit preimage of `{1 / 3}` along
the `(finRotate _)⁻¹` orbit of `1 / 3` under `oddPrimeRadix` has Buck outer measure density
`1`. -/
theorem counterexample_point_seven :
    Nat.buckOuterDensity
      ((fun n : ℕ ↦ (udPermMap oddPrimeRadix
        (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹))^[n] (1 / 3)) ⁻¹' {(1 / 3 : ℝ)}) = 1 := by
  have hpre : ((fun n : ℕ ↦ (udPermMap oddPrimeRadix
      (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹))^[n] (1 / 3)) ⁻¹' {(1 / 3 : ℝ)}) =
      Set.univ := Set.ext fun n ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff, iterate_udPermMap_finRotate_inv_one_third]
    exact iff_of_true rfl trivial
  have huniv : Nat.arithProg 0 1 = Set.univ :=
    Set.ext fun _ ↦ by simp [Nat.arithProg_def, Int.ModEq]
  rw [hpre, ← huniv, Nat.buckOuterDensity_arithProg le_rfl 0]
  norm_num

/-- Counterexample to unrestricted Buck equidistribution: the orbit of `1 / 3 ∈ [0, 1)` under
`(finRotate _)⁻¹` along `oddPrimeRadix` is not Buck equidistributed modulo `1`. -/
theorem counterexample_thm_iter :
    ¬ Real.IsBuckEquidistributedModOne
      (fun n : ℕ ↦ (udPermMap oddPrimeRadix
        (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹))^[n] (1 / 3)) := by
  rw [show (fun n : ℕ ↦ (udPermMap oddPrimeRadix
      (fun i ↦ (finRotate (oddPrimeRadix i))⁻¹))^[n] (1 / 3)) = fun _ ↦ (1 / 3 : ℝ) from
    funext iterate_udPermMap_finRotate_inv_one_third]
  exact Real.not_isBuckEquidistributedModOne_const (1 / 3)

/-! ### Section 3: Counterexample 2 — Euclidean discontinuity under full-length cycles -/

private lemma exists_three_le_of_pairwise_coprime {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) (hm : ∀ i, 2 ≤ m i) : ∃ k : ℕ, 3 ≤ m k := by
  by_contra! hlt
  have h0 : m 0 = 2 := by have := hm 0; have := hlt 0; omega
  have h1 : m 1 = 2 := by have := hm 1; have := hlt 1; omega
  have hc : Nat.Coprime (m 0) (m 1) := hcop (by decide : (0 : ℕ) ≠ 1)
  rw [h0, h1] at hc; exact absurd hc (by decide)

private def leftApproxDigits (m : ℕ → ℕ) (k c N j : ℕ) : ℕ :=
  if j < k then 0 else if j = k then c else if j ≤ k + N then m j - 1 else 0

private lemma leftApproxDigits_lt {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {k c : ℕ} (hc : c < m k)
    (N j : ℕ) : leftApproxDigits m k c N j < m j := by
  have hm_pos : 0 < m j := Nat.zero_lt_of_lt (hm j)
  dsimp only [leftApproxDigits]; split_ifs with h1 h2 h3
  · exact hm_pos
  · exact h2 ▸ hc
  · exact Nat.sub_lt hm_pos Nat.one_pos
  · exact hm_pos

private lemma frequently_leftApproxDigits_lt_pred {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (k c N : ℕ) : ∃ᶠ j in Filter.atTop, leftApproxDigits m k c N j < m j - 1 := by
  rw [Filter.frequently_atTop]; intro M; refine ⟨max M (k + N + 1), le_max_left _ _, ?_⟩
  have := le_max_right M (k + N + 1); have := hm (max M (k + N + 1))
  dsimp only [leftApproxDigits]; split_ifs <;> omega

private lemma two_le_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    2 ≤ k :=
  Equiv.Perm.two_le_of_mem_cycleType (hσ ▸ Multiset.mem_singleton_self k)

private lemma orderOf_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    orderOf σ = k := by
  rw [← Equiv.Perm.lcm_cycleType, hσ, Multiset.lcm_singleton, normalize_eq]

private lemma apply_ne_self_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) (x : Fin k) :
    σ x ≠ x := by
  have hcard : σ.support.card = k := by
    rw [← Equiv.Perm.sum_cycleType, hσ, Multiset.sum_singleton]
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_card σ.support (by simpa using hcard)
  exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)

private lemma no_fullCycle_const_step {M : ℕ} (hM : 3 ≤ M) {σ : Equiv.Perm (Fin M)}
    (hσ : σ.cycleType = {M}) (δ : ℤ)
    (hstep : ∀ c : ℕ, (hc : c + 1 < M) →
      ((σ ⟨c + 1, hc⟩).val : ℤ) - ((σ ⟨c, Nat.lt_of_succ_lt hc⟩).val : ℤ) = δ) :
    False := by
  have hM0 : 0 < M := by omega
  have hM1 : 1 < M := by omega
  have hlin : ∀ r : ℕ, (hr : r < M) →
      ((σ ⟨r, hr⟩).val : ℤ) = ((σ ⟨0, hM0⟩).val : ℤ) + (r : ℤ) * δ := fun r ↦ by
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; have h1 := ih (Nat.lt_of_succ_lt hr); have h2 := hstep r hr; push_cast; linarith
  have h0_lt : (σ ⟨0, hM0⟩).val < M := (σ ⟨0, hM0⟩).isLt
  have hlast_lt : (σ ⟨M - 1, Nat.sub_lt hM0 Nat.one_pos⟩).val < M :=
    (σ ⟨M - 1, Nat.sub_lt hM0 Nat.one_pos⟩).isLt
  have hlast_eq := hlin (M - 1) (Nat.sub_lt hM0 Nat.one_pos)
  have hδ_ne_zero : δ ≠ 0 := fun h0 ↦ by
    have heq := hstep 0 hM1; rw [h0, sub_eq_zero] at heq
    have hval : (1 : ℕ) = 0 := congrArg Fin.val (σ.injective (Fin.ext (Int.ofNat.inj heq)))
    omega
  have hδ_le_one : δ ≤ 1 := by
    by_contra! hgt
    have := mul_le_mul_of_nonneg_left hgt (Nat.cast_nonneg (α := ℤ) (M - 1)); omega
  have hneg_one_le : -1 ≤ δ := by
    by_contra! hlt
    have := mul_le_mul_of_nonneg_left (show δ ≤ -2 by omega) (Nat.cast_nonneg (α := ℤ) (M - 1))
    omega
  rcases (show δ = 1 ∨ δ = -1 by omega) with rfl | rfl
  · have h0_eq : (σ ⟨0, hM0⟩).val = 0 := by
      rw [mul_one, Nat.cast_sub (by omega)] at hlast_eq
      omega
    exact apply_ne_self_of_cycleType_eq_singleton hσ ⟨0, hM0⟩ (Fin.ext h0_eq)
  · have hσ0 : (σ ⟨0, hM0⟩).val = M - 1 := by omega
    have hval : ∀ x : Fin M, (σ x).val = M - 1 - x.val := fun x ↦ by
      have hx := hlin x.val x.isLt; rw [Fin.eta] at hx; have := x.isLt; omega
    have hsq : σ ^ 2 = 1 := by
      ext x; rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hval (σ x), hval x]
      have := x.isLt; omega
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
    rw [orderOf_of_cycleType_eq_singleton hσ] at hle; omega

private lemma leftApprox_eq_sum {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {k c : ℕ}
    (hc : c + 1 < m k) (N : ℕ) :
    Real.cantorSeriesSum m (leftApproxDigits m k c N) =
      (c : ℝ) / (Real.cantorBaseProd m (k + 1) : ℝ) + ∑ r ∈ Finset.range N,
        ((m (k + 1 + r) - 1 : ℕ) : ℝ) / (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ) := by
  have hdN := leftApproxDigits_lt hm (Nat.lt_of_succ_lt hc) N
  rw [Real.cantorSeriesSum_eq_sum_add_tail hm hdN (k + 1), Finset.sum_range_succ]
  have hp : (∑ j ∈ Finset.range k,
      (leftApproxDigits m k c N j : ℝ) / (Real.cantorBaseProd m (j + 1) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [leftApproxDigits, Finset.mem_range.mp hj]
  have hsN : Summable (fun r : ℕ ↦ (leftApproxDigits m k c N (k + 1 + r) : ℝ) /
      (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ)) :=
    (Real.summable_cantorSeries hm hdN).comp_injective (add_right_injective (k + 1))
  rw [hp, zero_add, show leftApproxDigits m k c N k = c by simp [leftApproxDigits],
    ← hsN.sum_add_tsum_nat_add N]
  have hz : ∀ r : ℕ, leftApproxDigits m k c N (k + 1 + (r + N)) = 0 := fun r ↦ by
    dsimp only [leftApproxDigits]; split_ifs <;> omega
  simp_rw [hz, Nat.cast_zero, zero_div, tsum_zero, add_zero]
  congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have := Finset.mem_range.mp hr
  rw [show leftApproxDigits m k c N (k + 1 + r) = m (k + 1 + r) - 1 by
    dsimp only [leftApproxDigits]; split_ifs <;> omega]

/-- When `m` is pairwise coprime and each `π i` is a full-length cyclic permutation on `Fin (m i)`
(`(π i).cycleType = {m i}`), `udPermMap m π` is never continuous on `[0, 1]`. -/
theorem not_continuousOn_udPermMap {m : ℕ → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    {π : (i : ℕ) → Equiv.Perm (Fin (m i))} (hπ : ∀ i, (π i).cycleType = {m i}) :
    ¬ ContinuousOn (udPermMap m π) (Set.Icc (0 : ℝ) 1) := by
  intro hcont
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  obtain ⟨k, hk3⟩ := exists_three_le_of_pairwise_coprime hcop hm
  have hBk_pos : (0 : ℝ) < (Real.cantorBaseProd m (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ (k + 1))
  let tailDiff : ℕ → ℝ := fun N ↦
    (∑' r : ℕ, (applyPermDigit m π (k + 1 + r)
        (if r < N then m (k + 1 + r) - 1 else 0) : ℝ) /
        (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ)) -
      ∑' r : ℕ, (applyPermDigit m π (k + 1 + r) 0 : ℝ) /
        (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ)
  have hlim_c : ∀ c : ℕ, (hc : c + 1 < m k) → Filter.Tendsto
      (fun N : ℕ ↦ ((((π k ⟨c, Nat.lt_of_succ_lt hc⟩).val : ℝ) - ((π k ⟨c + 1, hc⟩).val : ℝ)) /
        (Real.cantorBaseProd m (k + 1) : ℝ)) + tailDiff N) Filter.atTop (nhds 0) := fun c hc ↦ by
    obtain ⟨hx_val, hx_Ico, hdig_pos⟩ := singleDigit_cantorSeriesSum hm hc
    set x := Real.cantorSeriesSum m (fun j ↦ if j = k then c + 1 else 0)
    let xseq : ℕ → ℝ := fun N ↦ Real.cantorSeriesSum m (leftApproxDigits m k c N)
    have hxseq_mem : ∀ N, xseq N ∈ Set.Icc (0 : ℝ) 1 := fun N ↦
      Set.Ico_subset_Icc_self (Real.cantorDigit_eq_of_cantorSeriesSum_eq hm
        (leftApproxDigits_lt hm (Nat.lt_of_succ_lt hc) N)
        (frequently_leftApproxDigits_lt_pred hm k c N)).1
    have hxseq_tend : Filter.Tendsto xseq Filter.atTop (nhds x) := by
      have hmax_sum : Summable (fun r : ℕ ↦
          ((m (k + 1 + r) - 1 : ℕ) : ℝ) / (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ)) :=
        (Real.summable_cantorSeries hm
          (fun j ↦ Nat.sub_lt (hm₁ j) Nat.one_pos)).comp_injective (add_right_injective (k + 1))
      have ht := tendsto_const_nhds (x := (c : ℝ) / (Real.cantorBaseProd m (k + 1) : ℝ)).add
        hmax_sum.hasSum.tendsto_sum_nat
      rw [Real.tsum_cantor_tail_max hm (k + 1),
        show (c : ℝ) / (Real.cantorBaseProd m (k + 1) : ℝ) +
          (1 : ℝ) / (Real.cantorBaseProd m (k + 1) : ℝ) = x by
          rw [hx_val, Nat.cast_add, Nat.cast_one, add_div]] at ht
      exact ht.congr fun N ↦ (leftApprox_eq_sum hm hc N).symm
    have hmap_tend := ((hcont x (Set.Ico_subset_Icc_self hx_Ico)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hxseq_tend, Filter.Eventually.of_forall hxseq_mem⟩)).sub
      (tendsto_const_nhds (x := udPermMap m π x))
    rw [sub_self] at hmap_tend
    refine hmap_tend.congr fun N ↦ ?_
    have hdigN := (Real.cantorDigit_eq_of_cantorSeriesSum_eq hm
      (leftApproxDigits_lt hm (Nat.lt_of_succ_lt hc) N)
      (frequently_leftApproxDigits_lt_pred hm k c N)).2
    dsimp only [Function.comp_apply]
    rw [udPermMap_eq_sum_add_tail hm π (xseq N) (k + 1),
      udPermMap_eq_sum_add_tail hm π x (k + 1), Finset.sum_range_succ, Finset.sum_range_succ]
    have hpref_eq :
        (∑ j ∈ Finset.range k, (applyPermDigit m π j (Real.cantorDigit m (xseq N) j) : ℝ) /
          (Real.cantorBaseProd m (j + 1) : ℝ)) =
        ∑ j ∈ Finset.range k, (applyPermDigit m π j (Real.cantorDigit m x j) : ℝ) /
          (Real.cantorBaseProd m (j + 1) : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk := Finset.mem_range.mp hj
        rw [hdigN j, hdig_pos j]; simp [leftApproxDigits, hjk, ne_of_lt hjk]
    have hkN : applyPermDigit m π k (Real.cantorDigit m (xseq N) k) =
        (π k ⟨c, Nat.lt_of_succ_lt hc⟩).val := by
      rw [hdigN k, show leftApproxDigits m k c N k = c by simp [leftApproxDigits],
        applyPermDigit_of_lt π (Nat.lt_of_succ_lt hc)]
    have hkx : applyPermDigit m π k (Real.cantorDigit m x k) = (π k ⟨c + 1, hc⟩).val := by
      rw [hdig_pos k]; simp only [↓reduceIte]; exact applyPermDigit_of_lt π hc
    have htailN : (∑' r : ℕ, (applyPermDigit m π (k + 1 + r)
          (Real.cantorDigit m (xseq N) (k + 1 + r)) : ℝ) /
          (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ)) =
        ∑' r : ℕ, (applyPermDigit m π (k + 1 + r)
          (if r < N then m (k + 1 + r) - 1 else 0) : ℝ) /
          (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ) := tsum_congr fun r ↦ by
      rw [hdigN (k + 1 + r), show leftApproxDigits m k c N (k + 1 + r) =
        if r < N then m (k + 1 + r) - 1 else 0 by
          dsimp only [leftApproxDigits]; split_ifs <;> omega]
    have htailx : (∑' r : ℕ, (applyPermDigit m π (k + 1 + r)
          (Real.cantorDigit m x (k + 1 + r)) : ℝ) /
          (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ)) =
        ∑' r : ℕ, (applyPermDigit m π (k + 1 + r) 0 : ℝ) /
          (Real.cantorBaseProd m (k + 1 + r + 1) : ℝ) := tsum_congr fun r ↦ by
      rw [hdig_pos (k + 1 + r), show (if k + 1 + r = k then c + 1 else 0) = 0 by
        split_ifs <;> omega]
    rw [hpref_eq, hkN, hkx, htailN, htailx]; dsimp only [tailDiff]; ring
  have h1_lt : 1 < m k := by omega
  have h0_lt : 0 < m k := by omega
  let δ : ℤ := ((π k ⟨1, h1_lt⟩).val : ℤ) - ((π k ⟨0, h0_lt⟩).val : ℤ)
  refine no_fullCycle_const_step hk3 (hπ k) δ fun c hc ↦ ?_
  have hdiff := (hlim_c 0 h1_lt).sub (hlim_c c hc)
  rw [sub_zero, show (fun N : ℕ ↦
      (((((π k ⟨0, h0_lt⟩).val : ℝ) - ((π k ⟨1, h1_lt⟩).val : ℝ)) /
        (Real.cantorBaseProd m (k + 1) : ℝ)) + tailDiff N) -
      (((((π k ⟨c, Nat.lt_of_succ_lt hc⟩).val : ℝ) - ((π k ⟨c + 1, hc⟩).val : ℝ)) /
        (Real.cantorBaseProd m (k + 1) : ℝ)) + tailDiff N)) =
      fun _ : ℕ ↦ ((((π k ⟨0, h0_lt⟩).val : ℝ) - ((π k ⟨1, h1_lt⟩).val : ℝ)) -
        (((π k ⟨c, Nat.lt_of_succ_lt hc⟩).val : ℝ) - ((π k ⟨c + 1, hc⟩).val : ℝ))) /
        (Real.cantorBaseProd m (k + 1) : ℝ) from funext fun _ ↦ by ring,
    tendsto_const_nhds_iff] at hdiff
  have hnum := (div_eq_zero_iff.mp hdiff).resolve_right hBk_pos.ne'
  have hint : (((π k ⟨c + 1, hc⟩).val : ℤ) - ((π k ⟨c, Nat.lt_of_succ_lt hc⟩).val : ℤ) : ℝ) =
      (δ : ℝ) := by dsimp only [δ]; push_cast; linarith
  exact_mod_cast hint

/-- When `m` is pairwise coprime and each `π i` is a full-length cyclic permutation on `Fin (m i)`
(`(π i).cycleType = {m i}`), `udPermMap m π` is never uniformly continuous on `[0, 1]`. -/
theorem not_uniformContinuousOn_udPermMap {m : ℕ → ℕ} (hcop : Pairwise (Nat.Coprime on m))
    {π : (i : ℕ) → Equiv.Perm (Fin (m i))} (hπ : ∀ i, (π i).cycleType = {m i}) :
    ¬ UniformContinuousOn (udPermMap m π) (Set.Icc (0 : ℝ) 1) :=
  fun hunif ↦ not_continuousOn_udPermMap hcop hπ hunif.continuousOn

/-! ### Section 4: Counterexample 3 — Sign discrepancy at `0` via `zigzagAntitonePerm` -/

/-- The sequence of primes starting at `5` (`5, 7, 11, 13, ...`), defined by
`Nat.nth Nat.Prime (s + 2)`. -/
noncomputable def fifthPrimeRadix (s : ℕ) : ℕ := Nat.nth Nat.Prime (s + 2)

/-- Definitional unfolding of `fifthPrimeRadix`. -/
theorem fifthPrimeRadix_def (s : ℕ) : fifthPrimeRadix s = Nat.nth Nat.Prime (s + 2) := by rfl

private lemma prime_fifthPrimeRadix (s : ℕ) : (fifthPrimeRadix s).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s + 2)

/-- Every radix `fifthPrimeRadix s` is at least `5`. -/
theorem five_le_fifthPrimeRadix (s : ℕ) : 5 ≤ fifthPrimeRadix s := by
  rw [fifthPrimeRadix_def, ← Nat.nth_prime_two_eq_five]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_left 2 s)

private lemma add_five_le_fifthPrimeRadix (s : ℕ) : s + 5 ≤ fifthPrimeRadix s := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat s 2
  rwa [Nat.nth_prime_two_eq_five] at h

private lemma two_le_fifthPrimeRadix (s : ℕ) : 2 ≤ fifthPrimeRadix s :=
  le_trans (by decide : 2 ≤ 5) (five_le_fifthPrimeRadix s)

private lemma one_le_fifthPrimeRadix (s : ℕ) : 1 ≤ fifthPrimeRadix s :=
  le_trans (by decide : 1 ≤ 5) (five_le_fifthPrimeRadix s)

private lemma mod_two_fifthPrimeRadix (s : ℕ) : fifthPrimeRadix s % 2 = 1 := by
  have := five_le_fifthPrimeRadix s
  rcases (prime_fifthPrimeRadix s).eq_two_or_odd with heq | hodd <;> omega

/-- Distinct terms of `fifthPrimeRadix` are pairwise coprime. -/
theorem pairwise_coprime_fifthPrimeRadix : Pairwise (Nat.Coprime on fifthPrimeRadix) :=
  fun i j hij ↦ by
    have hne : fifthPrimeRadix i ≠ fifthPrimeRadix j := fun heq ↦
      hij (Nat.add_right_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq))
    exact (prime_fifthPrimeRadix i).coprime_iff_not_dvd.mpr fun hdvd ↦
      hne ((Nat.prime_dvd_prime_iff_eq
        (prime_fifthPrimeRadix i) (prime_fifthPrimeRadix j)).mp hdvd)

private def stepTwoCycleFun (q a : ℕ) : ℕ :=
  if a % 2 = 0 then if a + 2 ≤ q then a + 2 else 2 * q - 1 - a
  else if a = 1 then 0 else a - 2

private def stepTwoCycleInv (q b : ℕ) : ℕ :=
  if b = 0 then 1 else if b % 2 = 0 then b - 2 else if b + 2 ≤ q then b + 2 else 2 * q - 1 - b

private lemma stepTwoCycleFun_le {q a : ℕ} (hq : 1 ≤ q) (ha : a ≤ q) :
    stepTwoCycleFun q a ≤ q := by dsimp only [stepTwoCycleFun]; split_ifs <;> omega

private lemma stepTwoCycleInv_le {q b : ℕ} (hq : 1 ≤ q) (hb : b ≤ q) :
    stepTwoCycleInv q b ≤ q := by dsimp only [stepTwoCycleInv]; split_ifs <;> omega

private lemma stepTwoCycleInv_fun {q a : ℕ} (hq : 1 ≤ q) (ha : a ≤ q) :
    stepTwoCycleInv q (stepTwoCycleFun q a) = a := by
  generalize hb : stepTwoCycleFun q a = b
  dsimp only [stepTwoCycleFun] at hb; dsimp only [stepTwoCycleInv]; split_ifs at hb ⊢ <;> omega

private lemma stepTwoCycleFun_inv {q b : ℕ} (hq : 1 ≤ q) (hb : b ≤ q) :
    stepTwoCycleFun q (stepTwoCycleInv q b) = b := by
  generalize ha : stepTwoCycleInv q b = a
  dsimp only [stepTwoCycleInv] at ha; dsimp only [stepTwoCycleFun]; split_ifs at ha ⊢ <;> omega

private lemma abs_stepTwoCycleFun_sub_le {q a : ℕ} (hq : 1 ≤ q) (ha : a ≤ q) :
    |((stepTwoCycleFun q a : ℤ) - (a : ℤ))| ≤ 2 := by
  dsimp only [stepTwoCycleFun]; split_ifs <;> rw [abs_le] <;> omega

private def zigzagFun (M z : ℕ) : ℕ :=
  if z < M / 2 then M - 1 - z else stepTwoCycleFun (M / 2) (M - 1 - z)

private def zigzagInv (M w : ℕ) : ℕ :=
  if M / 2 < w then M - 1 - w else M - 1 - stepTwoCycleInv (M / 2) w

private lemma zigzagFun_lt {M z : ℕ} (hM : 5 ≤ M) (hodd : M % 2 = 1) (hz : z < M) :
    zigzagFun M z < M := by
  dsimp only [zigzagFun]; split_ifs with hlt
  · omega
  · have := stepTwoCycleFun_le (q := M / 2) (by omega) (a := M - 1 - z) (by omega); omega

private lemma zigzagInv_lt {M w : ℕ} (hM : 5 ≤ M) (hodd : M % 2 = 1) (hw : w < M) :
    zigzagInv M w < M := by
  dsimp only [zigzagInv]; split_ifs with hlt
  · omega
  · have := stepTwoCycleInv_le (q := M / 2) (by omega) (b := w) (by omega); omega

private lemma zigzagInv_fun {M z : ℕ} (hM : 5 ≤ M) (hodd : M % 2 = 1) (hz : z < M) :
    zigzagInv M (zigzagFun M z) = z := by
  dsimp only [zigzagFun]; split_ifs with h1
  · dsimp only [zigzagInv]; split_ifs <;> omega
  · have := stepTwoCycleFun_le (q := M / 2) (by omega) (a := M - 1 - z) (by omega)
    have := stepTwoCycleInv_fun (q := M / 2) (by omega) (a := M - 1 - z) (by omega)
    dsimp only [zigzagInv]; split_ifs <;> omega

private lemma zigzagFun_inv {M w : ℕ} (hM : 5 ≤ M) (hodd : M % 2 = 1) (hw : w < M) :
    zigzagFun M (zigzagInv M w) = w := by
  dsimp only [zigzagInv]; split_ifs with h1
  · dsimp only [zigzagFun]; split_ifs <;> omega
  · have := stepTwoCycleInv_le (q := M / 2) (by omega) (b := w) (by omega)
    have hinv := stepTwoCycleFun_inv (q := M / 2) (by omega) (b := w) (by omega)
    dsimp only [zigzagFun]; split_ifs with h2
    · omega
    · rw [show M - 1 - (M - 1 - stepTwoCycleInv (M / 2) w) = stepTwoCycleInv (M / 2) w by omega,
        hinv]

/-- Full-length cyclic permutation on `Fin (fifthPrimeRadix s)` acting as order reversal
`x ↦ m_s - 1 - x` on `{0, ..., ⌊m_s / 2⌋ - 1}` and composing reflection with a bounded step-two
cycle on `{⌊m_s / 2⌋, ..., m_s - 1}`. -/
noncomputable def zigzagAntitonePerm (s : ℕ) : Equiv.Perm (Fin (fifthPrimeRadix s)) where
  toFun x := ⟨zigzagFun (fifthPrimeRadix s) x.val,
    zigzagFun_lt (five_le_fifthPrimeRadix s) (mod_two_fifthPrimeRadix s) x.isLt⟩
  invFun y := ⟨zigzagInv (fifthPrimeRadix s) y.val,
    zigzagInv_lt (five_le_fifthPrimeRadix s) (mod_two_fifthPrimeRadix s) y.isLt⟩
  left_inv x :=
    Fin.ext (zigzagInv_fun (five_le_fifthPrimeRadix s) (mod_two_fifthPrimeRadix s) x.isLt)
  right_inv y :=
    Fin.ext (zigzagFun_inv (five_le_fifthPrimeRadix s) (mod_two_fifthPrimeRadix s) y.isLt)

private lemma val_zigzagAntitonePerm (s : ℕ) (x : Fin (fifthPrimeRadix s)) :
    (zigzagAntitonePerm s x).val = zigzagFun (fifthPrimeRadix s) x.val := rfl

private lemma val_zigzagAntitonePerm_of_lt {s : ℕ} {x : Fin (fifthPrimeRadix s)}
    (hx : x.val < fifthPrimeRadix s / 2) :
    (zigzagAntitonePerm s x).val = fifthPrimeRadix s - 1 - x.val := by
  rw [val_zigzagAntitonePerm]; simp [zigzagFun, hx]

/-- Every `zigzagAntitonePerm s` is a full-length cyclic permutation on
`Fin (fifthPrimeRadix s)`, with cycle type `{fifthPrimeRadix s}`. -/
theorem cycleType_zigzagAntitonePerm (s : ℕ) :
    (zigzagAntitonePerm s).cycleType = {fifthPrimeRadix s} := by
  set M := fifthPrimeRadix s; set σ := zigzagAntitonePerm s
  have hM : 5 ≤ M := five_le_fifthPrimeRadix s; have hodd : M % 2 = 1 := mod_two_fifthPrimeRadix s
  have hne : ∀ z : Fin M, σ z ≠ z := fun z hz ↦ by
    have hval : zigzagFun M z.val = z.val := congrArg Fin.val hz
    dsimp only [zigzagFun] at hval; split_ifs at hval with hlt
    · omega
    · have := stepTwoCycleFun_le (q := M / 2) (by omega) (a := M - 1 - z.val) (by omega)
      have hzq : z.val = M / 2 := by omega
      have hsub : M - 1 - z.val = M / 2 := by omega
      rw [hsub, hzq] at hval; dsimp only [stepTwoCycleFun] at hval; split_ifs at hval <;> omega
  let x₀ : Fin M := ⟨0, by omega⟩
  have hstep : ∀ a : ℕ, (ha : a ≤ M / 2) → ∃ d : ℕ, (σ ^ d) ⟨a, by omega⟩ =
      ⟨stepTwoCycleFun (M / 2) a,
        by have := stepTwoCycleFun_le (q := M / 2) (by omega) ha; omega⟩ := fun a ha ↦ by
    rcases lt_or_eq_of_le ha with hlt | rfl
    · refine ⟨2, Fin.ext ?_⟩
      rw [pow_two, Equiv.Perm.mul_apply, val_zigzagAntitonePerm, val_zigzagAntitonePerm]
      change zigzagFun M (zigzagFun M a) = stepTwoCycleFun (M / 2) a
      dsimp only [zigzagFun]; simp only [hlt, ↓reduceIte, show ¬ M - 1 - a < M / 2 by omega]
      congr 1; omega
    · refine ⟨1, Fin.ext ?_⟩
      rw [pow_one, val_zigzagAntitonePerm]
      change zigzagFun M (M / 2) = stepTwoCycleFun (M / 2) (M / 2)
      dsimp only [zigzagFun]; simp only [lt_irrefl (M / 2), ↓reduceIte]; congr 1; omega
  have htrans : ∀ {a b : ℕ} (ha : a < M) (hb : b < M),
      (∃ n : ℕ, (σ ^ n) x₀ = ⟨a, ha⟩) → (∃ d : ℕ, (σ ^ d) ⟨a, ha⟩ = ⟨b, hb⟩) →
      ∃ m : ℕ, (σ ^ m) x₀ = ⟨b, hb⟩ := fun ha hb ⟨n, hn⟩ ⟨d, hd⟩ ↦
    ⟨d + n, by rw [pow_add, Equiv.Perm.mul_apply, hn, hd]⟩
  have hreach_even : ∀ k : ℕ, (hk : 2 * k ≤ M / 2) →
      ∃ n : ℕ, (σ ^ n) x₀ = ⟨2 * k, by omega⟩ := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨0, by simp [x₀]⟩
    | succ k ih =>
      intro hk; obtain ⟨d, hd⟩ := hstep (2 * k) (by omega)
      have hf : stepTwoCycleFun (M / 2) (2 * k) = 2 * (k + 1) := by
        dsimp only [stepTwoCycleFun]; split_ifs <;> omega
      exact htrans (by omega) (by omega) (ih (by omega)) ⟨d, hd.trans (Fin.ext hf)⟩
  let a_top : ℕ := if (M / 2) % 2 = 0 then M / 2 - 1 else M / 2
  have ha_top_le : a_top ≤ M / 2 := by dsimp only [a_top]; split_ifs <;> omega
  have ha_top_odd : a_top % 2 = 1 := by dsimp only [a_top]; split_ifs <;> omega
  have ha_top_lt : a_top < M := by omega
  have hreach_top : ∃ n : ℕ, (σ ^ n) x₀ = ⟨a_top, ha_top_lt⟩ := by
    let e_top : ℕ := if (M / 2) % 2 = 0 then M / 2 else M / 2 - 1
    have he_even : 2 * (e_top / 2) = e_top := by dsimp only [e_top]; split_ifs <;> omega
    have he_le : e_top ≤ M / 2 := by dsimp only [e_top]; split_ifs <;> omega
    have he_lt : e_top < M := by omega
    obtain ⟨n, hn⟩ := hreach_even (e_top / 2) (by omega)
    obtain ⟨d, hd⟩ := hstep e_top he_le
    have hf : stepTwoCycleFun (M / 2) e_top = a_top := by
      dsimp only [stepTwoCycleFun, e_top, a_top]; split_ifs <;> omega
    exact htrans he_lt ha_top_lt ⟨n, hn.trans (Fin.ext he_even)⟩ ⟨d, hd.trans (Fin.ext hf)⟩
  have hreach_odd_desc : ∀ j : ℕ, (hj : 2 * j < a_top) →
      ∃ n : ℕ, (σ ^ n) x₀ = ⟨a_top - 2 * j, by omega⟩ := fun j ↦ by
    induction j with
    | zero => intro _; simpa using hreach_top
    | succ j ih =>
      intro hj; obtain ⟨d, hd⟩ := hstep (a_top - 2 * j) (by omega)
      have hf : stepTwoCycleFun (M / 2) (a_top - 2 * j) = a_top - 2 * (j + 1) := by
        dsimp only [stepTwoCycleFun]; split_ifs <;> omega
      exact htrans (by omega) (by omega) (ih (by omega)) ⟨d, hd.trans (Fin.ext hf)⟩
  have hreach_le_q : ∀ a : ℕ, (ha : a ≤ M / 2) → ∃ n : ℕ, (σ ^ n) x₀ = ⟨a, by omega⟩ :=
    fun a ha ↦ by
      rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with hev | hod
      · obtain ⟨n, hn⟩ := hreach_even (a / 2) (by omega)
        exact ⟨n, hn.trans (Fin.ext (by dsimp only; omega))⟩
      · have : a ≤ a_top := by dsimp only [a_top]; split_ifs <;> omega
        obtain ⟨n, hn⟩ := hreach_odd_desc ((a_top - a) / 2) (by omega)
        exact ⟨n, hn.trans (Fin.ext (by dsimp only; omega))⟩
  have hcyc : σ.IsCycle := by
    refine (Equiv.Perm.isCycle_iff_sameCycle (hne x₀)).mpr ?_
    intro y; refine ⟨fun _ ↦ hne y, fun _ ↦ ?_⟩
    rcases le_or_gt y.val (M / 2) with hle | hgt
    · obtain ⟨n, hn⟩ := hreach_le_q y.val hle; exact ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
    · have hy_lt : y.val < M := y.isLt; have ha_lt : M - 1 - y.val < M / 2 := by omega
      obtain ⟨n, hn⟩ := hreach_le_q (M - 1 - y.val) (Nat.le_of_lt ha_lt)
      refine ⟨((n + 1 : ℕ) : ℤ), Fin.ext ?_⟩
      rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hn, Fin.val_mk,
        val_zigzagAntitonePerm_of_lt (show (⟨M - 1 - y.val, _⟩ : Fin M).val < M / 2 from ha_lt)]
      dsimp only; omega
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun y ↦ Equiv.Perm.mem_support.mpr (hne y)
  rw [hcyc.cycleType, hsupp, Finset.card_univ, Fintype.card_fin]

private lemma udPermMap_zigzagAntitonePerm_zero :
    udPermMap fifthPrimeRadix zigzagAntitonePerm 0 = 1 := by
  rw [udPermMap_def]
  have hmax : (fun j ↦ applyPermDigit fifthPrimeRadix zigzagAntitonePerm j
      (Real.cantorDigit fifthPrimeRadix 0 j)) = fun j ↦ fifthPrimeRadix j - 1 := funext fun j ↦ by
    have := five_le_fifthPrimeRadix j
    rw [Real.cantorDigit_zero, applyPermDigit_of_lt zigzagAntitonePerm (by omega),
      val_zigzagAntitonePerm_of_lt (show (⟨0, _⟩ : Fin (fifthPrimeRadix j)).val <
        fifthPrimeRadix j / 2 by dsimp only; omega)]
    rfl
  rw [hmax, Real.cantorSeriesSum_max_digits two_le_fifthPrimeRadix]

private noncomputable def zigzagError (s d : ℕ) : ℝ :=
  (applyPermDigit fifthPrimeRadix zigzagAntitonePerm s d : ℝ) + (d : ℝ) -
    ((fifthPrimeRadix s - 1 : ℕ) : ℝ)

private lemma zigzagError_eq_zero_of_lt {s d : ℕ} (hd : d < fifthPrimeRadix s / 2) :
    zigzagError s d = 0 := by
  have := five_le_fifthPrimeRadix s; have hd_lt : d < fifthPrimeRadix s := by omega
  dsimp only [zigzagError]
  rw [applyPermDigit_of_lt zigzagAntitonePerm hd_lt,
    val_zigzagAntitonePerm_of_lt (x := ⟨d, hd_lt⟩) hd, Nat.cast_sub (by omega)]
  ring

private lemma abs_zigzagError_le_two {s d : ℕ} (hd : d < fifthPrimeRadix s) :
    |zigzagError s d| ≤ 2 := by
  rcases lt_or_ge d (fifthPrimeRadix s / 2) with hlt | hge
  · rw [zigzagError_eq_zero_of_lt hlt, abs_zero]; norm_num
  · have := five_le_fifthPrimeRadix s; have := mod_two_fifthPrimeRadix s
    dsimp only [zigzagError]
    rw [applyPermDigit_of_lt zigzagAntitonePerm hd, val_zigzagAntitonePerm]
    dsimp only [zigzagFun]; simp only [not_lt.mpr hge, ↓reduceIte]
    set a := fifthPrimeRadix s - 1 - d
    have habs := abs_stepTwoCycleFun_sub_le (q := fifthPrimeRadix s / 2) (by omega)
      (a := a) (by omega)
    have ha_eq : (a : ℝ) = ((fifthPrimeRadix s - 1 : ℕ) : ℝ) - (d : ℝ) := by
      dsimp only [a]; rw [Nat.cast_sub (by omega)]
    rw [show (stepTwoCycleFun (fifthPrimeRadix s / 2) a : ℝ) + (d : ℝ) -
        ((fifthPrimeRadix s - 1 : ℕ) : ℝ) = (stepTwoCycleFun (fifthPrimeRadix s / 2) a : ℝ) -
        (a : ℝ) by linarith]
    exact_mod_cast habs

private lemma abs_zigzagError_le_pred {α : ℝ} (j : ℕ) :
    |zigzagError j (Real.cantorDigit fifthPrimeRadix α j)| ≤
      ((fifthPrimeRadix j - 1 : ℕ) : ℝ) := by
  have h2 := abs_zigzagError_le_two (Real.cantorDigit_lt one_le_fifthPrimeRadix α j)
  have h4 : (4 : ℝ) ≤ ((fifthPrimeRadix j - 1 : ℕ) : ℝ) := by
    have := five_le_fifthPrimeRadix j; exact_mod_cast (show 4 ≤ fifthPrimeRadix j - 1 by omega)
  linarith

private lemma summable_abs_zigzagError (α : ℝ) :
    Summable (fun j : ℕ ↦ |zigzagError j (Real.cantorDigit fifthPrimeRadix α j)| /
      (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ div_le_div_of_nonneg_right (abs_zigzagError_le_pred j) (Nat.cast_nonneg _))
    (Real.summable_cantorSeries two_le_fifthPrimeRadix (d := fun j ↦ fifthPrimeRadix j - 1)
      (fun j ↦ Nat.sub_lt (Nat.zero_lt_of_lt (five_le_fifthPrimeRadix j)) Nat.one_pos))

private lemma tsum_abs_zigzagError_tail_le (α : ℝ) (n : ℕ) :
    (∑' r : ℕ, |zigzagError (n + r) (Real.cantorDigit fifthPrimeRadix α (n + r))| /
      (Real.cantorBaseProd fifthPrimeRadix (n + r + 1) : ℝ)) ≤
      (3 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) := by
  have hsum_n : Summable (fun r : ℕ ↦
      |zigzagError (n + r) (Real.cantorDigit fifthPrimeRadix α (n + r))| /
        (Real.cantorBaseProd fifthPrimeRadix (n + r + 1) : ℝ)) :=
    (summable_abs_zigzagError α).comp_injective (add_right_injective n)
  rw [← hsum_n.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.add_zero]
  have h0 : |zigzagError n (Real.cantorDigit fifthPrimeRadix α n)| /
      (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) ≤
      (2 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) :=
    div_le_div_of_nonneg_right
      (abs_zigzagError_le_two (Real.cantorDigit_lt one_le_fifthPrimeRadix α n))
      (Nat.cast_nonneg _)
  have h1 : (∑' r : ℕ, |zigzagError (n + (r + 1))
      (Real.cantorDigit fifthPrimeRadix α (n + (r + 1)))| /
        (Real.cantorBaseProd fifthPrimeRadix (n + (r + 1) + 1) : ℝ)) ≤
      (1 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) := by
    rw [← Real.tsum_cantor_tail_max two_le_fifthPrimeRadix (n + 1)]
    have hmax_sum : Summable (fun r : ℕ ↦ ((fifthPrimeRadix (n + 1 + r) - 1 : ℕ) : ℝ) /
        (Real.cantorBaseProd fifthPrimeRadix (n + 1 + r + 1) : ℝ)) :=
      (Real.summable_cantorSeries two_le_fifthPrimeRadix
        (fun j ↦ Nat.sub_lt (Nat.zero_lt_of_lt (five_le_fifthPrimeRadix j)) Nat.one_pos)
        |>.comp_injective (add_right_injective (n + 1)))
    refine (hsum_n.comp_injective (add_left_injective 1)).tsum_le_tsum (fun r ↦ ?_) hmax_sum
    rw [show n + (r + 1) = n + 1 + r by omega]
    exact div_le_div_of_nonneg_right (abs_zigzagError_le_pred (n + 1 + r)) (Nat.cast_nonneg _)
  have h21 : (2 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) +
      (1 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) =
      (3 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) := by ring
  linarith

private lemma norm_zigzagError_div (x : ℝ) (j : ℕ) :
    ‖zigzagError j (Real.cantorDigit fifthPrimeRadix x j) /
      (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ)‖ =
      |zigzagError j (Real.cantorDigit fifthPrimeRadix x j)| /
        (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ) := by
  rw [Real.norm_eq_abs, abs_div]; congr 1; exact abs_of_nonneg (Nat.cast_nonneg _)

private lemma abs_udPermMap_zigzag_add_sub_one_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hzero_n : ∀ j < n, zigzagError j (Real.cantorDigit fifthPrimeRadix x j) = 0) :
    |udPermMap fifthPrimeRadix zigzagAntitonePerm x + x - 1| ≤
      (3 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (n + 1) : ℝ) := by
  have hs1 := Real.summable_cantorSeries two_le_fifthPrimeRadix fun j ↦
    applyPermDigit_lt zigzagAntitonePerm (Real.cantorDigit_lt one_le_fifthPrimeRadix x j)
  have hs2 := Real.summable_cantorSeries two_le_fifthPrimeRadix
    (Real.cantorDigit_lt one_le_fifthPrimeRadix x)
  have hs3 := Real.summable_cantorSeries two_le_fifthPrimeRadix fun j ↦
    Nat.sub_lt (Nat.zero_lt_of_lt (five_le_fifthPrimeRadix j)) Nat.one_pos
  have hx_eq : x = ∑' j : ℕ, (Real.cantorDigit fifthPrimeRadix x j : ℝ) /
      (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ) := by
    rw [← Real.cantorSeriesSum_def, Real.cantorSeriesSum_cantorDigit two_le_fifthPrimeRadix hx]
  have h1_eq : (1 : ℝ) = ∑' j : ℕ, ((fifthPrimeRadix j - 1 : ℕ) : ℝ) /
      (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ) := by
    rw [← Real.cantorSeriesSum_def, Real.cantorSeriesSum_max_digits two_le_fifthPrimeRadix]
  have herr_sum : udPermMap fifthPrimeRadix zigzagAntitonePerm x + x - 1 =
      ∑' j : ℕ, zigzagError j (Real.cantorDigit fifthPrimeRadix x j) /
        (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ) := by
    calc udPermMap fifthPrimeRadix zigzagAntitonePerm x + x - 1
        = (∑' j : ℕ, (applyPermDigit fifthPrimeRadix zigzagAntitonePerm j
              (Real.cantorDigit fifthPrimeRadix x j) : ℝ) /
              (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ)) +
            (∑' j : ℕ, (Real.cantorDigit fifthPrimeRadix x j : ℝ) /
              (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ)) -
            ∑' j : ℕ, ((fifthPrimeRadix j - 1 : ℕ) : ℝ) /
              (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ) := by
          rw [udPermMap_def, Real.cantorSeriesSum_def]; nth_rw 2 [hx_eq]; rw [h1_eq]
      _ = ∑' j : ℕ, zigzagError j (Real.cantorDigit fifthPrimeRadix x j) /
            (Real.cantorBaseProd fifthPrimeRadix (j + 1) : ℝ) := by
          rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
          refine tsum_congr fun j ↦ ?_; dsimp only [zigzagError]; ring
  rw [herr_sum]
  have hs_err := Summable.of_norm_bounded (summable_abs_zigzagError x)
    fun j ↦ (norm_zigzagError_div x j).le
  rw [← hs_err.sum_add_tsum_nat_add n,
    Finset.sum_eq_zero fun j hj ↦ by rw [hzero_n j (Finset.mem_range.mp hj), zero_div], zero_add]
  have hnorm := norm_tsum_le_tsum_norm
    (((summable_abs_zigzagError x).comp_injective (add_left_injective n)).congr fun r ↦
      (norm_zigzagError_div x (r + n)).symm)
  rw [Real.norm_eq_abs] at hnorm
  have hcomm : (∑' r : ℕ, ‖zigzagError (r + n) (Real.cantorDigit fifthPrimeRadix x (r + n)) /
        (Real.cantorBaseProd fifthPrimeRadix (r + n + 1) : ℝ)‖) =
      ∑' r : ℕ, |zigzagError (n + r) (Real.cantorDigit fifthPrimeRadix x (n + r))| /
        (Real.cantorBaseProd fifthPrimeRadix (n + r + 1) : ℝ) := tsum_congr fun r ↦ by
    rw [Nat.add_comm r n, norm_zigzagError_div]
  exact hnorm.trans (hcomm.trans_le (tsum_abs_zigzagError_tail_le x n))

private lemma slope_bound_zigzagAntitonePerm {K : ℕ} {x : ℝ} (hx_pos : 0 < x)
    (hx_lt : x < (1 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix K : ℝ)) :
    |udPermMap fifthPrimeRadix zigzagAntitonePerm x + x - 1| / x ≤ 6 / ((K : ℝ) + 4) := by
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_pos.le, (lt_of_lt_of_le hx_lt
    ((div_le_one (Nat.cast_pos.mpr (Real.cantorBaseProd_pos one_le_fifthPrimeRadix K))).mpr
      (by exact_mod_cast Real.cantorBaseProd_pos one_le_fifthPrimeRadix K))).le⟩
  have hex_pos : ∃ j : ℕ, 0 < Real.cantorDigit fifthPrimeRadix x j := by
    by_contra! hall0
    have hz : Real.cantorDigit fifthPrimeRadix x = fun _ ↦ 0 :=
      funext fun j ↦ Nat.le_zero.mp (hall0 j)
    have hsum := Real.cantorSeriesSum_cantorDigit two_le_fifthPrimeRadix hx_Icc
    rw [hz, Real.cantorSeriesSum_zero_digits] at hsum; linarith
  classical
  let k : ℕ := Nat.find hex_pos
  have hk_pos : 0 < Real.cantorDigit fifthPrimeRadix x k := Nat.find_spec hex_pos
  have hk_min : ∀ j < k, Real.cantorDigit fifthPrimeRadix x j = 0 := fun j hj ↦
    Nat.eq_zero_of_not_pos (Nat.find_min hex_pos hj)
  have hsum_x := Real.summable_cantorSeries two_le_fifthPrimeRadix
    (Real.cantorDigit_lt one_le_fifthPrimeRadix x)
  have hx_ge_term : (Real.cantorDigit fifthPrimeRadix x k : ℝ) /
      (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ) ≤ x := by
    conv_rhs => rw [← Real.cantorSeriesSum_cantorDigit two_le_fifthPrimeRadix hx_Icc,
      Real.cantorSeriesSum_def]
    exact hsum_x.le_tsum k fun _ _ ↦ by positivity
  have hBk1_pos : (0 : ℝ) < (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos one_le_fifthPrimeRadix (k + 1))
  have hK_le_k : K ≤ k := by
    by_contra! hkK
    have hdvd := Real.cantorBaseProd_dvd_of_le fifthPrimeRadix (Nat.succ_le_of_lt hkK)
    have hle_B : (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ) ≤
        (Real.cantorBaseProd fifthPrimeRadix K : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Real.cantorBaseProd_pos one_le_fifthPrimeRadix K) hdvd
    have h1_le : (1 : ℝ) ≤ (Real.cantorDigit fifthPrimeRadix x k : ℝ) := by exact_mod_cast hk_pos
    linarith [le_trans (one_div_le_one_div_of_le hBk1_pos hle_B)
      (div_le_div_of_nonneg_right h1_le hBk1_pos.le)]
  have hmk_ge := add_five_le_fifthPrimeRadix k
  have hmk1_ge := add_five_le_fifthPrimeRadix (k + 1)
  have hK4_pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hKk_cast : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK_le_k
  have h6_mono : 6 / ((k : ℝ) + 4) ≤ 6 / ((K : ℝ) + 4) :=
    div_le_div_of_nonneg_left (by norm_num) hK4_pos (by linarith)
  rcases lt_or_ge (Real.cantorDigit fifthPrimeRadix x k) (fifthPrimeRadix k / 2) with
      hlt_q | hge_q
  · have hnum := abs_udPermMap_zigzag_add_sub_one_le hx_Icc (n := k + 1) fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
      · rw [hk_min j hjk]
        exact zigzagError_eq_zero_of_lt (by have := five_le_fifthPrimeRadix j; omega)
      · exact zigzagError_eq_zero_of_lt hlt_q
    have hx_ge1 : (1 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ) ≤ x :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hk_pos) hBk1_pos.le) hx_ge_term
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hx_ge1
    have hsimp : ((3 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (k + 1 + 1) : ℝ)) /
        ((1 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ)) =
        3 / (fifthPrimeRadix (k + 1) : ℝ) := by
      rw [Real.cantorBaseProd_succ fifthPrimeRadix (k + 1), Nat.cast_mul]
      have : (0 : ℝ) < (fifthPrimeRadix (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.zero_lt_of_lt (five_le_fifthPrimeRadix (k + 1)))
      field_simp
    have hle_6 : 3 / (fifthPrimeRadix (k + 1) : ℝ) ≤ 6 / ((k : ℝ) + 4) :=
      (div_le_div_of_nonneg_left (by norm_num) hk4_pos
        (by exact_mod_cast (show k + 4 ≤ fifthPrimeRadix (k + 1) by omega))).trans
        (div_le_div_of_nonneg_right (by norm_num) hk4_pos.le)
    exact hdiv.trans (hsimp.trans_le (hle_6.trans h6_mono))
  · have hnum := abs_udPermMap_zigzag_add_sub_one_le hx_Icc (n := k) fun j hj ↦ by
      rw [hk_min j hj]
      exact zigzagError_eq_zero_of_lt (by have := five_le_fifthPrimeRadix j; omega)
    set q := fifthPrimeRadix k / 2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_geq : (q : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ) ≤ x :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hge_q) hBk1_pos.le) hx_ge_term
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hx_geq
    have hsimp : ((3 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ)) /
        ((q : ℝ) / (Real.cantorBaseProd fifthPrimeRadix (k + 1) : ℝ)) = 3 / (q : ℝ) := by
      field_simp
    have h2q : (k : ℝ) + 4 ≤ 2 * (q : ℝ) := by
      have := mod_two_fifthPrimeRadix k; exact_mod_cast (show k + 4 ≤ 2 * q by omega)
    have hle_6 : 3 / (q : ℝ) ≤ 6 / ((k : ℝ) + 4) := by
      rw [div_le_div_iff₀ hq_pos hk4_pos]; linarith
    exact hdiv.trans (hsimp.trans_le (hle_6.trans h6_mono))

/-- For the pairwise coprime odd primes `fifthPrimeRadix` and full-length cyclic permutations
`zigzagAntitonePerm`, `udPermMap fifthPrimeRadix zigzagAntitonePerm` has right-hand derivative
`-1` within `[0, 1]` at `0`. -/
theorem hasDerivWithinAt_udPermMap_zigzagAntitonePerm_zero :
    HasDerivWithinAt (udPermMap fifthPrimeRadix zigzagAntitonePerm) (-1)
      (Set.Icc (0 : ℝ) 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ε)
  have hK4_pos : (0 : ℝ) < (K : ℝ) + 4 := by positivity
  have h6_lt : 6 / ((K : ℝ) + 4) < ε := by
    rw [div_lt_iff₀ hK4_pos]; have := (div_lt_iff₀ hε).mp hK; nlinarith
  refine ⟨(1 : ℝ) / (Real.cantorBaseProd fifthPrimeRadix K : ℝ),
    div_pos one_pos (Nat.cast_pos.mpr (Real.cantorBaseProd_pos one_le_fifthPrimeRadix K)),
    fun x hxIcc hx_dist ↦ ?_⟩
  rcases eq_or_lt_of_le hxIcc.1 with rfl | hx_pos
  · simp [hε]
  · rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
    rw [udPermMap_zigzagAntitonePerm_zero, Real.dist_eq, sub_zero]
    have hval : ‖x - 0‖⁻¹ *
        ‖udPermMap fifthPrimeRadix zigzagAntitonePerm x - 1 - (x - 0) • (-1 : ℝ)‖ =
        |udPermMap fifthPrimeRadix zigzagAntitonePerm x + x - 1| / x := by
      rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos,
        div_eq_inv_mul]
      congr 2; ring
    rw [hval, abs_of_nonneg (by positivity)]
    exact (slope_bound_zigzagAntitonePerm hx_pos hx_dist).trans_lt h6_lt

/-- Counterexample to the naive `a_s = 0` sign in the derivative formula: at `α = 0`,
`udPermMap fifthPrimeRadix zigzagAntitonePerm` has right-hand derivative `-1` within `[0, 1]` and
every canonical Cantor digit `b_s(0)` vanishes, whereas `π_s(0) - π_s(1) = 1` for every
`s : ℕ`. -/
theorem counterexample_point_nine_sign :
    HasDerivWithinAt (udPermMap fifthPrimeRadix zigzagAntitonePerm) (-1)
        (Set.Icc (0 : ℝ) 1) 0 ∧
      (∀ s, Real.cantorDigit fifthPrimeRadix 0 s = 0) ∧
      (∀ s,
        ((zigzagAntitonePerm s ⟨0, Nat.zero_lt_of_lt (five_le_fifthPrimeRadix s)⟩).val : ℤ) -
          ((zigzagAntitonePerm s
            ⟨1, lt_of_lt_of_le (by decide : 1 < 5) (five_le_fifthPrimeRadix s)⟩).val : ℤ) = 1) ∧
      (-1 : ℝ) ≠ (1 : ℤ) := by
  refine ⟨hasDerivWithinAt_udPermMap_zigzagAntitonePerm_zero,
    Real.cantorDigit_zero fifthPrimeRadix, fun s ↦ ?_, by norm_num⟩
  have := five_le_fifthPrimeRadix s
  rw [val_zigzagAntitonePerm_of_lt (by dsimp only; omega),
    val_zigzagAntitonePerm_of_lt (by dsimp only; omega)]
  dsimp only; omega

/-! ### Section 5: Counterexample 4 — Secant-limit negativity at maximal digits -/

/-- The maximal digit `oddPrimeRadix s - 1` in `Fin (oddPrimeRadix s)`. -/
noncomputable def maxOddPrimeDigit (s : ℕ) : Fin (oddPrimeRadix s) :=
  ⟨oddPrimeRadix s - 1, Nat.sub_lt (Nat.zero_lt_of_lt (three_le_oddPrimeRadix s)) Nat.one_pos⟩

/-- Definitional equality for `maxOddPrimeDigit`. -/
theorem maxOddPrimeDigit_def (s : ℕ) :
    maxOddPrimeDigit s =
      ⟨oddPrimeRadix s - 1,
        Nat.sub_lt (Nat.zero_lt_of_lt (three_le_oddPrimeRadix s)) Nat.one_pos⟩ := by
  rfl

@[simp]
theorem val_maxOddPrimeDigit (s : ℕ) : (maxOddPrimeDigit s).val = oddPrimeRadix s - 1 := by rfl

/-- `maxOddPrimeDigit s` realizes the `s`-th canonical Cantor digit of `1 ∈ [0, 1]`. -/
theorem maxOddPrimeDigit_eq_cantorDigit_one (s : ℕ) :
    maxOddPrimeDigit s =
      ⟨Real.cantorDigit oddPrimeRadix 1 s,
        Real.cantorDigit_lt (fun i ↦ Nat.one_le_of_lt (three_le_oddPrimeRadix i)) 1 s⟩ :=
  Fin.ext ((val_maxOddPrimeDigit s).trans (Real.cantorDigit_one oddPrimeRadix s).symm)

/-- Counterexample to an unrestricted secant-limit-`1` assertion on arbitrary digit sequences: for
`m = oddPrimeRadix`, `π s = finRotate (oddPrimeRadix s)`, `S = Set.univ`, and maximal digits
`a s = maxOddPrimeDigit s`, no sequence `ℓ s ≠ a s` has secant quotients
`(π_s(a_s) - π_s(ℓ_s)) / (a_s - ℓ_s)` converging to `1`. -/
theorem counterexample_point_eleven_secant :
    ¬ ∃ ℓ : (s : ℕ) → Fin (oddPrimeRadix s),
      (∀ s ∈ (Set.univ : Set ℕ), ℓ s ≠ maxOddPrimeDigit s) ∧
      Filter.Tendsto
        (fun s : ℕ ↦
          (((finRotate (oddPrimeRadix s) (maxOddPrimeDigit s)).val : ℝ) -
            ((finRotate (oddPrimeRadix s) (ℓ s)).val : ℝ)) /
          (((maxOddPrimeDigit s).val : ℝ) - ((ℓ s).val : ℝ)))
        (Filter.atTop ⊓ Filter.principal (Set.univ : Set ℕ)) (nhds 1) := by
  rintro ⟨ℓ, hne, htend⟩
  rw [Filter.principal_univ, inf_top_eq] at htend
  have hneg : ∀ s : ℕ,
      (((finRotate (oddPrimeRadix s) (maxOddPrimeDigit s)).val : ℝ) -
        ((finRotate (oddPrimeRadix s) (ℓ s)).val : ℝ)) /
      (((maxOddPrimeDigit s).val : ℝ) - ((ℓ s).val : ℝ)) ≤ 0 := fun s ↦ by
    have h3 := three_le_oddPrimeRadix s
    have hne_val : (ℓ s).val ≠ oddPrimeRadix s - 1 := fun h ↦
      hne s (Set.mem_univ s) (Fin.ext h)
    have hlt_pred : (ℓ s).val < oddPrimeRadix s - 1 := by have := (ℓ s).isLt; omega
    have hπa : (finRotate (oddPrimeRadix s) (maxOddPrimeDigit s)).val = 0 := by
      rw [Fin.coe_finRotate_eq_ite, val_maxOddPrimeDigit,
        show oddPrimeRadix s - 1 + 1 = oddPrimeRadix s by omega]
      simp
    have hπℓ : (finRotate (oddPrimeRadix s) (ℓ s)).val = (ℓ s).val + 1 :=
      Fin.coe_finRotate_of_add_one_lt (by omega)
    rw [hπa, hπℓ, val_maxOddPrimeDigit]
    have hnum_le : ((0 : ℕ) : ℝ) - (((ℓ s).val + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
    have hden_pos : 0 < ((oddPrimeRadix s - 1 : ℕ) : ℝ) - ((ℓ s).val : ℝ) := by
      have : ((ℓ s).val : ℝ) < ((oddPrimeRadix s - 1 : ℕ) : ℝ) := by exact_mod_cast hlt_pred
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le
  linarith [le_of_tendsto htend (Filter.Eventually.of_forall hneg)]

end Papers.arxiv_2603_18121

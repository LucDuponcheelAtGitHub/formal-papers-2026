module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotam Svoray, "The Algebraicity Problem for
   Hard-Core Entropy Constants on the Discrete Hypertori", arXiv:2608.28332v2,
   https://arxiv.org/abs/2608.28332. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28332.Approximation
public import Papers.arxiv_2608_28332.ExceptionalSet
public import Papers.arxiv_2608_28332.LocalComparison
public import Papers.arxiv_2608_28332.LocalRigidity

import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Synthesis of Algebraicity Obstructions and Intended-Domain Witnesses for `κ_d`

Combines the archimedean Weil-height bounds, tame `p`-adic local comparison theorems, exceptional
set structure, radical degree formulas, and prime-ideal local rigidity into the main synthesis
theorems of `arXiv:2608.28332v2`, together with local-comparison cross-proofs and concrete
intended-domain witnesses, verified under standard Lean axioms.

## Main declarations

- **Boundedness of normalized logarithmic gaps (`v6.tex:240`)**:
  `abs_neg_div_log_abs_indepCountTorus_sub_pow_le`,
  `isBounded_neg_div_log_abs_indepCountTorus_sub_pow_nonExceptional`,
  `isBounded_neg_div_log_abs_indepCountTorus_sub_pow_Ici`.
- **Radical degree divergence & exceptional-set finiteness equivalence (`v6.tex:241`)**:
  `tendsto_natDegree_torusRoot_atTop_iff_finite_exceptionalSet`,
  `tendsto_natDegree_torusRoot_primes_atTop`,
  `tendsto_natDegree_torusRoot_tamePrime_pow_atTop`,
  `not_tendsto_natDegree_even_coincidence_witness`.
- **Main algebraicity obstruction synthesis (`v6.tex:236–255`)**:
  `algebraicity_obstructions_summary`,
  `algebraicity_obstructions_prime_pow_summary`.
- **Local-comparison bridges (`v6.tex:1400–1402, 1449–1451`) & intended-domain witnesses**:
  `eventually_notMem_exceptionalSet_via_local_comparison`,
  `intended_domain_witness_dim_one`,
  `intended_domain_witness_dim_two`.

## Source correspondence

Corresponds to `v6.tex`:
- Introduction main theorem (`v6.tex:236–255`): `algebraicity_obstructions_summary`,
  `algebraicity_obstructions_prime_pow_summary`, and supporting boundedness/divergence theorems.
- Cross-section local-comparison remark (`v6.tex:1449–1451`):
  `eventually_notMem_exceptionalSet_via_local_comparison`.

## Formalization notes

- In the Introduction summary theorem (`v6.tex:241`), the unconditional bullet
  `deg(a_d(n)^{1/n^d}) → ∞` summarizes Theorem `\label{thm:master}`(2) (`v6.tex:1146, 1163`),
  which proves `deg(γ_n) → ∞` as `n → ∞` through `n ∉ E_d` (`a_d(n) ≠ κ_d^{n^d}`). Along `n ∈ E_d`,
  `γ_n = κ_d` has constant degree `D = deg(κ_d)`, so `deg(γ_n) → ∞` along all `n ∈ ℕ` is equivalent
  to `E_d` being finite (`tendsto_natDegree_torusRoot_atTop_iff_finite_exceptionalSet`), which is
  left open in Section 5 (`not_tendsto_natDegree_even_coincidence_witness`). Unconditional
  divergence holds along `n ∉ E_d`, along all primes `p → ∞`
  (`tendsto_natDegree_torusRoot_primes_atTop`), and along powers `p^k` of any tame prime
  (`tendsto_natDegree_torusRoot_tamePrime_pow_atTop`).
-/

public section

namespace Papers.arxiv_2608_28332

open Filter IntermediateField IsDedekindDomain NumberField Polynomial Topology ValuativeRel

/-! ### 1. Two-Sided Boundedness of Normalized Logarithmic Gaps (`v6.tex:240`) -/

/-- Two-sided uniform bound on `-(1 / n^d) * log |a_d(n) - κ_d^{n^d}|` for every `d ≥ 1`,
`n ≥ 1`, and `ℚ`-algebraic `κ_d`: bounded below by `-log 2` and above by
`deg(κ_d) * (2 * log 2 + h(κ_d))`. -/
theorem abs_neg_div_log_abs_indepCountTorus_sub_pow_le {d n : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (hn : 1 ≤ n) :
    |(-(1 / ((n : ℝ) ^ d)) *
        Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|)| ≤
      max (Real.log 2)
        (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
          (2 * Real.log 2 + absLogHeight₁ (hardCoreConst d))) := by
  let D : ℝ := (minpoly ℚ (hardCoreConst d)).natDegree
  let U : ℝ := D * (2 * Real.log 2 + absLogHeight₁ (hardCoreConst d))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh0_nn : 0 ≤ absLogHeight₁ (hardCoreConst d) := zero_le_absLogHeight₁ _
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hU_nn : 0 ≤ U := mul_nonneg hD_nn (by linarith)
  set x : ℝ := -(1 / ((n : ℝ) ^ d)) *
    Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|
  have hx_bounds : -Real.log 2 ≤ x ∧ x ≤ U := by
    by_cases hne : (indepCountTorus d n : ℝ) = hardCoreConst d ^ (n ^ d)
    · have hx0 : x = 0 := by simp [x, hne]
      exact ⟨by linarith, by linarith⟩
    · have hup := neg_div_log_abs_indepCountTorus_sub_pow_le halg hn hne
      have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hn)
      have htail : D * Real.log 2 / ((n : ℝ) ^ d) ≤ D * Real.log 2 :=
        div_le_self (mul_nonneg hD_nn hlog2_pos.le) hnd_ge1
      have hup' : x ≤ U := by dsimp [x, D, U] at hup htail ⊢; linarith
      have ha_pos : (0 : ℝ) < indepCountTorus d n := Nat.cast_pos.mpr (indepCountTorus_pos hn)
      have ha_le : (indepCountTorus d n : ℝ) ≤ (2 : ℝ) ^ (n ^ d) := by
        exact_mod_cast indepCountTorus_le_two_pow d n
      have hκ_pos : 0 < hardCoreConst d ^ (n ^ d) := pow_pos (hardCoreConst_pos hd) _
      have hκ_le : hardCoreConst d ^ (n ^ d) ≤ (2 : ℝ) ^ (n ^ d) :=
        pow_le_pow_left₀ (hardCoreConst_pos hd).le (hardCoreConst_le_two hd) _
      have habs_le : |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)| ≤
          (2 : ℝ) ^ (n ^ d) := abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_pos : 0 < |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)| :=
        abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlog_le := Real.log_le_log habs_pos habs_le
      rw [Real.log_pow, Nat.cast_pow] at hlog_le
      have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
      have hdiv := div_le_div_of_nonneg_right hlog_le hnd_pos.le
      rw [mul_div_cancel_left₀ _ hnd_pos.ne'] at hdiv
      have hlow : -Real.log 2 ≤ x := by
        have hx_eq : x = -(Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)| /
            ((n : ℝ) ^ d)) := by dsimp [x]; ring
        linarith
      exact ⟨hlow, hup'⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := le_max_left (Real.log 2) U; linarith
  · have := le_max_right (Real.log 2) U; linarith

/-- On non-exceptional side lengths `{n ≥ 1 | n ∉ E_d}` (where `|a_d(n) - κ_d^{n^d}| > 0`), the
normalized logarithmic gap sequence is metrically bounded whenever `κ_d` is `ℚ`-algebraic. -/
theorem isBounded_neg_div_log_abs_indepCountTorus_sub_pow_nonExceptional {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Bornology.IsBounded ((fun n : ℕ ↦
      -(1 / ((n : ℝ) ^ d)) *
        Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|) ''
      {n : ℕ | 1 ≤ n ∧ n ∉ exceptionalSet d}) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨max (Real.log 2)
    (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
      (2 * Real.log 2 + absLogHeight₁ (hardCoreConst d))), ?_⟩
  rintro _ ⟨n, ⟨hn, _⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact abs_neg_div_log_abs_indepCountTorus_sub_pow_le hd halg hn

/-- On all positive side lengths `Set.Ici 1`, the sequence
`n ↦ -(1 / n^d) * log |a_d(n) - κ_d^{n^d}|` is metrically bounded whenever `κ_d` is
`ℚ`-algebraic. -/
theorem isBounded_neg_div_log_abs_indepCountTorus_sub_pow_Ici {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Bornology.IsBounded ((fun n : ℕ ↦
      -(1 / ((n : ℝ) ^ d)) *
        Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|) '' Set.Ici 1) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨max (Real.log 2)
    (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
      (2 * Real.log 2 + absLogHeight₁ (hardCoreConst d))), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact abs_neg_div_log_abs_indepCountTorus_sub_pow_le hd halg hn

/-! ### 2. Radical Degree Divergence & Exceptional-Set Finiteness (`v6.tex:241`) -/

private theorem compl_mem_atTop_of_finite {s : Set ℕ} (hs : s.Finite) :
    sᶜ ∈ (atTop : Filter ℕ) := by
  let B := hs.toFinset.sup id + 1
  filter_upwards [eventually_ge_atTop B] with n hn hmem
  have hle : n ≤ hs.toFinset.sup id := Finset.le_sup (f := id) (hs.mem_toFinset.mpr hmem)
  omega

/-- For `d ≥ 1` and `ℚ`-algebraic `κ_d`, `deg(γ_n) → ∞` along all `n : ℕ` if and only if
`exceptionalSet d` is finite. -/
theorem tendsto_natDegree_torusRoot_atTop_iff_finite_exceptionalSet {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Tendsto (fun n : ℕ ↦ (minpoly ℚ (torusRoot d n)).natDegree) atTop atTop ↔
      (exceptionalSet d).Finite := by
  constructor
  · intro htend
    let D := (minpoly ℚ (hardCoreConst d)).natDegree
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop D)
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra hge
    have hgt := hN n (Nat.le_of_not_lt hge)
    have hroot := ((mem_exceptionalSet_iff_torusRoot_eq hd).mp hn).2
    rw [hroot] at hgt
    exact lt_irrefl D hgt
  · intro hfin
    have hcompl : (exceptionalSet d)ᶜ ∈ (atTop : Filter ℕ) := compl_mem_atTop_of_finite hfin
    have hfilter : (atTop : Filter ℕ) ⊓ 𝓟 (exceptionalSet d)ᶜ = atTop :=
      inf_of_le_left (le_principal_iff.mpr hcompl)
    simpa [hfilter] using tendsto_natDegree_torusRoot_atTop hd halg

/-- Unconditional prime-index degree growth: for `d ≥ 1` and `ℚ`-algebraic `κ_d`,
`deg(a_d(p)^{1 / p^d}) → ∞` along all primes `p → ∞` (since at most one prime can lie in `E_d` by
Proposition `\label{thm:coprimality}`). -/
theorem tendsto_natDegree_torusRoot_primes_atTop {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Tendsto (fun p : ℕ ↦ (minpoly ℚ (torusRoot d p)).natDegree)
      (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) atTop := by
  have hle : (atTop : Filter ℕ) ⊓ 𝓟 {p : ℕ | p.Prime} ≤ atTop ⊓ 𝓟 (exceptionalSet d)ᶜ := by
    refine le_inf inf_le_left (le_principal_iff.mpr ?_)
    rcases (exceptionalSet d).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, Set.compl_empty]; exact univ_mem
    · obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := exists_prime_dvd_forall_mem_exceptionalSet hd hne
      have hev1 : ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | p.Prime}, p₀ + 1 ≤ p :=
        (eventually_ge_atTop (p₀ + 1)).filter_mono inf_le_left
      have hev2 : ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | p.Prime}, p.Prime :=
        (Filter.eventually_mem_set.mpr (Filter.mem_principal_self _)).filter_mono inf_le_right
      filter_upwards [hev1, hev2] with p hp_gt hp_prime hp_mem
      have heq : p₀ = p := (Nat.prime_dvd_prime_iff_eq hp₀_prime hp_prime).mp (hp₀_dvd p hp_mem)
      omega
  exact (tendsto_natDegree_torusRoot_atTop hd halg).mono_left hle

/-- Unconditional tame-prime-power degree growth: for `d ≥ 1`, `ℚ`-algebraic `κ_d`, and any
`p ∈ tamePrimes d`, `deg(a_d(p^k)^{1 / p^{kd}}) → ∞` as `k → ∞`. -/
theorem tendsto_natDegree_torusRoot_tamePrime_pow_atTop {d p : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (htame : IsTamePrime d p) :
    Tendsto (fun k : ℕ ↦ (minpoly ℚ (torusRoot d (p ^ k))).natDegree) atTop atTop := by
  have hp : p.Prime := htame.prime
  have hfin := finite_setOf_prime_pow_mem_exceptionalSet hd htame
  have hfin0 : {k : ℕ | p ^ k ∈ exceptionalSet d}.Finite := by
    rw [setOf_pow_mem_exceptionalSet_eq hd p]; exact hfin
  have hmap : Tendsto (fun k : ℕ ↦ p ^ k) atTop (atTop ⊓ 𝓟 (exceptionalSet d)ᶜ) :=
    tendsto_inf.mpr ⟨tendsto_pow_atTop_atTop_of_one_lt hp.one_lt,
      tendsto_principal.mpr (compl_mem_atTop_of_finite hfin0)⟩
  exact (tendsto_natDegree_torusRoot_atTop hd halg).comp hmap

/-- Concrete real-carrier witness for the `n ∉ E_d` hypothesis in `v6.tex:241`: for `κ = √2` and
the positive integer sequence `A_n = 2^{n^2 / 2}` (even `n ≥ 2`) / `2^{(n^2 + 1) / 2}` (odd `n`),
`A_n = κ^{n^2}` along every even `n ≥ 2` (an infinite set of multiples of `2`), so
`deg_ℚ(A_n^{1 / n^2}) = 2` infinitely often and fails to diverge along all `n → ∞`. -/
theorem not_tendsto_natDegree_even_coincidence_witness :
    let κ : ℝ := Real.sqrt 2
    let A : ℕ → ℕ := fun n ↦ if Even n then 2 ^ (n ^ 2 / 2) else 2 ^ ((n ^ 2 + 1) / 2)
    let γ : ℕ → ℝ := fun n ↦ (A n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) ^ 2))
    κ ∈ Set.Icc (Real.sqrt 2) (Real.sqrt 3) ∧
      IsAlgebraic ℚ κ ∧
      (∀ n : ℕ, 2 ≤ n → 2 ≤ A n) ∧
      (∀ m : ℕ, 1 ≤ m → (A (2 * m) : ℝ) = κ ^ ((2 * m) ^ 2)) ∧
      ¬ Tendsto (fun n : ℕ ↦ (minpoly ℚ (γ n)).natDegree) atTop atTop := by
  intro κ A γ
  have hκ_mem : κ ∈ Set.Icc (Real.sqrt 2) (Real.sqrt 3) :=
    ⟨le_rfl, Real.sqrt_le_sqrt (by norm_num)⟩
  have hκ_int : IsIntegral ℤ κ :=
    ⟨X ^ 2 - 2, monic_X_pow_sub_C 2 (by norm_num), by simp [κ]⟩
  have hκ_alg : IsAlgebraic ℚ κ := hκ_int.tower_top.isAlgebraic
  have hA_ge2 : ∀ n : ℕ, 2 ≤ n → 2 ≤ A n := fun n hn ↦ by
    have hsq : 4 ≤ n ^ 2 := by nlinarith
    have hdiv1 : 1 ≤ n ^ 2 / 2 := le_trans (by decide : 1 ≤ 4 / 2) (Nat.div_le_div_right hsq)
    have hdiv2 : 1 ≤ (n ^ 2 + 1) / 2 :=
      le_trans hdiv1 (Nat.div_le_div_right (Nat.le_succ _))
    dsimp [A]; split_ifs
    · exact (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by norm_num) hdiv1
    · exact (show 2 = 2 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by norm_num) hdiv2
  have hcoinc : ∀ m : ℕ, 1 ≤ m → (A (2 * m) : ℝ) = κ ^ ((2 * m) ^ 2) := fun m _ ↦ by
    have heven : Even (2 * m) := even_two_mul m
    have hdiv : (2 * m) ^ 2 / 2 = 2 * m ^ 2 := by
      rw [show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring, Nat.mul_div_cancel_left _ two_pos]
    have hAm : A (2 * m) = 2 ^ (2 * m ^ 2) := by
      dsimp [A]; rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h, hdiv]
    rw [hAm, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℝ) ^ (2 * m ^ 2)
        = (Real.sqrt 2 ^ 2) ^ (2 * m ^ 2) := by rw [Real.sq_sqrt (by norm_num)]
      _ = Real.sqrt 2 ^ (2 * (2 * m ^ 2)) := (pow_mul _ 2 (2 * m ^ 2)).symm
      _ = κ ^ ((2 * m) ^ 2) := by dsimp [κ]; congr 1; ring
  have hnot_tend : ¬ Tendsto (fun n : ℕ ↦ (minpoly ℚ (γ n)).natDegree) atTop atTop := by
    intro htend
    let D := (minpoly ℚ κ).natDegree
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop D)
    let m : ℕ := N + 1
    have hm1 : 1 ≤ m := by omega
    have h2m_ge : N ≤ 2 * m := by omega
    have hγ_eq : γ (2 * m) = κ := by
      have hpow := hcoinc m hm1
      have hne : (2 * m) ^ 2 ≠ 0 := by positivity
      dsimp [γ]
      rw [hpow, show (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2 = (((2 * m) ^ 2 : ℕ) : ℝ)⁻¹ by
        rw [one_div, Nat.cast_pow], Real.pow_rpow_inv_natCast (Real.sqrt_nonneg 2) hne]
    have hgt := hN (2 * m) h2m_ge
    rw [hγ_eq] at hgt
    exact lt_irrefl D hgt
  exact ⟨hκ_mem, hκ_alg, hA_ge2, hcoinc, hnot_tend⟩

/-! ### 3. Main Algebraicity Obstruction Synthesis (`v6.tex:236–255`) -/

/-- First half of the Introduction's main synthesis theorem (`v6.tex:237–244`): for `d ≥ 2` and
`ℚ`-algebraic `κ_d`:
1. `{-(1 / n^d) * log |a_d(n) - κ_d^{n^d}|}_{n ≥ 1}` is bounded;
2. `deg_ℚ(a_d(n)^{1 / n^d}) → ∞` along `n ∉ E_d` and unconditionally along all primes `p → ∞`;
3. `κ_d` is not a quadratic algebraic-integer unit;
4. for every tame prime `p ∈ Tame_d` and prime `𝔭 ∣ p` of `ℚ(κ_d)`, `κ_d^{(p)} ≠ κ_d^{p^{kd}}` for
   all large `k` and `κ_d^{(p)}` is never a `𝔭`-adic cluster point of `{κ_d^{p^{kd}}}_{k ≥ 1}`. -/
theorem algebraicity_obstructions_summary {d : ℕ} (hd : 2 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    let _ : NumberField ℚ⟮hardCoreConst d⟯ := numberField_adjoin_hardCoreConst halg
    Bornology.IsBounded ((fun n : ℕ ↦
        -(1 / ((n : ℝ) ^ d)) *
          Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|) '' Set.Ici 1) ∧
      Tendsto (fun n : ℕ ↦ (minpoly ℚ (torusRoot d n)).natDegree)
        (atTop ⊓ 𝓟 (exceptionalSet d)ᶜ) atTop ∧
      Tendsto (fun p : ℕ ↦ (minpoly ℚ (torusRoot d p)).natDegree)
        (atTop ⊓ 𝓟 {p : ℕ | p.Prime}) atTop ∧
      (∀ hint : IsIntegral ℤ (hardCoreConst d),
        (minpoly ℚ (hardCoreConst d)).natDegree = 2 → ¬ IsUnit (hardCoreConstInt hint)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ tamePrimes d →
        ∀ (𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯))
          (h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal),
            let _ : CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p :=
              charP_residueField_adicCompletion h𝔭
            let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
            let κ := algebraMap ℚ⟮hardCoreConst d⟯ L (AdjoinSimple.gen ℚ (hardCoreConst d))
            (∀ᶠ k in atTop,
              (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) ≠
                κ ^ (p ^ (k * d))) ∧
            ¬ MapClusterPt (TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) atTop
              (fun k : ℕ ↦ κ ^ (p ^ ((k + 1) * d)))) := by
  have hd1 : 1 ≤ d := by omega
  dsimp only
  refine ⟨isBounded_neg_div_log_abs_indepCountTorus_sub_pow_Ici hd1 halg,
    tendsto_natDegree_torusRoot_atTop hd1 halg,
    tendsto_natDegree_torusRoot_primes_atTop hd1 halg,
    fun hint hdeg ↦ not_isUnit_hardCoreConstInt_of_two_le_of_natDegree_eq_two hd hint hdeg, ?_⟩
  intro p _ hp_tame 𝔭 h𝔭
  exact local_comparison_hardCoreConst_of_isAlgebraic hd1 halg (mem_tamePrimes_iff.mp hp_tame) 𝔭 h𝔭

/-- Second half of the Introduction's main synthesis theorem (`v6.tex:246–254`): if `d ≥ 1` (in
particular `d ≥ 2`), `p` is prime, and `p ^ k ∈ E_d` for some `k : ℕ`, then `1 ≤ k`, `κ_d` is an
algebraic integer, and:
1. `{p^j : j ∈ ℕ} ∩ E_d` is finite whenever `p ∈ Tame_d`;
2. `p ≤ |N_{ℚ(κ_d)/ℚ}(κ_d - 1)|`;
3. `[ℚ(κ_d) : ℚ]` is a positive power of `p`;
4. `f(X) ≡ (X - 1)^{deg f} (mod p)` for `f = minpoly ℤ κ_d`;
5. `κ_d` is `𝔭`-integral with `κ_d ≡ 1 (mod 𝔭)` at every prime `𝔭` of `ℚ(κ_d)` above `p`;
6. if `p = 2` or `p = 3`, then `[ℚ(κ_d) : ℚ] = p^{kd}`. -/
theorem algebraicity_obstructions_prime_pow_summary {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hk : p ^ k ∈ exceptionalSet d) :
    let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
      numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
    let hint : IsIntegral ℤ (hardCoreConst d) := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
    (p ∈ tamePrimes d → (Set.range (fun j : ℕ ↦ p ^ j) ∩ exceptionalSet d).Finite) ∧
      (p : ℚ) ≤ |Algebra.norm ℚ (AdjoinSimple.gen ℚ (hardCoreConst d) - 1)| ∧
      (∃ r : ℕ, 1 ≤ r ∧ Module.finrank ℚ ℚ⟮hardCoreConst d⟯ = p ^ r) ∧
      (minpoly ℤ (hardCoreConst d)).map (Int.castRingHom (ZMod p)) =
        (X - 1) ^ (minpoly ℤ (hardCoreConst d)).natDegree ∧
      (∀ 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯),
        (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal →
          𝔭.valuation ℚ⟮hardCoreConst d⟯ (AdjoinSimple.gen ℚ (hardCoreConst d)) ≤ 1 ∧
            hardCoreConstInt hint - 1 ∈ 𝔭.asIdeal) ∧
      ((p = 2 ∨ p = 3) → Module.finrank ℚ ℚ⟮hardCoreConst d⟯ = p ^ (k * d)) := by
  have hk_pos : 1 ≤ k := ((setOf_pow_mem_exceptionalSet_eq hd p).subset hk).1
  have hint := isIntegral_hardCoreConst_of_mem_exceptionalSet hk
  let _ : NumberField ℚ⟮hardCoreConst d⟯ :=
    numberField_adjoin_hardCoreConst_of_mem_exceptionalSet hk
  dsimp only
  refine ⟨fun hp_tame ↦ finite_range_prime_pow_inter_exceptionalSet hd
      (mem_tamePrimes_iff.mp hp_tame),
    le_abs_norm_adjoinGen_sub_one hd hp hk_pos hk,
    exists_finrank_adjoin_hardCoreConst_eq_prime_pow hd hp hk,
    ?_,
    fun 𝔭 h𝔭 ↦ local_rigidity_of_prime_pow_mem_exceptionalSet hd hp hk_pos hk 𝔭 h𝔭,
    fun hp23 ↦ finrank_adjoin_hardCoreConst_eq_pow_of_two_or_three hd hp23 hk⟩
  rw [← hint.natDegree_minpoly_rat_eq]
  exact map_zmod_minpoly_hardCoreConst hd hp hk_pos hk

/-! ### 4. Cross-Section Local-Comparison Proof & Intended-Domain Witnesses -/

/-- Local-comparison proof that only finitely many powers of a tame prime `p` can belong to `E_d`
(`v6.tex:1449–1451`): if `κ_d` is `ℚ`-algebraic and `p ∈ Tame_d`, then `p ^ k ∉ E_d` for all
sufficiently large `k`. -/
theorem eventually_notMem_exceptionalSet_via_local_comparison {d p : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) (htame : IsTamePrime d p) :
    ∀ᶠ k : ℕ in atTop, p ^ k ∉ exceptionalSet d := by
  have hp : p.Prime := htame.prime
  have : Fact p.Prime := ⟨hp⟩
  let _ : NumberField ℚ⟮hardCoreConst d⟯ := numberField_adjoin_hardCoreConst halg
  have hfin : 1 ≤ Module.finrank ℤ (𝓞 ℚ⟮hardCoreConst d⟯) := by
    rw [RingOfIntegers.rank]; exact Module.finrank_pos
  have hdvd_span : p ∣ (Ideal.span {(p : 𝓞 ℚ⟮hardCoreConst d⟯)}).absNorm := by
    rw [Ideal.absNorm_span_natCast]; exact dvd_pow_self p (by omega)
  obtain ⟨P, hP_max, hP_under, _⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp
      (Ideal.span {(p : 𝓞 ℚ⟮hardCoreConst d⟯)}) hdvd_span
  let 𝔭 : HeightOneSpectrum (𝓞 ℚ⟮hardCoreConst d⟯) := ⟨P, hP_max.isPrime, NeZero.ne P⟩
  have h𝔭 : (p : 𝓞 ℚ⟮hardCoreConst d⟯) ∈ 𝔭.asIdeal :=
    (natCast_mem_asIdeal_iff_under_eq_span hp 𝔭).mpr hP_under
  let _ : CharP 𝓀[𝔭.adicCompletion ℚ⟮hardCoreConst d⟯] p := charP_residueField_adicCompletion h𝔭
  let L := 𝔭.adicCompletion ℚ⟮hardCoreConst d⟯
  let φ := algebraMap ℚ⟮hardCoreConst d⟯ L
  let κ := AdjoinSimple.gen ℚ (hardCoreConst d)
  let r_p : ℕ := padicValNat p (indepCountTorus d p - 1)
  by_cases hnone : ∀ k : ℕ, p ^ k ∉ exceptionalSet d
  · exact Filter.Eventually.of_forall hnone
  · push Not at hnone
    obtain ⟨k₁, hk₁⟩ := hnone
    have hk₁_pos : 1 ≤ k₁ := ((setOf_pow_mem_exceptionalSet_eq hd p).subset hk₁).1
    have hres := (residue_adicCompletion_adjoinGen_eq_padicHardCoreConst hd hk₁_pos hk₁ 𝔭).1
    have hκ1 : 1 < (ℚ⟮hardCoreConst d⟯).val κ := one_lt_hardCoreConst hd
    have hne0 : φ κ - 1 ≠ 0 := map_sub_one_ne_zero_of_one_lt (ℚ⟮hardCoreConst d⟯).val φ hκ1
    have hv_pos : 0 < (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd := by
      have hnot_u : ¬ IsUnit (⟨φ κ, adjoinGen_mem_integer_adicCompletion hk₁ 𝔭⟩ - 1 : 𝒪[L]) := by
        intro hu
        have hne_z := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu
        rw [map_sub, map_one, hres, sub_self] at hne_z
        exact hne_z rfl
      by_contra hle
      push Not at hle
      have hmem_int : φ κ - 1 ∈ 𝒪[L] :=
        sub_mem (adjoinGen_mem_integer_adicCompletion hk₁ 𝔭) (one_mem 𝒪[L])
      have hv_ge : 0 ≤ (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd :=
        (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp hmem_int
      have hv0 : (TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0)).toAdd = 0 := by omega
      have hm1 : TauCeti.normalizedValuation L (Units.mk0 (φ κ - 1) hne0) = 1 :=
        Multiplicative.toAdd.injective hv0
      apply hnot_u
      rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one]
      change TauCeti.normalizedValuationWithZero L ((Units.mk0 (φ κ - 1) hne0 : Lˣ) : L) = 1
      rw [TauCeti.normalizedValuationWithZero_coe, hm1]; rfl
    have hev_val := eventually_toAdd_normalizedValuation_padicHardCoreConst_sub_pow_of_pos
      hd htame 𝔭 hv_pos
    filter_upwards [hev_val, eventually_ge_atTop (r_p + 1)] with k ⟨hne_diff, hval_eq⟩ hk_gt hk_mem
    have hpow_int : (φ κ) ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : L) := by
      have hpow_K : κ ^ (p ^ (k * d)) = (indepCountTorus d (p ^ k) : ℚ⟮hardCoreConst d⟯) := by
        apply (algebraMap ℚ⟮hardCoreConst d⟯ ℝ).injective
        rw [map_pow, map_natCast, AdjoinSimple.algebraMap_gen, pow_mul]
        exact (mem_exceptionalSet_iff.mp hk_mem).2.symm
      simpa using congr_arg φ hpow_K
    let _ := TauCeti.finitePadicExtensionOfCharZero L p
    set δ : ℤ_[p] := padicHardCoreConst d p - indepCountTorus d (p ^ k) with hδ_def
    have hδ_map : ((TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) -
        (φ κ) ^ (p ^ (k * d))) = algebraMap ℚ_[p] L (δ : ℚ_[p]) := by
      rw [hpow_int, hδ_def, PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast,
        TauCeti.algebraMap_eq_padicToLocalField L p, TauCeti.padicToLocalField_coe]
    have hδ_neQ : (δ : ℚ_[p]) ≠ 0 := fun h0 ↦ hne_diff (by rw [hδ_map, h0, map_zero])
    have hδ_ne : δ ≠ 0 := fun h0 ↦ hδ_neQ (by simp [h0])
    have hu_eq : Units.mk0 ((TauCeti.padicIntToIntegerRing L p (padicHardCoreConst d p) : L) -
          (φ κ) ^ (p ^ (k * d))) hne_diff =
        Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) (Units.mk0 (δ : ℚ_[p]) hδ_neQ) :=
      Units.ext hδ_map
    have hk_le_val : k ≤ δ.valuation := by
      obtain ⟨c, hc⟩ := padicHardCoreConst_sub_indepCountTorus_dvd d p k
      have hc0 : c ≠ 0 := fun h0 ↦ hδ_ne (by rw [hδ_def, hc, h0, mul_zero])
      rw [hδ_def, hc, PadicInt.valuation_p_pow_mul k c hc0]
      exact Nat.le_add_right k c.valuation
    have hval_ge : (𝔭.asIdeal.ramificationIdx ℤ : ℤ) * (k : ℤ) ≤
        (TauCeti.normalizedValuation L (Units.mk0 _ hne_diff)).toAdd := by
      rw [hu_eq, TauCeti.toAdd_normalizedValuation_algebraMap,
        ← TauCeti.absoluteRamificationIndex_eq_ramificationIndex L p,
        absoluteRamificationIndex_adicCompletion_eq_ramificationIdx h𝔭,
        Padic.toAdd_normalizedValuation_eq_valuation]
      change (𝔭.asIdeal.ramificationIdx ℤ : ℤ) * (k : ℤ) ≤
        (𝔭.asIdeal.ramificationIdx ℤ : ℤ) * (δ : ℚ_[p]).valuation
      rw [PadicInt.valuation_coe]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le_val) (Nat.cast_nonneg _)
    have hram_pos : 0 < (𝔭.asIdeal.ramificationIdx ℤ : ℤ) := by
      rw [← absoluteRamificationIndex_adicCompletion_eq_ramificationIdx h𝔭]
      exact Nat.cast_pos.mpr (TauCeti.absoluteRamificationIndex_pos L p)
    have hrp_eq : padicValInt p ((indepCountTorus d p : ℤ) - 1) = (r_p : ℤ) := by
      exact_mod_cast padicValInt_indepCountTorus_sub_one_eq_padicValNat p hp.pos
    rw [hval_eq, hrp_eq] at hval_ge
    have hk_le : (k : ℤ) ≤ (r_p : ℤ) := le_of_mul_le_mul_left hval_ge hram_pos
    have hk_le_nat : k ≤ r_p := Int.ofNat_le.mp hk_le
    omega

/-- Concrete non-degenerate intended-domain verification in dimension `d = 1`: `κ_1 = φ` is a
quadratic Pisot unit, `2, 3, 5 ∈ Tame_1`, and `E_1 = ∅`. -/
theorem intended_domain_witness_dim_one :
    hardCoreConst 1 = Real.goldenRatio ∧
      TauCeti.IsPisot (hardCoreConst 1) ∧
      IsIntegral ℤ (hardCoreConst 1) ∧
      IsUnit (hardCoreConstInt isIntegral_hardCoreConst_one) ∧
      exceptionalSet 1 = ∅ ∧
      2 ∈ tamePrimes 1 ∧
      3 ∈ tamePrimes 1 ∧
      5 ∈ tamePrimes 1 :=
  ⟨hardCoreConst_one_eq_goldenRatio,
    hardCoreConst_one_eq_goldenRatio ▸ TauCeti.isPisot_goldenRatio,
    isIntegral_hardCoreConst_one,
    isUnit_hardCoreConstInt_one,
    exceptionalSet_one_eq_empty,
    two_mem_tamePrimes (le_refl 1),
    three_mem_tamePrimes (le_refl 1),
    five_mem_tamePrimes_of_not_modEq (le_refl 1) (by decide)⟩

/-- Concrete non-degenerate intended-domain verification for the hard-square constant (`d = 2`):
`√2 < κ_2 < φ`, `2, 3, 5 ∈ Tame_2`, `[ℚ(γ_2) : ℚ] = 4`, and `[ℚ(γ_3) : ℚ] = 9`. -/
theorem intended_domain_witness_dim_two :
    Real.sqrt 2 < hardCoreConst 2 ∧
      hardCoreConst 2 < Real.goldenRatio ∧
      2 ∈ tamePrimes 2 ∧
      3 ∈ tamePrimes 2 ∧
      5 ∈ tamePrimes 2 ∧
      (minpoly ℚ (torusRoot 2 2)).natDegree = 4 ∧
      (minpoly ℚ (torusRoot 2 3)).natDegree = 9 :=
  ⟨sqrt_two_lt_hardCoreConst (by decide),
    hardCoreConst_lt_goldenRatio_of_two_le (by decide),
    two_mem_tamePrimes (by decide),
    three_mem_tamePrimes (by decide),
    five_mem_tamePrimes_of_not_modEq (by decide) (by decide),
    by simpa using natDegree_minpoly_torusRoot_two_pow (d := 2) (k := 1) (by decide) (by decide),
    by simpa using natDegree_minpoly_torusRoot_three_pow (d := 2) (k := 1) (by decide) (by decide)⟩

end Papers.arxiv_2608_28332

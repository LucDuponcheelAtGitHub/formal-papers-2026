module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.BacktrackingInit

/-!
# Step-Size Excursion Growth and Global Oracle Complexity

Formalization of Section 5.2 of `arXiv:2603.29128v1`: step-size excursion growth and anchor lower
bounds, average cumulative step-size growth, geometric contraction of $\theta_K^{-1}$ on good
iterations, pigeonhole excursion estimates, and Theorem 5.3 (global $\mathcal{O}(1/\epsilon)$ and
near-linear $\widetilde{\mathcal{O}}((L + \widehat{L})/\mu)$ iteration complexity).

## Main declarations

- `Papers.arxiv_2603_29128.sInf_div_two_lt_a_one`,
  `Papers.arxiv_2603_29128.excursion_growth_branch`,
  `Papers.arxiv_2603_29128.excursion_anchor_ge`: excursion branch identity `(5.4)` and anchor
  lower bound `(5.5)`.
- `Papers.arxiv_2603_29128.aducaGrowthConst`,
  `Papers.arxiv_2603_29128.aducaWarmupSteps`,
  `Papers.arxiv_2603_29128.a0_add_sum_theta_a_ge`,
  `Papers.arxiv_2603_29128.sum_theta_a_ge_of_warmup`: cumulative step-size lower bounds.
- `Papers.arxiv_2603_29128.goodIters`,
  `Papers.arxiv_2603_29128.inv_aducaTheta_le_pow_goodIters`,
  `Papers.arxiv_2603_29128.exists_excursion_of_goodIters_lt`,
  `Papers.arxiv_2603_29128.global_complexity_from_bounds`: contraction of $\theta_K^{-1}$,
  pigeonhole excursion lemma, and global complexity reduction.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- Theorem 5.3, `Eq. (5.8)` (`main.tex:1270-1349`):
  `excursion_growth_branch`, `excursion_anchor_ge`, `a0_add_sum_theta_a_ge`,
  `sum_theta_a_ge_of_warmup`, `inv_aducaTheta_le_pow_goodIters`,
  `exists_excursion_of_goodIters_lt`, `global_complexity_from_bounds`.

## Formalization Notes

See `README.md#formalization-notes` for the initial $k = 2$ anchor $a_{k-2} = a_0 \notin
\{a_1, \dots, a_K\}$ in Theorem 5.3 when an initial $k = 2$ excursion occurs (`aducaWarmupSteps`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators

/-! ### Sequence Growth, Excursion Anchors, and Global Complexity (Theorem 5.3) -/

section SequenceGrowth

variable {β γ ρ L hatL : ℝ} {Lseq hatLseq a : ℕ → ℝ}

/-- Under `(5.1)` and $s_\infty / 2 < a_0$, all step sizes $a_k$ are strictly positive. -/
private lemma step_pos_of_rule (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k)) :
    ∀ k : ℕ, 0 < a k := by
  have ha0_pos : 0 < a 0 := lt_trans (half_pos (aducaStepInf_pos hp hL hhatL)) ha0
  exact pos_of_aducaGlobalStepRule hp ha0_pos rfl hRule

/-- Specialized branch dichotomy for $a_m$ ($m \ge 2$) under rule `(5.1)`. -/
private lemma step_dichotomy_ge_two (hp : ValidHyperparams β γ ρ)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {m : ℕ} (hm : 2 ≤ m) :
    a m = aducaRhoZero β γ ρ * a (m - 1) ∨
      ∃ sm : ℝ, aducaStepInf β γ ρ L hatL ≤ sm ∧
        a m = sm * Real.sqrt (a (m - 1) / a (m - 2)) := by
  have hm1 : 1 ≤ m := by omega
  have hstep : stepAt (a 0) a ((m : ℤ) - 2) = a (m - 2) := by
    rw [show ((m : ℤ) - 2) = ((m - 2 : ℕ) : ℤ) by omega, stepAt_natCast]
  have hrule_m : a m = aducaGlobalStepRule β γ ρ (a (m - 1)) (a (m - 2)) (Lseq m) (hatLseq m) := by
    rw [hRule m hm1, hstep]
  have hdic := (aducaStepScale_ge_stepInf hp (hLseq m hm1).2 (hhatLseq m hm1).2
    (aPrev := a (m - 1)) (aPrev2 := a (m - 2))).2
  rwa [← hrule_m] at hdic

/-- First-step lower bound $s_\infty / 2 < a_1$ (`main.tex:1282`). -/
theorem sInf_div_two_lt_a_one (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k)) :
    aducaStepInf β γ ρ L hatL / 2 < a 1 := by
  set sInf := aducaStepInf β γ ρ L hatL
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have ha0_pos : 0 < a 0 := lt_trans (half_pos hsInf) ha0
  have h1 := hRule 1 le_rfl
  have hstep : stepAt (a 0) a (((1 : ℕ) : ℤ) - 2) = a 0 :=
    stepAt_neg_of_lt_zero (a 0) a (by omega)
  rw [Nat.sub_self, hstep] at h1
  have hdic := (aducaStepScale_ge_stepInf hp (hLseq 1 le_rfl).2 (hhatLseq 1 le_rfl).2
    (aPrev := a 0) (aPrev2 := a 0)).2
  rcases hdic with hgrow | ⟨sk, hsk, hbranch⟩
  · rw [h1, hgrow]
    have hρ0 : 1 < aducaRhoZero β γ ρ := one_lt_aducaRhoZero hp
    nlinarith
  · rw [h1, hbranch, div_self ha0_pos.ne', Real.sqrt_one, mul_one]
    linarith

/-- Geometric growth-branch identity `(5.4)` (`main.tex:1286`):
whenever $a_{j-2} < s_\infty / 2$ and $a_j < s_\infty / 2$ ($j \ge k + 2$, $k \ge 2$), step $j$
must take the geometric growth branch $a_j = \rho_0 a_{j-1}$. -/
theorem excursion_growth_branch (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {k j : ℕ} (hk : 2 ≤ k) (hj : k + 2 ≤ j)
    (hj2 : a (j - 2) < aducaStepInf β γ ρ L hatL / 2)
    (hj0 : a j < aducaStepInf β γ ρ L hatL / 2) :
    a j = aducaRhoZero β γ ρ * a (j - 1) := by
  set sInf := aducaStepInf β γ ρ L hatL
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  rcases step_dichotomy_ge_two hp hLseq hhatLseq hRule (m := j) (by omega) with
    hgrow | ⟨sj, hsj, hbranch⟩
  · exact hgrow
  · exfalso
    have hsm := simpleUnknownMuStepCond_of_aducaGlobalStepRule hp (ha_pos 0) rfl
      (fun n hn ↦ (hLseq n hn).1) (fun n hn ↦ (hhatLseq n hn).1) hRule
    have hle_rho : a j ≤ aducaRhoZero β γ ρ * a (j - 1) := hsm.le_rhoZero j (by omega)
    have hamgm := claim_am_gm (ha_pos j) (ha_pos (j - 1)) (ha_pos (j - 2))
      (aducaRhoZero_pos hp) (le_trans hsInf.le hsj) hle_rho hbranch
    have hρ2 : Real.sqrt (aducaRhoZero β γ ρ) < 2 := by
      have := aducaRhoZero_lt_two hp
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hgt : sInf < 2 * sj / Real.sqrt (aducaRhoZero β γ ρ) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (aducaRhoZero_pos hp))]
      nlinarith
    linarith

/-- Strict anchor lower bound `(5.5)` (`main.tex:1292-1321`): for any
contiguous excursion $\{k, \dots, k + t - 1\}$ ($k \ge 2$, $t \ge 1$) of step sizes below
$s_\infty / 2$ preceded by $a_{k-1} \ge s_\infty / 2$, the anchor $a_{k-2}$ strictly exceeds
$(s_\infty / 2) \rho_0^{2t}$. -/
theorem excursion_anchor_lt (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hk1 : aducaStepInf β γ ρ L hatL / 2 ≤ a (k - 1))
    (hex : ∀ j ∈ Finset.Icc k (k + t - 1), a j < aducaStepInf β γ ρ L hatL / 2) :
    (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * t) < a (k - 2) := by
  set sInf := aducaStepInf β γ ρ L hatL
  set ρ₀ := aducaRhoZero β γ ρ
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hρ0_gt1 : 1 < ρ₀ := one_lt_aducaRhoZero hp
  have hρ0_pos : 0 < ρ₀ := aducaRhoZero_pos hp
  have hρ0_lt2 : ρ₀ < 2 := aducaRhoZero_lt_two hp
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  have hak_lt : a k < sInf / 2 := hex k (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hdic_k := step_dichotomy_ge_two hp hLseq hhatLseq hRule hk
  have hak_ne_grow : a k ≠ ρ₀ * a (k - 1) := by nlinarith
  obtain ⟨sk, hsk, hak_eq⟩ := hdic_k.resolve_left hak_ne_grow
  by_cases hcase1 : t = 1 ∨ a (k + 1) = ρ₀ * a k
  · -- Case 1 (`main.tex:1292-1300`): `t = 1` or `a (k + 1) = ρ₀ * a k`
    have hpow_end : ρ₀ ^ (t - 1) * a k = a (k + t - 1) := by
      have hind : ∀ i : ℕ, i ≤ t - 1 → ρ₀ ^ i * a k = a (k + i) := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          rcases eq_or_ne i 0 with rfl | hi0
          · rcases hcase1 with rfl | hg1
            · omega
            · simpa using hg1.symm
          · have hgrow := excursion_growth_branch hp hL hhatL hLseq hhatLseq ha0 hRule hk
              (j := k + i + 1) (by omega)
              (hex (k + i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              (hex (k + i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            rw [show k + i + 1 - 1 = k + i by omega] at hgrow
            rw [← Nat.add_assoc k i 1, hgrow, ← ih (by omega), pow_succ']
            ring
      simpa only [show k + (t - 1) = k + t - 1 by omega] using hind (t - 1) le_rfl
    have hend_lt : ρ₀ ^ (t - 1) * a k < sInf / 2 := by
      rw [hpow_end]
      exact hex (k + t - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hge_sInf : sInf * Real.sqrt (a (k - 1) / a (k - 2)) ≤ a k := by
      rw [hak_eq]
      exact mul_le_mul_of_nonneg_right hsk (Real.sqrt_nonneg _)
    have hlt_half : ρ₀ ^ (t - 1) * Real.sqrt (a (k - 1) / a (k - 2)) < 1 / 2 := by
      have hpos_pow1 : 0 ≤ ρ₀ ^ (t - 1) := pow_nonneg hρ0_pos.le _
      have h1 : sInf * (ρ₀ ^ (t - 1) * Real.sqrt (a (k - 1) / a (k - 2))) < sInf / 2 := by
        calc sInf * (ρ₀ ^ (t - 1) * Real.sqrt (a (k - 1) / a (k - 2)))
            = ρ₀ ^ (t - 1) * (sInf * Real.sqrt (a (k - 1) / a (k - 2))) := by ring
          _ ≤ ρ₀ ^ (t - 1) * a k := mul_le_mul_of_nonneg_left hge_sInf hpos_pow1
          _ < sInf / 2 := hend_lt
      nlinarith
    have hsq : (ρ₀ ^ (t - 1)) ^ 2 * (a (k - 1) / a (k - 2)) < 1 / 4 := by
      have hnonneg : 0 ≤ ρ₀ ^ (t - 1) * Real.sqrt (a (k - 1) / a (k - 2)) :=
        mul_nonneg (pow_nonneg hρ0_pos.le _) (Real.sqrt_nonneg _)
      have hsq1 : (ρ₀ ^ (t - 1) * Real.sqrt (a (k - 1) / a (k - 2))) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlt_half hnonneg (by norm_num)
      rw [mul_pow, Real.sq_sqrt (div_nonneg (ha_pos (k - 1)).le (ha_pos (k - 2)).le)] at hsq1
      linarith
    have hmul_ak2 : 4 * a (k - 1) * ρ₀ ^ (2 * (t - 1)) < a (k - 2) := by
      have hak2_pos := ha_pos (k - 2)
      rw [← pow_mul, mul_comm (t - 1) 2] at hsq
      have hclear : ρ₀ ^ (2 * (t - 1)) * a (k - 1) < a (k - 2) / 4 := by
        have := mul_lt_mul_of_pos_right hsq hak2_pos
        rwa [mul_assoc, div_mul_cancel₀ _ hak2_pos.ne', one_div_mul_eq_div] at this
      linarith
    have hρ_sq : ρ₀ ^ 2 < 4 := by nlinarith
    have hpow_split : ρ₀ ^ (2 * t) = ρ₀ ^ 2 * ρ₀ ^ (2 * (t - 1)) := by
      rw [← pow_add]
      congr 1
      omega
    have hpos_pow : 0 < ρ₀ ^ (2 * (t - 1)) := pow_pos hρ0_pos _
    calc (sInf / 2) * ρ₀ ^ (2 * t)
        = (sInf / 2) * (ρ₀ ^ 2 * ρ₀ ^ (2 * (t - 1))) := by rw [hpow_split]
      _ < (sInf / 2) * (4 * ρ₀ ^ (2 * (t - 1))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hρ_sq hpos_pow) (half_pos hsInf)
      _ = 4 * (sInf / 2) * ρ₀ ^ (2 * (t - 1)) := by ring
      _ ≤ 4 * a (k - 1) * ρ₀ ^ (2 * (t - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos_pow.le
      _ < a (k - 2) := hmul_ak2
  · -- Case 2 (`main.tex:1302-1317`): `t ≥ 2` and `a (k + 1)` takes the second branch
    push Not at hcase1
    obtain ⟨ht_ne1, hak1_ne_grow⟩ := hcase1
    have ht2 : 2 ≤ t := by omega
    have hdic_k1 := step_dichotomy_ge_two hp hLseq hhatLseq hRule (m := k + 1) (by omega)
    rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega] at hdic_k1
    obtain ⟨sk1, hsk1, hak1_eq⟩ := hdic_k1.resolve_left hak1_ne_grow
    have hpow_end : ρ₀ ^ (t - 2) * a (k + 1) = a (k + t - 1) := by
      have hind : ∀ m : ℕ, m ≤ t - 2 → ρ₀ ^ m * a (k + 1) = a (k + 1 + m) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hgrow := excursion_growth_branch hp hL hhatL hLseq hhatLseq ha0 hRule hk
            (j := k + 1 + m + 1) (by omega)
            (hex (k + 1 + m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (hex (k + 1 + m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          rw [Nat.add_sub_cancel] at hgrow
          rw [← Nat.add_assoc (k + 1) m 1, hgrow, ← ih (by omega), pow_succ']
          ring
      simpa only [show k + 1 + (t - 2) = k + t - 1 by omega] using hind (t - 2) le_rfl
    have hend_lt : ρ₀ ^ (t - 2) * a (k + 1) < sInf / 2 := by
      rw [hpow_end]
      exact hex (k + t - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hrel1 : a k ^ 2 * a (k - 2) = sk ^ 2 * a (k - 1) := by
      have hsq : a k ^ 2 = sk ^ 2 * (a (k - 1) / a (k - 2)) := by
        rw [hak_eq, mul_pow, Real.sq_sqrt (div_nonneg (ha_pos (k - 1)).le (ha_pos (k - 2)).le)]
      rw [hsq, mul_assoc, div_mul_cancel₀ _ (ha_pos (k - 2)).ne']
    have hrel2 : a (k + 1) ^ 2 * a (k - 1) = sk1 ^ 2 * a k := by
      have hsq : a (k + 1) ^ 2 = sk1 ^ 2 * (a k / a (k - 1)) := by
        rw [hak1_eq, mul_pow, Real.sq_sqrt (div_nonneg (ha_pos k).le (ha_pos (k - 1)).le)]
      rw [hsq, mul_assoc, div_mul_cancel₀ _ (ha_pos (k - 1)).ne']
    have hrel_comb : a k * a (k + 1) ^ 2 * a (k - 2) = sk ^ 2 * sk1 ^ 2 := by
      have hak_pos := ha_pos k
      apply mul_left_cancel₀ hak_pos.ne'
      calc a k * (a k * a (k + 1) ^ 2 * a (k - 2))
          = (a k ^ 2 * a (k - 2)) * a (k + 1) ^ 2 := by ring
        _ = sk ^ 2 * (a (k + 1) ^ 2 * a (k - 1)) := by rw [hrel1]; ring
        _ = a k * (sk ^ 2 * sk1 ^ 2) := by rw [hrel2]; ring
    have hscaled : a k * (ρ₀ ^ (t - 2) * a (k + 1)) ^ 2 * a (k - 2) =
        sk ^ 2 * sk1 ^ 2 * ρ₀ ^ (2 * (t - 2)) := by
      calc a k * (ρ₀ ^ (t - 2) * a (k + 1)) ^ 2 * a (k - 2)
          = (a k * a (k + 1) ^ 2 * a (k - 2)) * (ρ₀ ^ (t - 2)) ^ 2 := by ring
        _ = sk ^ 2 * sk1 ^ 2 * ρ₀ ^ (2 * (t - 2)) := by
            rw [hrel_comb, ← pow_mul, mul_comm (t - 2) 2]
    have hprod_lt : a k * (ρ₀ ^ (t - 2) * a (k + 1)) ^ 2 < sInf ^ 3 / 8 := by
      have hsq_lt : (ρ₀ ^ (t - 2) * a (k + 1)) ^ 2 < (sInf / 2) ^ 2 :=
        pow_lt_pow_left₀ hend_lt (mul_nonneg (pow_nonneg hρ0_pos.le _) (ha_pos (k + 1)).le)
          (by norm_num)
      have hmul_lt : a k * (ρ₀ ^ (t - 2) * a (k + 1)) ^ 2 < (sInf / 2) * (sInf / 2) ^ 2 :=
        mul_lt_mul'' hak_lt hsq_lt (ha_pos k).le (sq_nonneg _)
      linarith [show (sInf / 2) * (sInf / 2) ^ 2 = sInf ^ 3 / 8 by ring]
    have hsk_lb : sInf ^ 4 ≤ sk ^ 2 * sk1 ^ 2 := by
      have hs1 : sInf ^ 2 ≤ sk ^ 2 := pow_le_pow_left₀ hsInf.le hsk 2
      have hs2 : sInf ^ 2 ≤ sk1 ^ 2 := pow_le_pow_left₀ hsInf.le hsk1 2
      calc sInf ^ 4 = sInf ^ 2 * sInf ^ 2 := by ring
        _ ≤ sk ^ 2 * sk1 ^ 2 := mul_le_mul hs1 hs2 (sq_nonneg _) (sq_nonneg _)
    have hp_pos : 0 < ρ₀ ^ (2 * (t - 2)) := pow_pos hρ0_pos _
    have h8 : 8 * sInf * ρ₀ ^ (2 * (t - 2)) < a (k - 2) := by
      have hs3_pos : 0 < sInf ^ 3 := pow_pos hsInf 3
      have h1 : sInf ^ 4 * ρ₀ ^ (2 * (t - 2)) < (sInf ^ 3 / 8) * a (k - 2) := by
        calc sInf ^ 4 * ρ₀ ^ (2 * (t - 2))
            ≤ sk ^ 2 * sk1 ^ 2 * ρ₀ ^ (2 * (t - 2)) :=
              mul_le_mul_of_nonneg_right hsk_lb hp_pos.le
          _ = a k * (ρ₀ ^ (t - 2) * a (k + 1)) ^ 2 * a (k - 2) := hscaled.symm
          _ < (sInf ^ 3 / 8) * a (k - 2) :=
              mul_lt_mul_of_pos_right hprod_lt (ha_pos (k - 2))
      have h2 : sInf ^ 3 * (8 * sInf * ρ₀ ^ (2 * (t - 2))) < sInf ^ 3 * a (k - 2) := by linarith
      exact lt_of_mul_lt_mul_left h2 hs3_pos.le
    have hρ4 : ρ₀ ^ 4 < 16 := by
      have hρ2 : ρ₀ ^ 2 < 4 := by nlinarith
      nlinarith [sq_nonneg ρ₀]
    have hpow_split : ρ₀ ^ (2 * t) = ρ₀ ^ 4 * ρ₀ ^ (2 * (t - 2)) := by
      rw [← pow_add]
      congr 1
      omega
    calc (sInf / 2) * ρ₀ ^ (2 * t)
        = (sInf / 2) * (ρ₀ ^ 4 * ρ₀ ^ (2 * (t - 2))) := by rw [hpow_split]
      _ < (sInf / 2) * (16 * ρ₀ ^ (2 * (t - 2))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hρ4 hp_pos) (half_pos hsInf)
      _ = 8 * sInf * ρ₀ ^ (2 * (t - 2)) := by ring
      _ < a (k - 2) := h8

/-- Non-strict anchor lower bound `Eq. (5.5)` (`main.tex:1320`):
$(s_\infty / 2) \rho_0^{2t} \le a_{k-2}$. -/
theorem excursion_anchor_ge (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hk1 : aducaStepInf β γ ρ L hatL / 2 ≤ a (k - 1))
    (hex : ∀ j ∈ Finset.Icc k (k + t - 1), a j < aducaStepInf β γ ρ L hatL / 2) :
    (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * t) ≤ a (k - 2) :=
  (excursion_anchor_lt hp hL hhatL hLseq hhatLseq ha0 hRule hk ht hk1 hex).le

/-- Initial excursion cap at $k = 2$: if $a_2, \dots, a_{t+1} < s_\infty / 2$ ($t \ge 1$), then
$(s_\infty / 2) \rho_0^{2t} < a_0$ (and in particular no excursion can start at $k = 2$ when
$a_0 \le (s_\infty / 2) \rho_0^2$). -/
theorem initial_excursion_lt_a_zero (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {t : ℕ} (ht : 1 ≤ t)
    (hex : ∀ j ∈ Finset.Icc 2 (2 + t - 1), a j < aducaStepInf β γ ρ L hatL / 2) :
    (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * t) < a 0 :=
  excursion_anchor_lt hp hL hhatL hLseq hhatLseq ha0 hRule (k := 2) le_rfl ht
    (sInf_div_two_lt_a_one hp hL hhatL hLseq hhatLseq ha0 hRule).le hex

/-- Explicit universal average step-size growth factor $C' := \min\{1, 2(\rho_0 - 1)\} > 0$
(`main.tex:1329-1331`). -/
def aducaGrowthConst (β γ ρ : ℝ) : ℝ :=
  min 1 (2 * (aducaRhoZero β γ ρ - 1))

theorem aducaGrowthConst_def (β γ ρ : ℝ) :
    aducaGrowthConst β γ ρ = min 1 (2 * (aducaRhoZero β γ ρ - 1)) := by rfl

/-- Positivity $0 < \mathrm{aducaGrowthConst}(\beta, \gamma, \rho)$ under `ValidHyperparams`. -/
theorem aducaGrowthConst_pos (hp : ValidHyperparams β γ ρ) : 0 < aducaGrowthConst β γ ρ :=
  lt_min zero_lt_one (mul_pos (by norm_num) (sub_pos.mpr (one_lt_aducaRhoZero hp)))

/-- Upper bound $\mathrm{aducaGrowthConst}(\beta, \gamma, \rho) \le 1$. -/
theorem aducaGrowthConst_le_one (β γ ρ : ℝ) : aducaGrowthConst β γ ρ ≤ 1 :=
  min_le_left _ _

/-- Bernoulli lower bound $C' (t + 1) \le \rho_0^{2t}$ for all $t \ge 0$ (`main.tex:1327-1330`). -/
private lemma growthConst_mul_succ_le_pow (hp : ValidHyperparams β γ ρ) (t : ℕ) :
    aducaGrowthConst β γ ρ * ((t + 1 : ℕ) : ℝ) ≤ aducaRhoZero β γ ρ ^ (2 * t) := by
  set x := aducaRhoZero β γ ρ - 1
  have hx : 0 < x := sub_pos.mpr (one_lt_aducaRhoZero hp)
  have hbern := one_add_mul_le_pow (a := x) (by linarith) (2 * t)
  have hbase : 1 + x = aducaRhoZero β γ ρ := by ring
  rw [hbase, Nat.cast_mul, Nat.cast_ofNat] at hbern
  have hc1 : aducaGrowthConst β γ ρ ≤ 1 := min_le_left _ _
  have hc2 : aducaGrowthConst β γ ρ ≤ 2 * x := min_le_right _ _
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  calc aducaGrowthConst β γ ρ * ((t + 1 : ℕ) : ℝ)
      = aducaGrowthConst β γ ρ + aducaGrowthConst β γ ρ * (t : ℝ) := by push_cast; ring
    _ ≤ 1 + (2 * x) * (t : ℝ) :=
        add_le_add hc1 (mul_le_mul_of_nonneg_right hc2 ht_nn)
    _ = 1 + 2 * (t : ℝ) * x := by ring
    _ ≤ aducaRhoZero β γ ρ ^ (2 * t) := hbern

/-- Initial warmup threshold $T_0 := \lfloor \log_{\rho_0}(\sqrt{2 a_0 / s_\infty}) \rfloor_+$
bounding the maximum possible length of a $k = 2$ excursion when $a_0$ is chosen manually above
$(s_\infty / 2) \rho_0^2$. -/
def aducaWarmupSteps (β γ ρ L hatL a₀ : ℝ) : ℕ :=
  ⌊Real.logb (aducaRhoZero β γ ρ) (Real.sqrt (2 * a₀ / aducaStepInf β γ ρ L hatL))⌋₊

theorem aducaWarmupSteps_def (β γ ρ L hatL a₀ : ℝ) :
    aducaWarmupSteps β γ ρ L hatL a₀ =
      ⌊Real.logb (aducaRhoZero β γ ρ) (Real.sqrt (2 * a₀ / aducaStepInf β γ ρ L hatL))⌋₊ := by rfl

/-- Vanishing warmup $T_0 = 0$ whenever $0 < a_0 < (s_\infty / 2) \rho_0^2$ (for example when
$a_0 \le s_\infty$ and $\rho_0 > \sqrt{2}$). -/
theorem aducaWarmupSteps_eq_zero_of_lt (hp : ValidHyperparams β γ ρ) (hL : 0 < L)
    (hhatL : 0 < hatL) {a₀ : ℝ} (ha0_pos : 0 < a₀)
    (hlt : a₀ < (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ 2) :
    aducaWarmupSteps β γ ρ L hatL a₀ = 0 := by
  rw [aducaWarmupSteps_def, Nat.floor_eq_zero]
  set sInf := aducaStepInf β γ ρ L hatL
  set ρ₀ := aducaRhoZero β γ ρ
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hρ0 : 1 < ρ₀ := one_lt_aducaRhoZero hp
  have hrad_lt : 2 * a₀ / sInf < ρ₀ ^ 2 := by
    rw [div_lt_iff₀ hsInf]
    linarith
  have hsqrt_lt : Real.sqrt (2 * a₀ / sInf) < ρ₀ := by
    simpa only [Real.sqrt_sq (lt_trans zero_lt_one hρ0).le] using Real.sqrt_lt_sqrt
      (div_nonneg (by positivity) hsInf.le) hrad_lt
  have hsqrt_pos : 0 < Real.sqrt (2 * a₀ / sInf) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) hsInf)
  exact (Real.logb_lt_iff_lt_rpow hρ0 hsqrt_pos).mpr (by simpa using hsqrt_lt)

/-- Strict upper cap $a_0 < (s_\infty / 2) \rho_0^{2(T_0 + 1)}$ for `T₀ = aducaWarmupSteps`. -/
theorem a_zero_lt_warmup_pow (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    {a₀ : ℝ} (ha0 : aducaStepInf β γ ρ L hatL / 2 < a₀) :
    a₀ < (aducaStepInf β γ ρ L hatL / 2) *
      aducaRhoZero β γ ρ ^ (2 * (aducaWarmupSteps β γ ρ L hatL a₀ + 1)) := by
  set sInf := aducaStepInf β γ ρ L hatL
  set ρ₀ := aducaRhoZero β γ ρ
  set T₀ := aducaWarmupSteps β γ ρ L hatL a₀
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hρ0 : 1 < ρ₀ := one_lt_aducaRhoZero hp
  have hrad_gt1 : 1 < 2 * a₀ / sInf := (one_lt_div hsInf).mpr (by linarith)
  have hsqrt_gt1 : 1 < Real.sqrt (2 * a₀ / sInf) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hlt1 : Real.logb ρ₀ (Real.sqrt (2 * a₀ / sInf)) < (T₀ : ℝ) + 1 :=
    Nat.lt_floor_add_one (Real.logb ρ₀ (Real.sqrt (2 * a₀ / sInf)))
  have hlt_floor : Real.logb ρ₀ (Real.sqrt (2 * a₀ / sInf)) < ((T₀ + 1 : ℕ) : ℝ) := by
    rwa [Nat.cast_add, Nat.cast_one]
  have hrpow : Real.sqrt (2 * a₀ / sInf) < ρ₀ ^ (T₀ + 1) := by
    have h := (Real.logb_lt_iff_lt_rpow hρ0 (lt_trans zero_lt_one hsqrt_gt1)).mp hlt_floor
    rwa [Real.rpow_natCast] at h
  have hsq : 2 * a₀ / sInf < ρ₀ ^ (2 * (T₀ + 1)) := by
    have h := pow_lt_pow_left₀ hrpow (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (T₀ + 1) 2] at h
  linarith [(div_lt_iff₀ hsInf).mp hsq]

private lemma sum_Icc_last_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {K : ℕ} (hK : 1 ≤ K) :
    (∑ j ∈ Finset.Icc 1 (K - 1), f j) + f K ≤ ∑ j ∈ Finset.Icc 1 K, f j := by
  have hsub : insert K (Finset.Icc 1 (K - 1)) ⊆ Finset.Icc 1 K := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢; omega
  have hnotmem : K ∉ Finset.Icc 1 (K - 1) := by simp only [Finset.mem_Icc]; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf j
  rwa [Finset.sum_insert hnotmem, add_comm] at hle

private lemma sum_Icc_anchor_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {k K : ℕ}
    (hk : 3 ≤ k) (hkK : k ≤ K) :
    (∑ j ∈ Finset.Icc 1 (k - 3), f j) + f (k - 2) + f (k - 1) ≤
      ∑ j ∈ Finset.Icc 1 K, f j := by
  set S := insert (k - 1) (insert (k - 2) (Finset.Icc 1 (k - 3)))
  have hsub : S ⊆ Finset.Icc 1 K := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_Icc] at hx ⊢; omega
  have hn1 : k - 2 ∉ Finset.Icc 1 (k - 3) := by simp only [Finset.mem_Icc]; omega
  have hn2 : k - 1 ∉ insert (k - 2) (Finset.Icc 1 (k - 3)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hf j
  rw [Finset.sum_insert hn2, Finset.sum_insert hn1] at hle
  linarith

private lemma exists_trailing_excursion {s : ℝ} (ha0 : s ≤ a 0) (ha1 : s ≤ a 1)
    {K : ℕ} (haK : a K < s) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ K ∧ s ≤ a (k - 1) ∧ ∀ j ∈ Finset.Icc k K, a j < s := by
  classical
  have hK2 : 2 ≤ K := by by_contra hlt; interval_cases K <;> linarith
  let G := (Finset.Icc 0 K).filter fun i ↦ s ≤ a i
  have h1_mem : 1 ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha1⟩
  have hne : G.Nonempty := ⟨1, h1_mem⟩
  let m := G.max' hne
  have hm_mem : m ∈ G := Finset.max'_mem G hne
  have hm_ge1 : 1 ≤ m := Finset.le_max' G 1 h1_mem
  have hm_leK : m ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
  have hm_neK : m ≠ K := fun heq ↦ by
    have := (Finset.mem_filter.mp hm_mem).2; rw [heq] at this; linarith
  refine ⟨m + 1, by omega, by omega, (Finset.mem_filter.mp hm_mem).2, fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hjm, hjK⟩
  by_contra hge; push Not at hge
  have := Finset.le_max' G j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjK⟩, hge⟩)
  omega

private lemma a0_add_sum_a_ge (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k)) (K : ℕ) :
    aducaGrowthConst β γ ρ * (K : ℝ) * (aducaStepInf β γ ρ L hatL / 2) ≤
      a 0 + ∑ j ∈ Finset.Icc 1 K, a j := by
  set sInf := aducaStepInf β γ ρ L hatL
  set c := aducaGrowthConst β γ ρ
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hc_le1 : c ≤ 1 := aducaGrowthConst_le_one β γ ρ
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ (step_pos_of_rule hp hL hhatL ha0 hRule j).le
  have ha1 := sInf_div_two_lt_a_one hp hL hhatL hLseq hhatLseq ha0 hRule
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [ha_nn 0]
    · by_cases hgood : sInf / 2 ≤ a K
      · have hprev := ih (K - 1) (by omega)
        have hsplit := sum_Icc_last_le ha_nn hK
        have hcK : c * (sInf / 2) ≤ a K :=
          le_trans (mul_le_of_le_one_left (half_pos hsInf).le hc_le1) hgood
        have hcast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hK, Nat.cast_one, sub_add_cancel]
        rw [hcast]; linarith
      · push Not at hgood
        obtain ⟨k, hk2, hkK, hk1, hex⟩ := exists_trailing_excursion ha0.le ha1.le hgood
        let t := K - k + 1
        have ht1 : 1 ≤ t := by omega
        have hkt : k + t - 1 = K := by omega
        have hanch := excursion_anchor_ge hp hL hhatL hLseq hhatLseq ha0 hRule hk2 ht1 hk1
          (by rwa [hkt])
        have hbern : c * ((t + 1 : ℕ) : ℝ) * (sInf / 2) ≤ a (k - 2) := by
          calc c * ((t + 1 : ℕ) : ℝ) * (sInf / 2)
              = (sInf / 2) * (c * ((t + 1 : ℕ) : ℝ)) := by ring
            _ ≤ (sInf / 2) * aducaRhoZero β γ ρ ^ (2 * t) :=
                mul_le_mul_of_nonneg_left (growthConst_mul_succ_le_pow hp t) (half_pos hsInf).le
            _ ≤ a (k - 2) := hanch
        by_cases hk_eq2 : k = 2
        · subst hk_eq2
          have hK_eq : K = t + 1 := by omega
          have hbern0 : c * (K : ℝ) * (sInf / 2) ≤ a 0 := by rw [hK_eq]; simpa using hbern
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 K, a j := Finset.sum_nonneg fun j _ ↦ ha_nn j
          linarith
        · have hk3 : 3 ≤ k := by omega
          have hprev := ih (k - 3) (by omega)
          have hsplit := sum_Icc_anchor_le ha_nn hk3 hkK
          have hc1 : c * (sInf / 2) ≤ a (k - 1) :=
            le_trans (mul_le_of_le_one_left (half_pos hsInf).le hc_le1) hk1
          have hnat : ((k - 3 : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
            have : (k - 3) + (t + 1) + 1 = K := by omega
            exact_mod_cast this
          calc c * (K : ℝ) * (sInf / 2)
              = c * ((k - 3 : ℕ) : ℝ) * (sInf / 2) +
                  c * ((t + 1 : ℕ) : ℝ) * (sInf / 2) + c * (sInf / 2) := by rw [← hnat]; ring
            _ ≤ a 0 + ∑ j ∈ Finset.Icc 1 K, a j := by linarith

/-- Unified unweighted cumulative step-size lower bound whenever every $k = 2$ excursion has length
at most $T_0$. -/
private lemma sum_a_ge_of_k2_bound (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {T₀ : ℕ}
    (hk2_cap : ∀ t : ℕ, 1 ≤ t →
      (∀ j ∈ Finset.Icc 2 (2 + t - 1), a j < aducaStepInf β γ ρ L hatL / 2) → t ≤ T₀)
    (K : ℕ) :
    aducaGrowthConst β γ ρ * ((K - T₀ : ℕ) : ℝ) * (aducaStepInf β γ ρ L hatL / 2) ≤
      ∑ j ∈ Finset.Icc 1 K, a j := by
  set sInf := aducaStepInf β γ ρ L hatL
  set c := aducaGrowthConst β γ ρ
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hc_pos : 0 < c := aducaGrowthConst_pos hp
  have hc_le1 : c ≤ 1 := aducaGrowthConst_le_one β γ ρ
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ (step_pos_of_rule hp hL hhatL ha0 hRule j).le
  have ha1 := sInf_div_two_lt_a_one hp hL hhatL hLseq hhatLseq ha0 hRule
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    by_cases hKT : K ≤ T₀
    · rw [Nat.sub_eq_zero_of_le hKT, Nat.cast_zero, mul_zero, zero_mul]
      exact Finset.sum_nonneg fun j _ ↦ ha_nn j
    · push Not at hKT
      have hK1 : 1 ≤ K := by omega
      by_cases hgood : sInf / 2 ≤ a K
      · have hprev := ih (K - 1) (by omega)
        have hsplit := sum_Icc_last_le ha_nn hK1
        have hcK : c * (sInf / 2) ≤ a K :=
          le_trans (mul_le_of_le_one_left (half_pos hsInf).le hc_le1) hgood
        have hnat : ((K - T₀ : ℕ) : ℝ) = ((K - 1 - T₀ : ℕ) : ℝ) + 1 := by
          have : K - T₀ = (K - 1 - T₀) + 1 := by omega
          exact_mod_cast this
        rw [hnat]; linarith
      · push Not at hgood
        obtain ⟨k, hk2, hkK, hk1, hex⟩ := exists_trailing_excursion ha0.le ha1.le hgood
        let t := K - k + 1
        have ht1 : 1 ≤ t := by omega
        have hkt : k + t - 1 = K := by omega
        by_cases hk_eq2 : k = 2
        · subst hk_eq2
          have ht_le : t ≤ T₀ := hk2_cap t ht1 (by rwa [hkt])
          have hsub1 : K - T₀ = 1 := by omega
          have h1_le : a 1 ≤ ∑ j ∈ Finset.Icc 1 K, a j :=
            Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩)
          have hc1 : c * (sInf / 2) ≤ a 1 :=
            le_trans (mul_le_of_le_one_left (half_pos hsInf).le hc_le1) ha1.le
          rw [hsub1, Nat.cast_one, mul_one]; linarith
        · have hk3 : 3 ≤ k := by omega
          have hprev := ih (k - 3) (by omega)
          have hsplit := sum_Icc_anchor_le ha_nn hk3 hkK
          have hanch := excursion_anchor_ge hp hL hhatL hLseq hhatLseq ha0 hRule hk2 ht1 hk1
            (by rwa [hkt])
          have hbern : c * ((t + 1 : ℕ) : ℝ) * (sInf / 2) ≤ a (k - 2) := by
            calc c * ((t + 1 : ℕ) : ℝ) * (sInf / 2)
                = (sInf / 2) * (c * ((t + 1 : ℕ) : ℝ)) := by ring
              _ ≤ (sInf / 2) * aducaRhoZero β γ ρ ^ (2 * t) :=
                  mul_le_mul_of_nonneg_left (growthConst_mul_succ_le_pow hp t) (half_pos hsInf).le
              _ ≤ a (k - 2) := hanch
          have hc1 : c * (sInf / 2) ≤ a (k - 1) :=
            le_trans (mul_le_of_le_one_left (half_pos hsInf).le hc_le1) hk1
          have hnat_le : ((K - T₀ : ℕ) : ℝ) ≤
              ((k - 3 - T₀ : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) + 1 := by
            have : K - T₀ ≤ (k - 3 - T₀) + (t + 1) + 1 := by omega
            exact_mod_cast this
          calc c * ((K - T₀ : ℕ) : ℝ) * (sInf / 2)
              ≤ c * (((k - 3 - T₀ : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) + 1) * (sInf / 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hnat_le hc_pos.le) (half_pos hsInf).le
            _ = c * ((k - 3 - T₀ : ℕ) : ℝ) * (sInf / 2) +
                  c * ((t + 1 : ℕ) : ℝ) * (sInf / 2) + c * (sInf / 2) := by ring
            _ ≤ ∑ j ∈ Finset.Icc 1 K, a j := by linarith

private lemma sum_a_le_sum_theta_a {μ : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha_pos : ∀ k, 0 < a k) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, a j ≤ ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j :=
  Finset.sum_le_sum fun j _ ↦
    le_mul_of_one_le_left (ha_pos j).le (one_le_aducaTheta hp hμ ha_pos j)

/-- Cumulative weighted step-size lower bound including $a_0$: for all $\mu \ge 0$ and $K \ge 0$,
$a_0 + \sum_{j=1}^K \theta_j a_j \ge C' K (s_\infty / 2)$. -/
theorem a0_add_sum_theta_a_ge {μ : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k)) (K : ℕ) :
    aducaGrowthConst β γ ρ * (K : ℝ) * (aducaStepInf β γ ρ L hatL / 2) ≤
      a 0 + ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j := by
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  linarith [a0_add_sum_a_ge hp hL hhatL hLseq hhatLseq ha0 hRule K,
    sum_a_le_sum_theta_a hp hμ ha_pos K]

/-- Cumulative weighted step-size lower bound after warmup $T_0$ (`main.tex:1323-1334`): for any
$T_0 \in \mathbb{N}$ with $a_0 \le (s_\infty / 2) \rho_0^{2(T_0 + 1)}$ (in particular
$T_0 = \mathrm{aducaWarmupSteps}(\beta, \gamma, \rho, L, \widehat{L}, a_0)$),
$A_K = \sum_{j=1}^K \theta_j a_j \ge C' (K - T_0) (s_\infty / 2)$ for all $K \ge 0$. -/
theorem sum_theta_a_ge_of_warmup {μ : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {T₀ : ℕ}
    (hcap : a 0 ≤ (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * (T₀ + 1)))
    (K : ℕ) :
    aducaGrowthConst β γ ρ * ((K - T₀ : ℕ) : ℝ) * (aducaStepInf β γ ρ L hatL / 2) ≤
      ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j := by
  have hsInf : 0 < aducaStepInf β γ ρ L hatL := aducaStepInf_pos hp hL hhatL
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  refine le_trans (sum_a_ge_of_k2_bound hp hL hhatL hLseq hhatLseq ha0 hRule ?_ K)
    (sum_a_le_sum_theta_a hp hμ ha_pos K)
  intro t ht hex
  have hlt := initial_excursion_lt_a_zero hp hL hhatL hLseq hhatLseq ha0 hRule ht hex
  by_contra hgt; push Not at hgt
  have hpow := pow_le_pow_right₀ (one_lt_aducaRhoZero hp).le (by omega : 2 * (T₀ + 1) ≤ 2 * t)
  linarith [mul_le_mul_of_nonneg_left hpow (half_pos hsInf).le]

/-- Warmup-free cumulative step-size lower bound $A_K \ge C' K (s_\infty / 2)$ whenever
$s_\infty / 2 \le a_2$. -/
theorem sum_theta_a_ge_of_le_a_two {μ : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    (ha2 : aducaStepInf β γ ρ L hatL / 2 ≤ a 2) (K : ℕ) :
    aducaGrowthConst β γ ρ * (K : ℝ) * (aducaStepInf β γ ρ L hatL / 2) ≤
      ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j := by
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  have h0 := sum_a_ge_of_k2_bound hp hL hhatL hLseq hhatLseq ha0 hRule (T₀ := 0)
    (fun t ht hex ↦ by linarith [hex 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]) K
  simpa only [Nat.sub_zero] using le_trans h0 (sum_a_le_sum_theta_a hp hμ ha_pos K)

/-- Subset $I_1 \subseteq \{1, \dots, K\}$ of iterations with large step size $a_j \ge s_\infty / 2$
(`main.tex:1336`). -/
def goodIters (sInf : ℝ) (a : ℕ → ℝ) (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter fun j ↦ sInf / 2 ≤ a j

theorem goodIters_def (sInf : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    goodIters sInf a K = (Finset.Icc 1 K).filter fun j ↦ sInf / 2 ≤ a j := by rfl

/-- Product contraction bound `Eq. (5.7)` (`main.tex:1340`):
for $\mu > 0$ and $s_\infty / 2 < a_0$,
$\theta_K^{-1} \le \bigl(1 - \frac{(1 - \rho\beta)\mu(s_\infty / 2)}{1 + \mu(s_\infty /
2)}\bigr)^{|I_1|}$. -/
theorem inv_aducaTheta_le_pow_goodIters {μ : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 < μ)
    (hL : 0 < L) (hhatL : 0 < hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k)) (K : ℕ) :
    (aducaTheta ρ β μ a K)⁻¹ ≤
      (1 - (1 - ρ * β) * μ * (aducaStepInf β γ ρ L hatL / 2) /
        (1 + μ * (aducaStepInf β γ ρ L hatL / 2))) ^
        (goodIters (aducaStepInf β γ ρ L hatL) a K).card := by
  classical
  set sInf := aducaStepInf β γ ρ L hatL
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  set q := 1 - (1 - ρ * β) * μ * (sInf / 2) / (1 + μ * (sInf / 2))
  have hq_eq : q = aducaOmega ρ β μ (sInf / 2) :=
    (aducaOmega_eq_one_sub hμ.le (half_pos hsInf).le).symm
  have hq_pos : 0 < q := hq_eq ▸ aducaOmega_pos hp hμ.le (half_pos hsInf)
  have hq_le1 : q ≤ 1 := hq_eq ▸ aducaOmega_le_one hp hμ.le (half_pos hsInf)
  have homega_anti : ∀ j : ℕ, sInf / 2 ≤ a j → aducaOmega ρ β μ (a j) ≤ q := by
    intro j haj
    rw [aducaOmega_eq_one_sub hμ.le (ha_pos j).le, hq_eq,
      aducaOmega_eq_one_sub hμ.le (half_pos hsInf).le]
    have h1ρβ : 0 ≤ 1 - ρ * β := sub_nonneg.mpr hp.rho_mul_beta_lt_one.le
    have hfrac : μ * (sInf / 2) / (1 + μ * (sInf / 2)) ≤ μ * a j / (1 + μ * a j) := by
      rw [div_le_div_iff₀ (by positivity) (by have := ha_pos j; positivity)]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac h1ρβ
    linarith [show (1 - ρ * β) * (μ * (sInf / 2) / (1 + μ * (sInf / 2))) =
        (1 - ρ * β) * μ * (sInf / 2) / (1 + μ * (sInf / 2)) by ring,
      show (1 - ρ * β) * (μ * a j / (1 + μ * a j)) =
        (1 - ρ * β) * μ * a j / (1 + μ * a j) by ring]
  have hprod_range : ∀ n : ℕ,
      ∏ j ∈ Finset.range n, aducaOmega ρ β μ (a j) ≤
        q ^ ((Finset.range n).filter fun j ↦ sInf / 2 ≤ a j).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.range_add_one, Finset.filter_insert]
      have hω_nn := (aducaOmega_pos hp hμ.le (ha_pos n)).le
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, aducaOmega ρ β μ (a j) :=
        Finset.prod_nonneg fun j _ ↦ (aducaOmega_pos hp hμ.le (ha_pos j)).le
      split_ifs with hgood
      · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
        exact mul_le_mul ih (homega_anti n hgood) hω_nn (pow_nonneg hq_pos.le _)
      · simpa only [mul_one] using
          mul_le_mul ih (aducaOmega_le_one hp hμ.le (ha_pos n)) hω_nn (pow_nonneg hq_pos.le _)
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [goodIters_def]
  · let Gr := (Finset.range K).filter fun j ↦ sInf / 2 ≤ a j
    have hcard_le : (goodIters sInf a K).card ≤ Gr.card := by
      let Gm := (Finset.Icc 1 (K - 1)).filter fun j ↦ sInf / 2 ≤ a j
      have h0_not : 0 ∉ Gm := by simp [Gm]
      have hK_not : K ∉ Gm := by simp only [Gm, Finset.mem_filter, Finset.mem_Icc]; omega
      have hGr_eq : Gr = insert 0 Gm := by
        ext j
        simp only [Gr, Gm, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [ha0.le, hK]
        · constructor
          · rintro ⟨hjK, ha_j⟩
            exact Or.inr ⟨⟨hj, by omega⟩, ha_j⟩
          · rintro (rfl | ⟨⟨_, hjK⟩, ha_j⟩)
            · omega
            · exact ⟨by omega, ha_j⟩
      have hGi_sub : goodIters sInf a K ⊆ insert K Gm := by
        intro j hj
        rw [goodIters_def, Finset.mem_filter, Finset.mem_Icc] at hj
        rw [Finset.mem_insert]
        by_cases hjK : j = K
        · exact Or.inl hjK
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj.1.1, by omega⟩, hj.2⟩)
      calc (goodIters sInf a K).card
          ≤ (insert K Gm).card := Finset.card_le_card hGi_sub
        _ = Gm.card + 1 := Finset.card_insert_of_notMem hK_not
        _ = (insert 0 Gm).card := (Finset.card_insert_of_notMem h0_not).symm
        _ = Gr.card := by rw [hGr_eq]
    rw [inv_aducaTheta_eq_prod]
    exact le_trans (hprod_range K) (pow_le_pow_of_le_one hq_pos.le hq_le1 hcard_le)

/-- Pigeonhole contiguous-run lemma (`Eq. (5.8)`, `main.tex:1344-1347`):
if $1 \le K$ and $|I_1| < K$, there exists an excursion $\{k, \dots, k + t - 1\} \subseteq
\{1, \dots, K\}$ with $k \ge 2$ and $t \ge \lfloor K / (|I_1| + 1) \rfloor$ satisfying
$a_{k-1} \ge s_\infty / 2$, $a_j < s_\infty / 2$ on $[k, k + t - 1]$, and
$(s_\infty / 2) \rho_0^{2t} < a_{k-2}$; moreover, whenever $a_0 \le (s_\infty / 2)\rho_0^{2(T_0 +
1)}$ and $T_0 < t$, the anchor $k - 2$ lies in $\{1, \dots, K\}$ and therefore
$A_K \ge (s_\infty / 2)\rho_0^{2t}$ for any $\mu \ge 0$. -/
theorem exists_excursion_of_goodIters_lt {μ : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    {K : ℕ} (hK : 1 ≤ K)
    (hlt : (goodIters (aducaStepInf β γ ρ L hatL) a K).card < K) :
    ∃ k t : ℕ, 2 ≤ k ∧
      K / ((goodIters (aducaStepInf β γ ρ L hatL) a K).card + 1) ≤ t ∧
      1 ≤ t ∧ k + t - 1 ≤ K ∧
      aducaStepInf β γ ρ L hatL / 2 ≤ a (k - 1) ∧
      (∀ j ∈ Finset.Icc k (k + t - 1), a j < aducaStepInf β γ ρ L hatL / 2) ∧
      (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * t) < a (k - 2) ∧
      ∀ T₀ : ℕ,
        a 0 ≤ (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * (T₀ + 1)) →
        T₀ < t →
        (aducaStepInf β γ ρ L hatL / 2) * aducaRhoZero β γ ρ ^ (2 * t) ≤
          ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j := by
  classical
  set sInf := aducaStepInf β γ ρ L hatL
  set ρ₀ := aducaRhoZero β γ ρ
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  have ha1 := sInf_div_two_lt_a_one hp hL hhatL hLseq hhatLseq ha0 hRule
  set G := goodIters sInf a K with hG_def
  let B := (Finset.Icc 1 K).filter fun j ↦ ¬ (sInf / 2 ≤ a j)
  have hpart : G.card + B.card = K := by
    have hdisj : Disjoint G B := by
      rw [hG_def, goodIters_def]
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : G ∪ B = Finset.Icc 1 K := by
      rw [hG_def, goodIters_def]
      ext x; simp only [B, Finset.mem_union, Finset.mem_filter]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Nat.card_Icc] at hc
    omega
  have hB_pos : 0 < B.card := by omega
  let prevG (j : ℕ) : ℕ :=
    if hj : 1 ≤ j then
      ((Finset.Icc 1 j).filter fun i ↦ sInf / 2 ≤ a i).max'
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj⟩, ha1.le⟩⟩
    else 0
  have hprev_in_G : ∀ j ∈ B, prevG j ∈ G := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjIcc, _⟩
    rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, hjK⟩
    dsimp only [prevG]
    simp only [hj1, ↓reduceDIte]
    have hmem := Finset.max'_mem ((Finset.Icc 1 j).filter fun i ↦ sInf / 2 ≤ a i)
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩, ha1.le⟩⟩
    rcases Finset.mem_filter.mp hmem with ⟨hmIcc, hmGood⟩
    rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmj⟩
    rw [hG_def, goodIters_def]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans hmj hjK⟩, hmGood⟩
  have hfiber_sum : ∑ m ∈ G, (B.filter fun j ↦ prevG j = m).card = B.card :=
    Finset.card_eq_sum_card_fiberwise hprev_in_G |>.symm
  set q := K / (G.card + 1)
  have hex_m : ∃ m ∈ G, (B.filter fun j ↦ prevG j = m).Nonempty ∧
      q ≤ (B.filter fun j ↦ prevG j = m).card := by
    rcases q.eq_zero_or_pos with hq0 | hq_pos
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hB_pos
      exact ⟨prevG j₀, hprev_in_G j₀ hj₀, ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩, by omega⟩
    · by_contra hno
      push Not at hno
      have hub : ∀ m ∈ G, (B.filter fun j ↦ prevG j = m).card ≤ q - 1 := by
        intro m hm
        by_cases hne : (B.filter fun j ↦ prevG j = m).Nonempty
        · have := hno m hm hne; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
      have hsum_le : B.card ≤ G.card * (q - 1) := by
        rw [← hfiber_sum]
        exact le_trans (Finset.sum_le_sum hub) (by simp)
      have hdiv : (G.card + 1) * q ≤ K := Nat.mul_div_le K (G.card + 1)
      obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
      have hexp1 : G.card * (q - 1) = G.card * q' := by rw [hq']; simp
      have hexp2 : (G.card + 1) * q = G.card * q' + G.card + q' + 1 := by
        rw [hq', Nat.succ_eq_add_one]; ring
      omega
  obtain ⟨m, hmG, hFm_ne, hFm_card⟩ := hex_m
  let Fm := B.filter fun j ↦ prevG j = m
  let jMax := Fm.max' hFm_ne
  have hjMax_mem : jMax ∈ Fm := Finset.max'_mem Fm hFm_ne
  have hmG' : m ∈ (Finset.Icc 1 K).filter fun j ↦ sInf / 2 ≤ a j := by
    rwa [hG_def, goodIters_def] at hmG
  have hm_good : sInf / 2 ≤ a m := (Finset.mem_filter.mp hmG').2
  have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmG').1).1
  have hsub_Icc : Fm ⊆ Finset.Icc (m + 1) jMax := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjB, hjprev⟩
    rcases Finset.mem_filter.mp hjB with ⟨hjIcc, hjBad⟩
    rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, _⟩
    dsimp only [prevG] at hjprev
    simp only [hj1, ↓reduceDIte] at hjprev
    have hm_le_j : m ≤ j := by
      rw [← hjprev]
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1).2
    have hm_ne_j : m ≠ j := fun heq ↦ hjBad (heq ▸ hm_good)
    exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_max' Fm j hj⟩
  have hjMax_gt_m : m < jMax := (Finset.mem_Icc.mp (hsub_Icc hjMax_mem)).1
  have hjMax_leK : jMax ≤ K :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjMax_mem).1).1).2
  let t := jMax - m
  have ht_ge1 : 1 ≤ t := by omega
  have ht_ge_q : q ≤ t := by
    have hcard_Icc : (Finset.Icc (m + 1) jMax).card = t := by rw [Nat.card_Icc]; omega
    exact le_trans hFm_card (hcard_Icc ▸ Finset.card_le_card hsub_Icc)
  have hex_bad : ∀ j ∈ Finset.Icc (m + 1) (m + 1 + t - 1), a j < sInf / 2 := by
    intro j hj
    rw [show m + 1 + t - 1 = jMax by omega] at hj
    rcases Finset.mem_Icc.mp hj with ⟨hjm, hjjMax⟩
    rcases Finset.mem_filter.mp hjMax_mem with ⟨_, hjMax_prev⟩
    have hjMax1 : 1 ≤ jMax := by omega
    dsimp only [prevG] at hjMax_prev
    simp only [hjMax1, ↓reduceDIte] at hjMax_prev
    by_contra hge; push Not at hge
    have hj_in : j ∈ (Finset.Icc 1 jMax).filter fun i ↦ sInf / 2 ≤ a i :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjjMax⟩, hge⟩
    have hle_m : j ≤ m := by rw [← hjMax_prev]; exact Finset.le_max' _ j hj_in
    omega
  have hanch_lt := excursion_anchor_lt hp hL hhatL hLseq hhatLseq ha0 hRule
    (k := m + 1) (t := t) (by omega) ht_ge1 (by simpa using hm_good) hex_bad
  refine ⟨m + 1, t, by omega, ht_ge_q, ht_ge1, by omega, by simpa using hm_good,
    hex_bad, by simpa using hanch_lt, ?_⟩
  intro T₀ hcap hT0_lt
  have hm_ne1 : m ≠ 1 := by
    intro hm1; subst hm1
    have hpow_le : ρ₀ ^ (2 * (T₀ + 1)) ≤ ρ₀ ^ (2 * t) :=
      pow_le_pow_right₀ (one_lt_aducaRhoZero hp).le (by omega)
    have hlt0 : (sInf / 2) * ρ₀ ^ (2 * t) < a 0 := by simpa using hanch_lt
    linarith [mul_le_mul_of_nonneg_left hpow_le (half_pos hsInf).le]
  have hm_sub1_mem : m - 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsingle : aducaTheta ρ β μ a (m - 1) * a (m - 1) ≤
      ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (aducaTheta_pos hp hμ ha_pos j).le (ha_pos j).le) hm_sub1_mem
  have htheta_ge : a (m - 1) ≤ aducaTheta ρ β μ a (m - 1) * a (m - 1) :=
    le_mul_of_one_le_left (ha_pos (m - 1)).le (one_le_aducaTheta hp hμ ha_pos (m - 1))
  have hanch_le : (sInf / 2) * ρ₀ ^ (2 * t) ≤ a (m - 1) := by
    simpa only [show m + 1 - 2 = m - 1 by omega] using hanch_lt.le
  linarith

/-- Explicit $\mathcal{O}(1/\epsilon)$ iteration threshold
$T_0 + \lceil \frac{2 C_{\mathrm{gap}}}{C' s_\infty \epsilon} \rceil_+ + 1$ for monotone GMVIs
(`main.tex:1274, 1333`). -/
def aducaMonotoneIterBound (β γ ρ L hatL a₀ C_gap ε : ℝ) : ℕ :=
  aducaWarmupSteps β γ ρ L hatL a₀ +
    ⌈2 * C_gap / (aducaGrowthConst β γ ρ * aducaStepInf β γ ρ L hatL * ε)⌉₊ + 1

theorem aducaMonotoneIterBound_def (β γ ρ L hatL a₀ C_gap ε : ℝ) :
    aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε =
      aducaWarmupSteps β γ ρ L hatL a₀ +
        ⌈2 * C_gap / (aducaGrowthConst β γ ρ * aducaStepInf β γ ρ L hatL * ε)⌉₊ + 1 := by rfl

/-- Good-iteration threshold $N_{\mathrm{dist}} := \lceil \frac{2 + \mu s_\infty}{(1 -
\rho\beta)\mu(s_\infty / 2)} \log(\frac{\sqrt{C_{\mathrm{dist}}}}{\epsilon}) \rceil_+$ ensuring
$\theta_K^{-1} C_{\mathrm{dist}} \le \epsilon^2$ (`main.tex:1342`). -/
def aducaDistGoodBound (β γ ρ μ L hatL C_dist ε : ℝ) : ℕ :=
  let sInf := aducaStepInf β γ ρ L hatL
  ⌈((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) * Real.log (Real.sqrt C_dist / ε)⌉₊

theorem aducaDistGoodBound_def (β γ ρ μ L hatL C_dist ε : ℝ) :
    aducaDistGoodBound β γ ρ μ L hatL C_dist ε =
      let sInf := aducaStepInf β γ ρ L hatL
      ⌈((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) *
        Real.log (Real.sqrt C_dist / ε)⌉₊ := by rfl

/-- Contiguous-excursion length threshold $M_{\mathrm{gap}} := \max\{T_0 + 1, \lceil \frac{1}{2}
\log_{\rho_0}(\frac{2 C_{\mathrm{gap}}}{s_\infty \epsilon}) \rceil_+\}$ ensuring
$(s_\infty / 2)\rho_0^{2t} \ge C_{\mathrm{gap}} / \epsilon$ (`main.tex:1346-1348`). -/
def aducaExcursionGapBound (β γ ρ L hatL a₀ C_gap ε : ℝ) : ℕ :=
  max (aducaWarmupSteps β γ ρ L hatL a₀ + 1)
    ⌈Real.logb (aducaRhoZero β γ ρ) (2 * C_gap / (aducaStepInf β γ ρ L hatL * ε)) / 2⌉₊

theorem aducaExcursionGapBound_def (β γ ρ L hatL a₀ C_gap ε : ℝ) :
    aducaExcursionGapBound β γ ρ L hatL a₀ C_gap ε =
      max (aducaWarmupSteps β γ ρ L hatL a₀ + 1)
        ⌈Real.logb (aducaRhoZero β γ ρ)
          (2 * C_gap / (aducaStepInf β γ ρ L hatL * ε)) / 2⌉₊ := by rfl

/-- Strongly convex near-linear iteration threshold $K_{\mathrm{sc}} := N_{\mathrm{dist}} \cdot
M_{\mathrm{gap}}$ (Theorem 5.3, `main.tex:1274, 1348`), scaling as
$\mathcal{O}\bigl(\frac{L + \widehat{L}}{\mu} \log(\frac{\sqrt{C_{\mathrm{dist}}}}{\epsilon})
(\log(\frac{C_{\mathrm{gap}}}{s_\infty \epsilon}) + T_0)\bigr)$ via `aducaStepInf_ge_div_add`. -/
def aducaStrongConvexIterBound (β γ ρ μ L hatL a₀ C_gap C_dist ε : ℝ) : ℕ :=
  aducaDistGoodBound β γ ρ μ L hatL C_dist ε *
    aducaExcursionGapBound β γ ρ L hatL a₀ C_gap ε

theorem aducaStrongConvexIterBound_def (β γ ρ μ L hatL a₀ C_gap C_dist ε : ℝ) :
    aducaStrongConvexIterBound β γ ρ μ L hatL a₀ C_gap C_dist ε =
      aducaDistGoodBound β γ ρ μ L hatL C_dist ε *
        aducaExcursionGapBound β γ ρ L hatL a₀ C_gap ε := by rfl

/-- **Theorem 5.3** (`main.tex:1270-1349`):
given ergodic-gap and distance-contraction bounds $A_K \cdot \mathrm{gap}(u) \le C_{\mathrm{gap}}$
($u \in S$) and $\theta_K \cdot \mathrm{distSq} \le C_{\mathrm{dist}}$ at horizon $K$, for every
$\epsilon > 0$:
1. (**Monotone $\mathcal{O}(1/\epsilon)$ rate**, $\mu \ge 0$): if
   $K > T_0 + \lceil \frac{2 C_{\mathrm{gap}}}{C' s_\infty \epsilon} \rceil_+$ (i.e.
   `aducaMonotoneIterBound ... ≤ K`), then $\mathrm{gap}(u) \le \epsilon$ for all $u \in S$.
2. (**Strongly convex near-linear rate**, $\mu > 0$): if `aducaStrongConvexIterBound ... ≤ K`
   (or `min (aducaMonotoneIterBound ...) (aducaStrongConvexIterBound ...) ≤ K`), then either
   $\mathrm{gap}(u) \le \epsilon$ for all $u \in S$ or $\sqrt{\mathrm{distSq}} \le \epsilon$. -/
theorem global_complexity_from_bounds {U : Type*} {S : Set U} {gap : U → ℝ}
    {μ C_gap C_dist distSq ε : ℝ} {K : ℕ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L)
    (hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL)
    (ha0 : aducaStepInf β γ ρ L hatL / 2 < a 0)
    (hRule : ∀ k ≥ 1, a k = aducaGlobalStepRule β γ ρ (a (k - 1))
      (stepAt (a 0) a ((k : ℤ) - 2)) (Lseq k) (hatLseq k))
    (hCdist : 0 ≤ C_dist) (hε : 0 < ε)
    (hGapBound : ∀ u ∈ S,
      (∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j) * gap u ≤ C_gap)
    (hDistBound : aducaTheta ρ β μ a K * distSq ≤ C_dist) :
    (aducaMonotoneIterBound β γ ρ L hatL (a 0) C_gap ε ≤ K → ∀ u ∈ S, gap u ≤ ε) ∧
    (0 < μ →
      min (aducaMonotoneIterBound β γ ρ L hatL (a 0) C_gap ε)
        (aducaStrongConvexIterBound β γ ρ μ L hatL (a 0) C_gap C_dist ε) ≤ K →
      (∀ u ∈ S, gap u ≤ ε) ∨ Real.sqrt distSq ≤ ε) := by
  set sInf := aducaStepInf β γ ρ L hatL
  set ρ₀ := aducaRhoZero β γ ρ
  set c := aducaGrowthConst β γ ρ
  set T₀ := aducaWarmupSteps β γ ρ L hatL (a 0)
  set AK := ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ a j * a j
  have hsInf : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hc_pos : 0 < c := aducaGrowthConst_pos hp
  have ha_pos := step_pos_of_rule hp hL hhatL ha0 hRule
  have hcap0 := (a_zero_lt_warmup_pow hp hL hhatL ha0).le
  have hmono : aducaMonotoneIterBound β γ ρ L hatL (a 0) C_gap ε ≤ K → ∀ u ∈ S, gap u ≤ ε := by
    intro hK u hu
    change T₀ + ⌈2 * C_gap / (c * sInf * ε)⌉₊ + 1 ≤ K at hK
    have hAK_lb := sum_theta_a_ge_of_warmup hp hμ hL hhatL hLseq hhatLseq ha0 hRule hcap0 K
    have hsub_ceil : ⌈2 * C_gap / (c * sInf * ε)⌉₊ ≤ K - T₀ := by omega
    have hreal_ceil : 2 * C_gap / (c * sInf * ε) ≤ ((K - T₀ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hsub_ceil)
    have hsub_pos : 0 < ((K - T₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hAK_pos : 0 < AK := lt_of_lt_of_le (by positivity) hAK_lb
    have hCgap_le : C_gap / ε ≤ AK := by
      have hmul := mul_le_mul_of_nonneg_left hreal_ceil (show 0 ≤ c * (sInf / 2) by positivity)
      have hid : c * (sInf / 2) * (2 * C_gap / (c * sInf * ε)) = C_gap / ε := by
        field_simp [hc_pos.ne', hsInf.ne', hε.ne']
      linarith
    have hprod_le : AK * gap u ≤ AK * ε :=
      le_trans (hGapBound u hu) ((div_le_iff₀ hε).mp hCgap_le)
    exact le_of_mul_le_mul_left hprod_le hAK_pos
  refine ⟨hmono, fun hμ_pos hmin ↦ ?_⟩
  rcases le_or_gt (aducaMonotoneIterBound β γ ρ L hatL (a 0) C_gap ε) K with hK_m | hK_gt
  · exact Or.inl (hmono hK_m)
  have hK_sc : aducaStrongConvexIterBound β γ ρ μ L hatL (a 0) C_gap C_dist ε ≤ K := by
    rcases min_choice (aducaMonotoneIterBound β γ ρ L hatL (a 0) C_gap ε)
        (aducaStrongConvexIterBound β γ ρ μ L hatL (a 0) C_gap C_dist ε) with h1 | h2
    · rw [h1] at hmin; omega
    · rwa [h2] at hmin
  set N_dist := aducaDistGoodBound β γ ρ μ L hatL C_dist ε
  set M_gap := aducaExcursionGapBound β γ ρ L hatL (a 0) C_gap ε
  set m := (goodIters sInf a K).card
  by_cases hm_ge : N_dist ≤ m
  · right
    by_cases hd_pos : 0 < distSq
    · have hθ_pos := aducaTheta_pos hp hμ ha_pos K
      have hθ_ge1 := one_le_aducaTheta hp hμ ha_pos K
      have hCd_pos : 0 < C_dist := lt_of_lt_of_le (mul_pos hθ_pos hd_pos) hDistBound
      by_cases hCd_le : C_dist ≤ ε ^ 2
      · have hd_le : distSq ≤ ε ^ 2 := by nlinarith
        simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hd_le
      · push Not at hCd_le
        set δ := (1 - ρ * β) * μ * (sInf / 2) / (1 + μ * (sInf / 2))
        have h1ρβ : 0 < 1 - ρ * β := sub_pos.mpr hp.rho_mul_beta_lt_one
        have hδ_pos : 0 < δ := by positivity
        have hq_nn : 0 ≤ 1 - δ := by
          rw [← aducaOmega_eq_one_sub hμ (half_pos hsInf).le]
          exact (aducaOmega_pos hp hμ (half_pos hsInf)).le
        have hinv_le := inv_aducaTheta_le_pow_goodIters hp hμ_pos hL hhatL ha0 hRule K
        have hexp_le : (1 - δ) ^ m ≤ Real.exp (-(m : ℝ) * δ) := by
          have h1 : (1 - δ) ^ m ≤ (Real.exp (-δ)) ^ m :=
            pow_le_pow_left₀ hq_nn (by linarith [Real.add_one_le_exp (-δ)]) m
          rwa [← Real.exp_nat_mul, show (m : ℝ) * (-δ) = -(m : ℝ) * δ by ring] at h1
        have hm_real : ((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) *
            Real.log (Real.sqrt C_dist / ε) ≤ (m : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm_ge)
        have hcancel : ((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) * δ = 2 := by
          dsimp only [δ]
          field_simp [h1ρβ.ne', hμ_pos.ne', hsInf.ne', (by positivity : 1 + μ * (sInf / 2) ≠ 0)]
        have hmδ : Real.log (C_dist / ε ^ 2) ≤ (m : ℝ) * δ := by
          have hmul := mul_le_mul_of_nonneg_right hm_real hδ_pos.le
          have hlog_sq : Real.log (C_dist / ε ^ 2) = 2 * Real.log (Real.sqrt C_dist / ε) := by
            conv_lhs => rw [← Real.sq_sqrt hCd_pos.le, ← div_pow, Real.log_pow, Nat.cast_ofNat]
          calc Real.log (C_dist / ε ^ 2)
              = 2 * Real.log (Real.sqrt C_dist / ε) := hlog_sq
            _ = (((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) * δ) *
                  Real.log (Real.sqrt C_dist / ε) := by rw [hcancel]
            _ = ((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) *
                  Real.log (Real.sqrt C_dist / ε) * δ := by ring
            _ ≤ (m : ℝ) * δ := hmul
        have hneg_log : -Real.log (C_dist / ε ^ 2) = Real.log (ε ^ 2 / C_dist) := by
          rw [← Real.log_inv, inv_div]
        have hinv_eps : (aducaTheta ρ β μ a K)⁻¹ ≤ ε ^ 2 / C_dist := by
          calc (aducaTheta ρ β μ a K)⁻¹
              ≤ Real.exp (-(m : ℝ) * δ) := le_trans hinv_le hexp_le
            _ ≤ Real.exp (Real.log (ε ^ 2 / C_dist)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = ε ^ 2 / C_dist := Real.exp_log (div_pos (sq_pos_of_pos hε) hCd_pos)
        have hd_le : distSq ≤ ε ^ 2 := by
          have h1 : distSq = (aducaTheta ρ β μ a K * distSq) * (aducaTheta ρ β μ a K)⁻¹ := by
            field_simp [hθ_pos.ne']
          rw [h1]
          calc (aducaTheta ρ β μ a K * distSq) * (aducaTheta ρ β μ a K)⁻¹
              ≤ C_dist * (ε ^ 2 / C_dist) :=
                mul_le_mul hDistBound hinv_eps (inv_nonneg.mpr hθ_pos.le) hCdist
            _ = ε ^ 2 := mul_div_cancel₀ _ hCd_pos.ne'
        simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hd_le
    · push Not at hd_pos
      rw [Real.sqrt_eq_zero_of_nonpos hd_pos]
      exact hε.le
  · left
    push Not at hm_ge
    have hM_ge_T0 : T₀ + 1 ≤ M_gap := le_max_left _ _
    have hN_ge : m + 1 ≤ N_dist := by omega
    have hmul_le_K : (m + 1) * M_gap ≤ K :=
      le_trans (Nat.mul_le_mul_right M_gap hN_ge) hK_sc
    have hK_ge1 : 1 ≤ K := by
      have : 1 ≤ (m + 1) * M_gap := Nat.mul_pos (by omega) (by omega)
      omega
    have hm_lt_K : m < K := by
      have : m + 1 ≤ (m + 1) * M_gap := Nat.le_mul_of_pos_right (m + 1) (by omega)
      omega
    obtain ⟨k, t, _, ht_div, _, _, _, _, _, hAK_ex⟩ :=
      exists_excursion_of_goodIters_lt hp hμ hL hhatL hLseq hhatLseq ha0 hRule hK_ge1 hm_lt_K
    have hM_le_t : M_gap ≤ t :=
      le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])) ht_div
    have hAK_ge_pow : (sInf / 2) * ρ₀ ^ (2 * t) ≤ AK :=
      hAK_ex T₀ hcap0 (by omega)
    have hρ0_gt1 := one_lt_aducaRhoZero hp
    have hAK_pos : 0 < AK :=
      lt_of_lt_of_le (mul_pos (half_pos hsInf) (pow_pos (aducaRhoZero_pos hp) _)) hAK_ge_pow
    have hCgap_le : C_gap / ε ≤ (sInf / 2) * ρ₀ ^ (2 * t) := by
      by_cases hrat : 2 * C_gap / (sInf * ε) ≤ 1
      · have hpow1 : 1 ≤ ρ₀ ^ (2 * t) := one_le_pow₀ hρ0_gt1.le
        have h1 : C_gap / ε ≤ sInf / 2 := by
          have := (div_le_one (mul_pos hsInf hε)).mp hrat
          rw [div_le_iff₀ hε]; linarith
        nlinarith [half_pos hsInf]
      · push Not at hrat
        have hceil_le : ⌈Real.logb ρ₀ (2 * C_gap / (sInf * ε)) / 2⌉₊ ≤ t :=
          le_trans (le_max_right _ _) hM_le_t
        have hlog_le : Real.logb ρ₀ (2 * C_gap / (sInf * ε)) ≤ ((2 * t : ℕ) : ℝ) := by
          have h := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil_le)
          rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hrpow := (Real.logb_le_iff_le_rpow hρ0_gt1 (lt_trans zero_lt_one hrat)).mp hlog_le
        rw [Real.rpow_natCast] at hrpow
        have hmul := mul_le_mul_of_nonneg_left hrpow (half_pos hsInf).le
        have hid : (sInf / 2) * (2 * C_gap / (sInf * ε)) = C_gap / ε := by
          field_simp [hsInf.ne', hε.ne']
        linarith
    intro u hu
    have hprod_le : AK * gap u ≤ AK * ε :=
      le_trans (hGapBound u hu) ((div_le_iff₀ hε).mp (le_trans hCgap_le hAK_ge_pow))
    exact le_of_mul_le_mul_left hprod_le hAK_pos

end SequenceGrowth

end Papers.arxiv_2603_29128


end

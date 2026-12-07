module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On the exact decoding
   error probability exponent of the random coding on BSC", arXiv:2605.19991 (v1),
   https://arxiv.org/abs/2605.19991. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19991.Defs
import Papers.arxiv_2605_19991.Analytic

/-!
# Source Discrepancy Counterexamples for Random Coding on the BSC

This module proves explicit, machine-checked counterexamples on canonical definitions from
`Papers.arxiv_2605_19991.Defs` for the four source discrepancies in `arXiv:2605.19991v1`,
using only standard Lean axioms:

1. `errata_branch1_sign_counterexample`: at $p = 1/4$ and $R = 0$, the literal first branch of
   Eq. (9) (`RandomCod5e.tex:145`, `paperRawExponentFormula`) is strictly negative, whereas the
   true random coding exponent $E_r(1/4, 0)$ (`randomCodingExponent`) is strictly positive.
2. `errata_theorem2_M3_counterexample` and `errata_theorem2_z_one_counterexample`: at $n = 10$,
   $M = 3$, and $z = 2^{20}$, the deviation probability in Theorem 2 (Eq. (14),
   `RandomCod5e.tex:252`) exceeds $(n + 1)^{-M} = 11^{-3} = 1/1331$; and at $z = 1$ the
   non-strict inequality holds with probability $1 > (n + 1)^{-M}$ for every $n \geq 1$,
   $M \geq 1$.
3. `errata_critical_rate_order_counterexample`: at $p = 1/100$, the traditional critical rate
   satisfies $R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$ (opposite to Eq. (6),
   `RandomCod5e.tex:116`), and at $R = C(p)$ the rate parameter satisfies
   $\delta_{C(p)} < r_0(p, C(p))$ (opposite to Eq. (33), `RandomCod5e.tex:479`).
4. `errata_max_error_collision_lower_bound`, `errata_max_vs_avg_exponent_gap`, and
   `errata_max_error_not_tendsto_randomCodingExponent`: for $M \geq 2$ and all $n$, non-injective
   codebooks force `expectedMaxMlErrProb` to be at least the birthday collision probability
   $1 - \prod_{k=0}^{M-1} (1 - k \cdot 2^{-n})$, so at $p = 1/100$ and $R = 2/5 \in (0, C(p))$
   we have `expectedMaxMlErrProb n (codebookSizeOfRate R n) p → 1`, refuting the positive random
   coding exponent $E_r(p, R) > 0$ for `expectedMaxMlErrProb`.
-/

public section

namespace Papers.arxiv_2605_19991

open Finset Real

/-! ### Erratum 1: First-Branch Sign in Eq. (9) -/

/-- Counterexample to the literal sign of the first branch of the piecewise exponent formula:
at $p = 1/4$ and $R = 0 \leq R_{\mathrm{crit}}(1/4)$, `paperRawExponentFormula (1 / 4) 0 < 0`
while `0 < randomCodingExponent (1 / 4) 0`. -/
theorem errata_branch1_sign_counterexample :
    let p : ℝ := 1 / 4
    let R : ℝ := 0
    0 ≤ R ∧ R ≤ rCrit p ∧ paperRawExponentFormula p R < 0 ∧ 0 < randomCodingExponent p R := by
  dsimp only
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hp1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hrcr_pos : 0 < rCr (1 / 4) := rCr_pos hp0 hp1
  have hrcr_lt : rCr (1 / 4) < rCrit (1 / 4) := rCr_lt_rCrit hp0 hp1
  have hR_le_rCrit : (0 : ℝ) ≤ rCrit (1 / 4) := by linarith
  have hcap_pos : 0 < bscCapacity (1 / 4) := bscCapacity_pos (by norm_num)
  have hEr_pos : 0 < randomCodingExponent (1 / 4) 0 :=
    randomCodingExponent_pos hp0 hp1 le_rfl hcap_pos
  have hr0_eq : rZero (1 / 4) 0 = 1 / 2 := by
    rw [rZero_def, zero_div, add_zero]
  have hraw_eq : paperRawExponentFormula (1 / 4) 0 = Real.log (2 * Real.sqrt (3 / 16)) := by
    rw [paperRawExponentFormula_def, ite_eq_left hR_le_rCrit, hr0_eq, one_div, binEntropy_two_inv]
    have hprod : (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 16 := by norm_num
    have hsqrt_pos : 0 < Real.sqrt (3 / 16) := Real.sqrt_pos.mpr (by norm_num)
    rw [hprod, Real.log_mul (by norm_num) hsqrt_pos.ne']
    ring
  have harg_pos : 0 < 2 * Real.sqrt (3 / 16) := by positivity
  have harg_lt_one : 2 * Real.sqrt (3 / 16) < 1 := by
    by_contra hge
    push Not at hge
    have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (3 / 16)) ^ 2 :=
      pow_le_pow_left₀ zero_le_one hge 2
    have hsq_val : (2 * Real.sqrt (3 / 16)) ^ 2 = 3 / 4 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hraw_neg : paperRawExponentFormula (1 / 4) 0 < 0 := by
    rw [hraw_eq]
    exact Real.log_neg harg_pos harg_lt_one
  exact ⟨le_rfl, hR_le_rCrit, hraw_neg, hEr_pos⟩

/-! ### Erratum 2: Multi-Codeword Concentration Tail and $z = 1$ Degeneracy -/

private lemma boolWeight_all_true_ten : boolWeight (fun _ : Fin 10 ↦ true) = 10 := by
  rw [boolWeight_def, hammingDist]
  decide

private lemma log_eleven_lt_twelve_fifths : Real.log 11 < 12 / 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum_le := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 5) 9
  have hnum : (11 : ℝ) < ∑ i ∈ Finset.range 9, (12 / 5 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma sqrt_ten_mul_log_eleven_lt : Real.sqrt (10 * Real.log 11) < 49 / 10 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have hlog := log_eleven_lt_twelve_fifths
  linarith

private lemma mem_bad_of_first_eq_all_true {z : ℝ} (hz : z = (2 : ℝ) ^ (20 : ℕ))
    (c : Fin 3 → Fin 10 → Bool) (hc0 : c 0 = fun _ ↦ true) :
    Real.sqrt ((10 : ℝ) * Real.log ((10 : ℝ) + 1)) * |Real.log z| ≤
      |Real.log (randomWeightSum z c / ((3 : ℝ) * z ^ ((10 : ℝ) / 2)))| := by
  have hz_pos : 0 < z := by rw [hz]; positivity
  have hz_gt_one : 1 < z := by rw [hz]; exact one_lt_pow₀ (by norm_num) (by norm_num)
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz_gt_one
  have habs_logz : |Real.log z| = 20 * Real.log 2 := by
    rw [abs_of_pos hlogz_pos, hz, Real.log_pow]
    norm_num
  have hw0 : boolWeight (c 0) = 10 := by
    rw [hc0]
    exact boolWeight_all_true_ten
  have hsum_gt : z ^ (10 : ℕ) < randomWeightSum z c := by
    rw [randomWeightSum_def, Fin.sum_univ_three, hw0]
    have h1_pos : 0 < z ^ boolWeight (c 1) := pow_pos hz_pos _
    have h2_pos : 0 < z ^ boolWeight (c 2) := pow_pos hz_pos _
    linarith
  have hz_half : z ^ ((10 : ℝ) / 2) = z ^ (5 : ℕ) := by
    rw [show (10 : ℝ) / 2 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden_pos : 0 < (3 : ℝ) * z ^ (5 : ℕ) := by positivity
  have hquot_gt :
      (2 : ℝ) ^ (98 : ℕ) < randomWeightSum z c / ((3 : ℝ) * z ^ ((10 : ℝ) / 2)) := by
    rw [hz_half, lt_div_iff₀ hden_pos]
    have hpow_le : (2 : ℝ) ^ (98 : ℕ) * ((3 : ℝ) * z ^ (5 : ℕ)) ≤ z ^ (10 : ℕ) := by
      have hz10 : z ^ (10 : ℕ) = z ^ (5 : ℕ) * z ^ (5 : ℕ) := by
        rw [← pow_add]
      have hz5 : z ^ (5 : ℕ) = (2 : ℝ) ^ (100 : ℕ) := by
        rw [hz, ← pow_mul]
      have h2_100 : (2 : ℝ) ^ (100 : ℕ) = (2 : ℝ) ^ (98 : ℕ) * 4 := by
        rw [show (100 : ℕ) = 98 + 2 by norm_num, pow_add]
        norm_num
      have hz5_pos : 0 ≤ z ^ (5 : ℕ) := by positivity
      calc
        (2 : ℝ) ^ (98 : ℕ) * ((3 : ℝ) * z ^ (5 : ℕ))
          = ((2 : ℝ) ^ (98 : ℕ) * 3) * z ^ (5 : ℕ) := by ring
        _ ≤ ((2 : ℝ) ^ (98 : ℕ) * 4) * z ^ (5 : ℕ) := by gcongr; norm_num
        _ = z ^ (5 : ℕ) * z ^ (5 : ℕ) := by rw [← h2_100, ← hz5]
        _ = z ^ (10 : ℕ) := hz10.symm
    linarith
  have h98_gt_one : (1 : ℝ) < (2 : ℝ) ^ (98 : ℕ) :=
    one_lt_pow₀ (by norm_num) (by norm_num)
  have hquot_gt_one : 1 < randomWeightSum z c / ((3 : ℝ) * z ^ ((10 : ℝ) / 2)) :=
    lt_trans h98_gt_one hquot_gt
  have hlog_quot_pos : 0 < Real.log (randomWeightSum z c / ((3 : ℝ) * z ^ ((10 : ℝ) / 2))) :=
    Real.log_pos hquot_gt_one
  have hlog_quot_gt : 98 * Real.log 2 <
      |Real.log (randomWeightSum z c / ((3 : ℝ) * z ^ ((10 : ℝ) / 2)))| := by
    rw [abs_of_pos hlog_quot_pos]
    have hlog_mono := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (98 : ℕ)) hquot_gt
    rw [Real.log_pow] at hlog_mono
    simpa using hlog_mono
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hten1 : (10 : ℝ) + 1 = 11 := by norm_num
  have hsqrt_lt : Real.sqrt ((10 : ℝ) * Real.log ((10 : ℝ) + 1)) < 49 / 10 := by
    rw [hten1]
    exact sqrt_ten_mul_log_eleven_lt
  have hprod_lt :
      Real.sqrt ((10 : ℝ) * Real.log ((10 : ℝ) + 1)) * |Real.log z| < 98 * Real.log 2 := by
    rw [habs_logz]
    calc
      Real.sqrt ((10 : ℝ) * Real.log ((10 : ℝ) + 1)) * (20 * Real.log 2) <
          (49 / 10) * (20 * Real.log 2) :=
        mul_lt_mul_of_pos_right hsqrt_lt (by positivity)
      _ = 98 * Real.log 2 := by ring
  exact le_trans hprod_lt.le hlog_quot_gt.le

private lemma card_filter_ge_of_forall_true {n M : ℕ} (hM : 1 ≤ M)
    (P : (Fin M → Fin n → Bool) → Prop) [DecidablePred P]
    (hP : ∀ c : Fin M → Fin n → Bool, c ⟨0, hM⟩ = (fun _ ↦ true) → P c) :
    ((2 : ℝ) ^ (n * (M - 1))) ≤
      ((Finset.univ.filter P).card : ℝ) := by
  let f : (Fin (M - 1) → Fin n → Bool) → (Fin M → Fin n → Bool) :=
    fun y j ↦ if hj : j.1 = 0 then (fun _ ↦ true) else y ⟨j.1 - 1, by omega⟩
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (M - 1) → Fin n → Bool))
      (Finset.univ.filter P) := by
    intro y _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hP (f y) ?_⟩
    ext i
    simp [f]
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (M - 1) → Fin n → Bool)) := by
    intro y₁ _ y₂ _ heq
    ext j i
    have hj : (⟨j.1 + 1, by omega⟩ : Fin M).1 ≠ 0 := by simp
    have hval := congrFun (congrFun heq ⟨j.1 + 1, by omega⟩) i
    simpa [f, hj] using hval
  have hcard_nat : (Finset.univ : Finset (Fin (M - 1) → Fin n → Bool)).card ≤
      (Finset.univ.filter P).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have huniv_card : ((Finset.univ : Finset (Fin (M - 1) → Fin n → Bool)).card : ℝ) =
      (2 : ℝ) ^ (n * (M - 1)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm n (M - 1),
      Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ (n * (M - 1)) =
        ((Finset.univ : Finset (Fin (M - 1) → Fin n → Bool)).card : ℝ) := huniv_card.symm
    _ ≤ ((Finset.univ.filter P).card : ℝ) := by exact_mod_cast hcard_nat

/-- Counterexample to the $(n + 1)^{-M}$ tail bound in Theorem 2 (Eq. (14)) for `randomWeightSum`:
at $n = 10$, $M = 3$, and $z = 2^{20}$, the deviation probability is at least
$2^{-10} = 1/1024 > 1/1331 = (10 + 1)^{-3}$ (the $2^{-n}$ single-codeword probability is
independent of $M$). -/
theorem errata_theorem2_M3_counterexample :
    let n : ℕ := 10
    let M : ℕ := 3
    let z : ℝ := (2 : ℝ) ^ (20 : ℕ)
    0 < z ∧ 10 ≤ n ∧
      ((n : ℝ) + 1)⁻¹ ^ M <
        ((2 : ℝ) ^ (n * M))⁻¹ *
          ((Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
            Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z| ≤
              |Real.log (randomWeightSum z c / ((M : ℝ) * z ^ ((n : ℝ) / 2)))|).card : ℝ) := by
  dsimp only
  refine ⟨by positivity, le_rfl, ?_⟩
  have hcard_real : ((2 : ℝ) ^ (10 * (3 - 1))) ≤
      ((Finset.univ.filter fun c : Fin 3 → Fin 10 → Bool ↦
        Real.sqrt ((10 : ℝ) * Real.log ((10 : ℝ) + 1)) * |Real.log ((2 : ℝ) ^ (20 : ℕ))| ≤
          |Real.log (randomWeightSum ((2 : ℝ) ^ (20 : ℕ)) c /
            ((3 : ℝ) * ((2 : ℝ) ^ (20 : ℕ)) ^ ((10 : ℝ) / 2)))|).card : ℝ) :=
    card_filter_ge_of_forall_true (n := 10) (M := 3) (by norm_num) _ fun c hc0 ↦
      mem_bad_of_first_eq_all_true rfl c hc0
  have hpow30_pos : (0 : ℝ) < (2 : ℝ) ^ (10 * 3) := by positivity
  have hpow10_pos : (0 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by positivity
  have hpow_alg : ((2 : ℝ) ^ (10 * 3))⁻¹ * (2 : ℝ) ^ (10 * (3 - 1)) = (1 / 1024 : ℝ) := by
    have hsplit : (2 : ℝ) ^ (10 * 3) = (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (10 * (3 - 1)) := by
      rw [show 10 * 3 = 10 + 10 * (3 - 1) by norm_num, pow_add]
    have h20_pos : (0 : ℝ) < (2 : ℝ) ^ (10 * (3 - 1)) := by positivity
    rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ h20_pos.ne', mul_one]
    norm_num
  have hprob_ge : (1 / 1024 : ℝ) ≤
      ((2 : ℝ) ^ (10 * 3))⁻¹ *
        ((Finset.univ.filter fun c : Fin 3 → Fin 10 → Bool ↦
          Real.sqrt ((10 : ℝ) * Real.log ((10 : ℝ) + 1)) * |Real.log ((2 : ℝ) ^ (20 : ℕ))| ≤
            |Real.log (randomWeightSum ((2 : ℝ) ^ (20 : ℕ)) c /
              ((3 : ℝ) * ((2 : ℝ) ^ (20 : ℕ)) ^ ((10 : ℝ) / 2)))|).card : ℝ) := by
    rw [← hpow_alg]
    exact mul_le_mul_of_nonneg_left hcard_real (inv_nonneg.mpr hpow30_pos.le)
  have htarget_lt : (((10 : ℝ) + 1)⁻¹) ^ 3 < 1 / 1024 := by norm_num
  exact lt_of_lt_of_le htarget_lt hprob_ge

/-- Counterexample showing why the concentration bound requires $z \neq 1$: at $z = 1$,
$S(1, M, n) = M$ deterministically and $\ln 1 = 0$, so the non-strict inequality $0 \leq 0$
holds with probability $1 > (n + 1)^{-M}$ for every $n \geq 1$ and $M \geq 1$. -/
theorem errata_theorem2_z_one_counterexample {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    let z : ℝ := 1
    0 < z ∧
      ((n : ℝ) + 1)⁻¹ ^ M <
        ((2 : ℝ) ^ (n * M))⁻¹ *
          ((Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
            Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z| ≤
              |Real.log (randomWeightSum z c / ((M : ℝ) * z ^ ((n : ℝ) / 2)))|).card : ℝ) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hfilt : (Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
      Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log 1| ≤
        |Real.log (randomWeightSum 1 c / ((M : ℝ) * (1 : ℝ) ^ ((n : ℝ) / 2)))|) =
      Finset.univ := by
    ext c
    simp [randomWeightSum_def, hM_pos.ne']
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n * M) := by positivity
  rw [inv_mul_cancel₀ hpow_pos.ne']
  have hn_lt : ((n : ℝ) + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  exact pow_lt_one₀ (by positivity) hn_lt (by omega)

/-! ### Erratum 3: Critical-Rate and Threshold Ordering -/

/-- Counterexample to the reversed critical-rate and threshold inequalities: at $p = 1/100$,
$R_{\mathrm{cr}}(p) < R_{\mathrm{crit}}(p)$ and $\delta_{C(p)} < r_0(p, C(p))$. -/
theorem errata_critical_rate_order_counterexample :
    let p : ℝ := 1 / 100
    0 < p ∧ p < 1 / 2 ∧ rCr p < rCrit p ∧
      deltaOfRate p (bscCapacity p) < rZero p (bscCapacity p) := by
  dsimp only
  have hp0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hp1 : (1 / 100 : ℝ) < 1 / 2 := by norm_num
  have hrcr : rCr (1 / 100) < rCrit (1 / 100) := rCr_lt_rCrit hp0 hp1
  have hcap_le : bscCapacity (1 / 100) ≤ Real.log 2 := by
    rw [bscCapacity_def]
    have hbin_nn : 0 ≤ binEntropy (1 / 100) := Real.binEntropy_nonneg (by norm_num) (by norm_num)
    linarith
  have hlog99_pos : 0 < Real.log 99 := Real.log_pos (by norm_num)
  have hlog_ratio : Real.log 2 / Real.log 99 < 49 / 100 := by
    rw [div_lt_iff₀ hlog99_pos]
    have hpow : (2 : ℝ) ^ (100 : ℕ) < (99 : ℝ) ^ (49 : ℕ) := by norm_num
    have hlog_pow := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ)) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  have hlog_denom : Real.log ((1 / 100 : ℝ) / (1 - 1 / 100)) = -Real.log 99 := by
    have harg : (1 / 100 : ℝ) / (1 - 1 / 100) = (99 : ℝ)⁻¹ := by norm_num
    rw [harg, Real.log_inv]
  have hr0_gt : 1 / 100 < rZero (1 / 100) (bscCapacity (1 / 100)) := by
    rw [rZero_def, hlog_denom, div_neg]
    have hdiv_le : bscCapacity (1 / 100) / Real.log 99 ≤ Real.log 2 / Real.log 99 :=
      div_le_div_of_nonneg_right hcap_le hlog99_pos.le
    linarith
  have hdelta_eq : deltaOfRate (1 / 100) (bscCapacity (1 / 100)) = 1 / 100 :=
    deltaOfRate_capacity hp0.le hp1.le
  rw [hdelta_eq]
  exact ⟨hp0, hp1, hrcr, hr0_gt⟩

/-! ### Erratum 4: Maximal vs. Average ML Error Probability -/

private lemma maxCodeMlErrProb_eq_one_of_not_injective {n M : ℕ} (hM : 0 < M) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin M → Fin n → Bool) (hnot : ¬ Function.Injective c) :
    maxCodeMlErrProb n M p hp0 hp1 c = 1 := by
  let W := InformationTheory.dmcExtend n (bscChannel p hp0 hp1)
  let m₀ : Fin M := ⟨0, hM⟩
  have hcol : ∃ m k : Fin M, k ≠ m ∧ c k = c m := by
    obtain ⟨m, k, hmk, hne⟩ := Function.not_injective_iff.mp hnot
    exact ⟨m, k, hne.symm, hmk.symm⟩
  rcases hcol with ⟨m, k, hkm, hckm⟩
  have hml : InformationTheory.mlErrProb W c m = 1 :=
    InformationTheory.mlErrProb_eq_one_of_exists_ne_eq W c m ⟨k, hkm, hckm⟩
  rw [maxCodeMlErrProb_def]
  apply le_antisymm
  · refine csSup_le ⟨InformationTheory.mlErrProb W c m₀, ⟨m₀, rfl⟩⟩ ?_
    rintro _ ⟨j, rfl⟩
    exact InformationTheory.mlErrProb_le_one W c j
  · exact le_csSup ((Set.finite_range _).bddAbove) ⟨m, hml⟩

private lemma maxCodeMlErrProb_nonneg (n M : ℕ) (hM : 0 < M) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → Fin n → Bool) :
    0 ≤ maxCodeMlErrProb n M p hp0 hp1 c := by
  let W := InformationTheory.dmcExtend n (bscChannel p hp0 hp1)
  let m₀ : Fin M := ⟨0, hM⟩
  rw [maxCodeMlErrProb_def]
  exact le_trans (InformationTheory.mlErrProb_nonneg W c m₀)
    (le_csSup ((Set.finite_range _).bddAbove) ⟨m₀, rfl⟩)

private lemma maxCodeMlErrProb_le_one (n M : ℕ) (hM : 0 < M) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → Fin n → Bool) :
    maxCodeMlErrProb n M p hp0 hp1 c ≤ 1 := by
  let W := InformationTheory.dmcExtend n (bscChannel p hp0 hp1)
  let m₀ : Fin M := ⟨0, hM⟩
  rw [maxCodeMlErrProb_def]
  refine csSup_le ⟨InformationTheory.mlErrProb W c m₀, ⟨m₀, rfl⟩⟩ ?_
  rintro _ ⟨m, rfl⟩
  exact InformationTheory.mlErrProb_le_one W c m

private lemma descFactorial_cast_real (N : ℕ) :
    ∀ M : ℕ, ((Nat.descFactorial N M : ℕ) : ℝ) = ∏ k ∈ Finset.range M, ((N : ℝ) - (k : ℝ)) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul]
    by_cases hle : M ≤ N
    · rw [Nat.cast_sub hle, ih]
      ring
    · push Not at hle
      have hzero : Nat.descFactorial N M = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hle
      have hzero_real : ((Nat.descFactorial N M : ℕ) : ℝ) = 0 := by exact_mod_cast hzero
      rw [hzero_real] at ih
      rw [hzero_real, mul_zero, ← ih, zero_mul]

private lemma card_injective_codebooks (n M : ℕ) :
    ((Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ Function.Injective c).card : ℝ) ≤
      ((2 : ℝ) ^ n) ^ M *
        Real.exp (-((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)) := by
  classical
  let Inj := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ Function.Injective c
  have hcard_nat : Inj.card = (2 ^ n).descFactorial M := by
    have h1 : Fintype.card Inj = Fintype.card (Fin M ↪ (Fin n → Bool)) := by
      have hsub : (Inj : Set (Fin M → Fin n → Bool)) ≃ (Fin M ↪ (Fin n → Bool)) :=
        { toFun := fun ⟨c, hc⟩ ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩
          invFun := fun f ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact Fintype.card_congr hsub
    rw [Fintype.card_coe] at h1
    rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
  have hdesc := descFactorial_cast_real (2 ^ n) M
  rw [Nat.cast_pow, Nat.cast_ofNat] at hdesc
  rw [hcard_nat, hdesc]
  by_cases hM_le : M ≤ 2 ^ n
  · have hterm_le : ∀ k ∈ Finset.range M,
        (2 : ℝ) ^ n - (k : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (-((k : ℝ) / (2 : ℝ) ^ n)) := by
      intro k hk
      have hk_lt : k < M := Finset.mem_range.mp hk
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hexp := Real.add_one_le_exp (-((k : ℝ) / (2 : ℝ) ^ n))
      have h1sub : 1 - (k : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-((k : ℝ) / (2 : ℝ) ^ n)) := by
        linarith
      calc
        (2 : ℝ) ^ n - (k : ℝ) = (2 : ℝ) ^ n * (1 - (k : ℝ) / (2 : ℝ) ^ n) := by
          field_simp [hpow_pos.ne']
        _ ≤ (2 : ℝ) ^ n * Real.exp (-((k : ℝ) / (2 : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_left h1sub hpow_pos.le
    have hprod_le : ∏ k ∈ Finset.range M, ((2 : ℝ) ^ n - (k : ℝ)) ≤
        ∏ k ∈ Finset.range M, ((2 : ℝ) ^ n * Real.exp (-((k : ℝ) / (2 : ℝ) ^ n))) := by
      clear hdesc hcard_nat Inj
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hM_lt : M < M + 1 := Nat.lt_succ_self M
        have h1 : 0 ≤ (2 : ℝ) ^ n - (M : ℝ) := by
          have hle_real : (M : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast le_of_lt (lt_of_lt_of_le hM_lt hM_le)
          linarith
        have h2 : 0 ≤ ∏ k ∈ Finset.range M, ((2 : ℝ) ^ n * Real.exp (-((k : ℝ) / (2 : ℝ) ^ n))) :=
          Finset.prod_nonneg fun _ _ ↦ by positivity
        exact mul_le_mul
          (ih (Nat.le_of_succ_le hM_le) fun k hk ↦
            hterm_le k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))
          (hterm_le M (Finset.mem_range.mpr hM_lt)) h1 h2
    have hprod_eval :
        (∏ k ∈ Finset.range M, ((2 : ℝ) ^ n * Real.exp (-((k : ℝ) / (2 : ℝ) ^ n)))) =
        ((2 : ℝ) ^ n) ^ M * Real.exp (-((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
      congr 1
      have hsum_nat : (∑ k ∈ Finset.range M, (k : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
        clear hM_le hterm_le hprod_le hdesc hcard_nat Inj
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
          ring
      have hsum_eq : ∑ k ∈ Finset.range M, -((k : ℝ) / (2 : ℝ) ^ n) =
          -(∑ k ∈ Finset.range M, (k : ℝ)) / (2 : ℝ) ^ n := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
      rw [hsum_eq, hsum_nat]
      ring
    exact le_trans hprod_le hprod_eval.le
  · push Not at hM_le
    have hzero : Nat.descFactorial (2 ^ n) M = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hM_le
    have hzero_real : ((Nat.descFactorial (2 ^ n) M : ℕ) : ℝ) = 0 := by exact_mod_cast hzero
    rw [← hdesc, hzero_real]
    positivity

/-- Collision lower bound for the ensemble-averaged maximal ML error probability:
for every $M \geq 1$, $n \in \mathbb{N}$, and $p \in [0, 1]$, non-injective codebooks force
$\mathbf{E}_{\mathcal{C}_n}[P_{\mathrm{e}}(\mathcal{C}_n, p)] \geq
1 - \exp(-M(M - 1)/(2 \cdot 2^n))$. -/
theorem errata_max_error_collision_lower_bound {n M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - Real.exp (-((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)) ≤
      expectedMaxMlErrProb n M p hp0 hp1 := by
  classical
  let Inj := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ Function.Injective c
  let Coll := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ ¬ Function.Injective c
  have hcard_sum : Inj.card + Coll.card = 2 ^ (n * M) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
      Finset (Fin M → Fin n → Bool))) (p := fun c ↦ Function.Injective c)
    simpa [Inj, Coll, Fintype.card_fun, Fintype.card_bool, ← pow_mul, mul_comm] using h
  have hColl_card : ((2 : ℝ) ^ (n * M) - (Inj.card : ℝ)) = (Coll.card : ℝ) := by
    have hreal : (Inj.card : ℝ) + (Coll.card : ℝ) = (2 : ℝ) ^ (n * M) := by
      exact_mod_cast hcard_sum
    linarith
  have hsum_ge : (Coll.card : ℝ) ≤
      ∑ c : Fin M → Fin n → Bool, maxCodeMlErrProb n M p hp0 hp1 c := by
    calc
      (Coll.card : ℝ) = ∑ _ ∈ Coll, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ c ∈ Coll, maxCodeMlErrProb n M p hp0 hp1 c := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        exact (maxCodeMlErrProb_eq_one_of_not_injective hM p hp0 hp1 c
          (Finset.mem_filter.mp hc).2).symm
      _ ≤ ∑ c : Fin M → Fin n → Bool, maxCodeMlErrProb n M p hp0 hp1 c :=
        Finset.sum_le_univ_sum_of_nonneg fun c ↦ maxCodeMlErrProb_nonneg n M hM p hp0 hp1 c
  have hpow_eq : ((2 : ℝ) ^ n) ^ M = (2 : ℝ) ^ (n * M) := by rw [← pow_mul, mul_comm]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n * M) := by positivity
  have hInj_le := card_injective_codebooks n M
  rw [hpow_eq] at hInj_le
  have hColl_ge : (2 : ℝ) ^ (n * M) *
      (1 - Real.exp (-((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 : ℝ) ^ n))) ≤ (Coll.card : ℝ) := by
    rw [← hColl_card]
    linarith
  rw [expectedMaxMlErrProb_def]
  calc
    1 - Real.exp (-((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)) =
        ((2 : ℝ) ^ (n * M))⁻¹ *
          ((2 : ℝ) ^ (n * M) *
            (1 - Real.exp (-((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)))) := by
      field_simp [hpow_pos.ne']
    _ ≤ ((2 : ℝ) ^ (n * M))⁻¹ * (Coll.card : ℝ) :=
      mul_le_mul_of_nonneg_left hColl_ge (inv_nonneg.mpr hpow_pos.le)
    _ ≤ ((2 : ℝ) ^ (n * M))⁻¹ *
        ∑ c : Fin M → Fin n → Bool, maxCodeMlErrProb n M p hp0 hp1 c :=
      mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hpow_pos.le)

/-- Positive-rate exponent comparison: at $p = 1/100$ and $R = 9/40 < R_{\mathrm{cr}}(1/100)$,
the pairwise collision exponent $\ln 2 - 2R$ is strictly smaller than $E_r(1/100, 9/40)$. -/
theorem errata_max_vs_avg_exponent_gap :
    let p : ℝ := 1 / 100
    let R : ℝ := 9 / 40
    0 < R ∧ R < rCr p ∧ Real.log 2 - 2 * R < randomCodingExponent p R := by
  dsimp only
  have hp0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hp1 : (1 / 100 : ℝ) < 1 / 2 := by norm_num
  have h1p : (0 : ℝ) < 1 - 1 / 100 := by norm_num
  have hsum_lt : Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100) < 11 / 10 := by
    have h110 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h99 : Real.sqrt (1 - 1 / 100 : ℝ) < 1 := by
      calc
        Real.sqrt (1 - 1 / 100 : ℝ) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1p.le (by norm_num)
        _ = 1 := Real.sqrt_one
    linarith
  have hsum_pos : 0 < Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100) := by positivity
  have hlog_sum_lt : Real.log (Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100)) < 1 / 10 := by
    have h1 := Real.log_lt_log hsum_pos hsum_lt
    have h2 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)
      linarith
    linarith
  have hlog2_gt : 3 / 5 < Real.log 2 := by
    have h10 : (6 : ℝ) < Real.log ((2 : ℝ) ^ (10 : ℕ)) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have he_lt_3 : Real.exp 1 < 3 := by
        have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 4)
        have habs := (abs_sub_le_iff.mp hb).1
        have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      calc
        Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ (6 : ℕ) := pow_lt_pow_left₀ he_lt_3 (Real.exp_nonneg 1) (by norm_num)
        _ < (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [Real.log_pow] at h10
    push_cast at h10
    linarith
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h10 : Real.log ((2 : ℝ) ^ (10 : ℕ)) < 7 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have he_gt : (65 / 24 : ℝ) ≤ Real.exp 1 := by
        have hsum_le := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        have hsum : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      calc
        (2 : ℝ) ^ (10 : ℕ) < (65 / 24 : ℝ) ^ (7 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he_gt 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_pow] at h10
    push_cast at h10
    linarith
  have hbin_lt : binEntropy (bZero (1 / 100)) < 71 / 200 := by
    rw [binEntropy_bZero_eq hp0 (by norm_num)]
    have h110 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h99_gt : (9 / 10 : ℝ) < Real.sqrt (1 - 1 / 100 : ℝ) := by
      rw [show (9 / 10 : ℝ) = Real.sqrt ((9 / 10 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h99_le : Real.sqrt (1 - 1 / 100 : ℝ) ≤ 1 := by
      calc
        Real.sqrt (1 - 1 / 100 : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 := Real.sqrt_one
    have hden_gt : (2 : ℝ) < 2 * (Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100)) := by linarith
    have hlog100 : -Real.log (1 / 100 : ℝ) < 49 / 10 := by
      have h100 : -Real.log (1 / 100 : ℝ) = Real.log 100 := by
        rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
      have hlt128 : Real.log (100 : ℝ) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlt128
      push_cast at hlt128
      linarith
    have hlog99 : -Real.log (1 - 1 / 100 : ℝ) ≤ 1 / 99 := by
      have h99 : -Real.log (1 - 1 / 100 : ℝ) = Real.log (100 / 99) := by
        rw [show (1 - 1 / 100 : ℝ) = (100 / 99 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
      have hsub99 : (100 / 99 : ℝ) - 1 = 1 / 99 := by norm_num
      linarith
    have hlog99_nn : 0 ≤ -Real.log (1 - 1 / 100 : ℝ) := by
      have hneg := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100) (by norm_num)
      linarith
    have hnum_lt :
        -(Real.sqrt (1 / 100) * Real.log (1 / 100) +
          Real.sqrt (1 - 1 / 100) * Real.log (1 - 1 / 100)) < 51 / 100 := by
      have ht1 : Real.sqrt (1 / 100) * (-Real.log (1 / 100)) < (1 / 10) * (49 / 10) := by
        rw [h110]
        linarith
      have ht2 : Real.sqrt (1 - 1 / 100) * (-Real.log (1 - 1 / 100)) < 1 * (1 / 99) := by
        nlinarith
      linarith
    have hfrac_lt :
        -(Real.sqrt (1 / 100) * Real.log (1 / 100) +
          Real.sqrt (1 - 1 / 100) * Real.log (1 - 1 / 100)) /
            (2 * (Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100))) < 51 / 200 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hneg_div :
        (Real.sqrt (1 / 100) * Real.log (1 / 100) +
          Real.sqrt (1 - 1 / 100) * Real.log (1 - 1 / 100)) /
            (2 * (Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100))) =
          -(-(Real.sqrt (1 / 100) * Real.log (1 / 100) +
            Real.sqrt (1 - 1 / 100) * Real.log (1 - 1 / 100)) /
              (2 * (Real.sqrt (1 - 1 / 100) + Real.sqrt (1 / 100)))) := by
      ring
    linarith
  have hR_lt_rCr : (9 / 40 : ℝ) < rCr (1 / 100) := by
    rw [rCr_def]
    linarith
  have hEr_gt : Real.log 2 - 2 * (9 / 40 : ℝ) < randomCodingExponent (1 / 100) (9 / 40) := by
    rw [randomCodingExponent_def, ite_eq_left hR_lt_rCr.le, randomCodingExponentBranch2_def]
    linarith
  exact ⟨by norm_num, hR_lt_rCr, hEr_gt⟩

/-- Counterexample showing that the exact random coding exponent `randomCodingExponent p R` does
not govern the ensemble-averaged maximal ML error probability `expectedMaxMlErrProb`: at
$p = 1/100$ and rate $R = 2/5 \in (0, C(1/100))$, the birthday-collision lower bound forces
`expectedMaxMlErrProb n (codebookSizeOfRate R n) p → 1`, so
$-\ln(\mathbf{E}[P_{\mathrm{e}}]) / n \to 0 < E_r(p, R)$. -/
theorem errata_max_error_not_tendsto_randomCodingExponent :
    let p : ℝ := 1 / 100
    let hp0 : 0 ≤ p := by norm_num
    let hp1 : p ≤ 1 := by norm_num
    let R : ℝ := 2 / 5
    0 < R ∧ R < bscCapacity p ∧ 0 < randomCodingExponent p R ∧
      Filter.Tendsto (fun n : ℕ ↦
        expectedMaxMlErrProb n (codebookSizeOfRate R n) p hp0 hp1) Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto (fun n : ℕ ↦
        -Real.log (expectedMaxMlErrProb n (codebookSizeOfRate R n) p hp0 hp1) / (n : ℝ))
          Filter.atTop (nhds (randomCodingExponent p R)) := by
  dsimp only
  have hp0_pos : (0 : ℝ) < 1 / 100 := by norm_num
  have hp1_half : (1 / 100 : ℝ) < 1 / 2 := by norm_num
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h10 : Real.log ((2 : ℝ) ^ (10 : ℕ)) < 7 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have he_gt : (65 / 24 : ℝ) ≤ Real.exp 1 := by
        have hsum_le := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        have hsum : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      calc
        (2 : ℝ) ^ (10 : ℕ) < (65 / 24 : ℝ) ^ (7 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he_gt 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_pow] at h10
    push_cast at h10
    linarith
  have hlog2_gt : 3 / 5 < Real.log 2 := by
    have h10 : (6 : ℝ) < Real.log ((2 : ℝ) ^ (10 : ℕ)) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have he_lt_3 : Real.exp 1 < 3 := by
        have hb := Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 4)
        have habs := (abs_sub_le_iff.mp hb).1
        have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      calc
        Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ (6 : ℕ) := pow_lt_pow_left₀ he_lt_3 (Real.exp_nonneg 1) (by norm_num)
        _ < (2 : ℝ) ^ (10 : ℕ) := by norm_num
    rw [Real.log_pow] at h10
    push_cast at h10
    linarith
  have hbin_lt : binEntropy (1 / 100) < 1 / 10 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    have h100 : -Real.log (1 / 100 : ℝ) = Real.log 100 := by
      rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hlog100 : Real.log 100 < 49 / 10 := by
      have hlt : Real.log (100 : ℝ) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlt
      push_cast at hlt
      linarith
    have hlog99 : -Real.log (1 - 1 / 100 : ℝ) ≤ 1 / 99 := by
      have h99 : -Real.log (1 - 1 / 100 : ℝ) = Real.log (100 / 99) := by
        rw [show (1 - 1 / 100 : ℝ) = (100 / 99 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
      have hsub : (100 / 99 : ℝ) - 1 = 1 / 99 := by norm_num
      linarith
    linarith
  have hR_lt_cap : (2 / 5 : ℝ) < bscCapacity (1 / 100) := by
    rw [bscCapacity_def]
    linarith
  have hEr_pos : 0 < randomCodingExponent (1 / 100) (2 / 5) :=
    randomCodingExponent_pos hp0_pos hp1_half (by norm_num) hR_lt_cap
  have harg_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ -(((codebookSizeOfRate (2 / 5) n : ℝ) *
        ((codebookSizeOfRate (2 / 5) n : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)))
      Filter.atTop Filter.atBot := by
    have harg_le : ∀ᶠ n : ℕ in Filter.atTop,
        -(((codebookSizeOfRate (2 / 5) n : ℝ) *
          ((codebookSizeOfRate (2 / 5) n : ℝ) - 1)) / (2 * (2 : ℝ) ^ n)) ≤
          -(1 / 4 : ℝ) * Real.exp ((1 / 10 : ℝ) * (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 20] with n hn
      have hM_ge_exp : Real.exp ((2 / 5 : ℝ) * (n : ℝ)) ≤ (codebookSizeOfRate (2 / 5) n : ℝ) := by
        rw [codebookSizeOfRate_def]
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 2 _))
      have hM_ge_2 : (2 : ℝ) ≤ (codebookSizeOfRate (2 / 5) n : ℝ) := by
        exact_mod_cast two_le_codebookSizeOfRate (2 / 5) n
      have hM1_ge : (codebookSizeOfRate (2 / 5) n : ℝ) / 2 ≤
          (codebookSizeOfRate (2 / 5) n : ℝ) - 1 := by linarith
      have h2n_eq : (2 : ℝ) ^ n = Real.exp (Real.log 2 * (n : ℝ)) := by
        rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      have hpow_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
      have hexp_sq : Real.exp ((4 / 5 : ℝ) * (n : ℝ)) ≤
          (codebookSizeOfRate (2 / 5) n : ℝ) * (codebookSizeOfRate (2 / 5) n : ℝ) := by
        have he := mul_le_mul hM_ge_exp hM_ge_exp (Real.exp_nonneg _) (by positivity)
        rw [← Real.exp_add] at he
        convert he using 2
        ring
      have hnum : (1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * (n : ℝ)) ≤
          (codebookSizeOfRate (2 / 5) n : ℝ) * ((codebookSizeOfRate (2 / 5) n : ℝ) - 1) := by
        nlinarith [Real.exp_nonneg ((4 / 5 : ℝ) * (n : ℝ))]
      have hdiv_ge : (1 / 4 : ℝ) * Real.exp ((1 / 10 : ℝ) * (n : ℝ)) ≤
          ((codebookSizeOfRate (2 / 5) n : ℝ) * ((codebookSizeOfRate (2 / 5) n : ℝ) - 1)) /
            (2 * (2 : ℝ) ^ n) := by
        have hexp_ratio : Real.exp ((1 / 10 : ℝ) * (n : ℝ)) ≤
            Real.exp ((4 / 5 : ℝ) * (n : ℝ)) / (2 : ℝ) ^ n := by
          rw [h2n_eq, ← Real.exp_sub]
          apply Real.exp_le_exp.mpr
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        calc
          (1 / 4 : ℝ) * Real.exp ((1 / 10 : ℝ) * (n : ℝ)) ≤
              (1 / 4 : ℝ) * (Real.exp ((4 / 5 : ℝ) * (n : ℝ)) / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hexp_ratio (by norm_num)
          _ = ((1 / 2 : ℝ) * Real.exp ((4 / 5 : ℝ) * (n : ℝ))) / (2 * (2 : ℝ) ^ n) := by ring
          _ ≤ ((codebookSizeOfRate (2 / 5) n : ℝ) * ((codebookSizeOfRate (2 / 5) n : ℝ) - 1)) /
                (2 * (2 : ℝ) ^ n) :=
            div_le_div_of_nonneg_right hnum hpow_pos.le
      linarith
    have hbot : Filter.Tendsto (fun n : ℕ ↦ -(1 / 4 : ℝ) * Real.exp ((1 / 10 : ℝ) * (n : ℝ)))
        Filter.atTop Filter.atBot := by
      have hexp_top : Filter.Tendsto (fun n : ℕ ↦ Real.exp ((1 / 10 : ℝ) * (n : ℝ)))
          Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 10)
            tendsto_natCast_atTop_atTop)
      exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0) hexp_top
    exact Filter.tendsto_atBot_mono' _ harg_le hbot
  have hPe_tendsto_one : Filter.Tendsto (fun n : ℕ ↦
      expectedMaxMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100) (by norm_num) (by norm_num))
      Filter.atTop (nhds 1) := by
    have hlo : ∀ n : ℕ, 1 - Real.exp (-(((codebookSizeOfRate (2 / 5) n : ℝ) *
        ((codebookSizeOfRate (2 / 5) n : ℝ) - 1)) / (2 * (2 : ℝ) ^ n))) ≤
        expectedMaxMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
          (by norm_num) (by norm_num) := by
      intro n
      simpa [neg_div] using errata_max_error_collision_lower_bound (n := n)
        (M := codebookSizeOfRate (2 / 5) n)
        (le_trans (by norm_num) (two_le_codebookSizeOfRate (2 / 5) n))
        (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (1 / 100 : ℝ) ≤ 1)
    have hhi : ∀ n : ℕ,
        expectedMaxMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
          (by norm_num) (by norm_num) ≤ 1 := by
      intro n
      have hM_pos : 0 < codebookSizeOfRate (2 / 5) n :=
        lt_of_lt_of_le (by norm_num) (two_le_codebookSizeOfRate (2 / 5) n)
      have hsum : ∑ c : Fin (codebookSizeOfRate (2 / 5) n) → Fin n → Bool,
          maxCodeMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
            (by norm_num) (by norm_num) c ≤
          (2 : ℝ) ^ (n * codebookSizeOfRate (2 / 5) n) := by
        calc
          ∑ c : Fin (codebookSizeOfRate (2 / 5) n) → Fin n → Bool,
              maxCodeMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
                (by norm_num) (by norm_num) c ≤
              ∑ _ : Fin (codebookSizeOfRate (2 / 5) n) → Fin n → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ ↦ maxCodeMlErrProb_le_one n _ hM_pos _ _ _ c
          _ = (2 : ℝ) ^ (n * codebookSizeOfRate (2 / 5) n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm,
              nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n * codebookSizeOfRate (2 / 5) n) := by positivity
      rw [expectedMaxMlErrProb_def]
      calc
        ((2 : ℝ) ^ (n * codebookSizeOfRate (2 / 5) n))⁻¹ *
            ∑ c : Fin (codebookSizeOfRate (2 / 5) n) → Fin n → Bool,
              maxCodeMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
                (by norm_num) (by norm_num) c ≤
            ((2 : ℝ) ^ (n * codebookSizeOfRate (2 / 5) n))⁻¹ *
              (2 : ℝ) ^ (n * codebookSizeOfRate (2 / 5) n) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpow_pos.le)
        _ = 1 := inv_mul_cancel₀ hpow_pos.ne'
    have hexp_zero : Filter.Tendsto
        (fun n : ℕ ↦ 1 - Real.exp (-(((codebookSizeOfRate (2 / 5) n : ℝ) *
          ((codebookSizeOfRate (2 / 5) n : ℝ) - 1)) / (2 * (2 : ℝ) ^ n))))
        Filter.atTop (nhds 1) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp harg_tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hexp_zero tendsto_const_nhds hlo hhi
  have hnot_tendsto : ¬ Filter.Tendsto (fun n : ℕ ↦
      -Real.log (expectedMaxMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
        (by norm_num) (by norm_num)) / (n : ℝ))
      Filter.atTop (nhds (randomCodingExponent (1 / 100) (2 / 5))) := by
    intro hlim
    have hlog_zero : Filter.Tendsto (fun n : ℕ ↦
        -Real.log (expectedMaxMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
          (by norm_num) (by norm_num))) Filter.atTop (nhds 0) := by
      simpa [Real.log_one, neg_zero] using (Real.continuousAt_log one_ne_zero).tendsto.comp
        hPe_tendsto_one |>.neg
    have hzero : Filter.Tendsto (fun n : ℕ ↦
        -Real.log (expectedMaxMlErrProb n (codebookSizeOfRate (2 / 5) n) (1 / 100)
          (by norm_num) (by norm_num)) / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hlog_zero.div_atTop tendsto_natCast_atTop_atTop
    have hconcl : (0 : ℝ) = randomCodingExponent (1 / 100) (2 / 5) :=
      tendsto_nhds_unique hzero hlim
    exact hEr_pos.ne hconcl
  exact ⟨by norm_num, hR_lt_cap, hEr_pos, hPe_tendsto_one, hnot_tendsto⟩

end Papers.arxiv_2605_19991

end

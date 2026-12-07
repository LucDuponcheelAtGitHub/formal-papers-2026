module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07198.AnalyticKernelTools
public import Papers.arxiv_2608_07198.SelbergDelangeInput

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation
import Papers.arxiv_2608_07198.ArithAppTools
import Papers.arxiv_2608_07198.MajorArcBetaZero
import Papers.arxiv_2608_07198.SiegelWalfiszTwist

/-!
# Major-Arc Asymptotic Expansion

Formalizes Theorem 1.5 (`thm:major`) of Nicolas Robles, "Heath-Brown identities for fractional
powers of $\zeta$" (`arXiv:2608.07198`), building on the $\beta = 0$ expansion
`prop_beta0_asymptotic` in `MajorArcBetaZero.lean` and the coefficients `majorArcTheta`,
`majorArcCoeff` in `SelbergDelangeInput.lean`.

## Main declarations

- `thm_major_strong`: The sharp major-arc expansion with error term
  $O_{z, B, J}(x (\log x)^{z - 1 - J + B})$ proved at the end of Section 5.3.
- `thm_major`: Theorem 1.5 (`thm:major`) with error term
  $O_{z, B, J}(x (\log x)^{-(J + 1 - z - 2B)})$ matching Eq. (1.13) (`eq:major`).
-/

public section

namespace Papers.arxiv_2608_07198

open Complex Finset MeasureTheory Real Set

/-! ### Abel partial summation and differentiation of the main term -/

private lemma hasDerivAt_stdExp_mul (β t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ CircleMethod.stdExp (β * s))
      (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * CircleMethod.stdExp (β * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (s : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ))
  have hfun : (fun s : ℝ ↦ CircleMethod.stdExp (β * s)) =
      fun s : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (s : ℂ)) :=
    funext fun s ↦ by rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring
  rw [hfun, CircleMethod.stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ↑(β * t) =
    2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (t : ℂ) by push_cast; ring]
  exact h1.cexp.congr_deriv (by ring)

private lemma abel_partial_summation_apExpSum (z β : ℝ) (r : ℤ) (q : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        generalizedDivisor (z : ℂ) n *
          CircleMethod.stdExp ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β)) =
      CircleMethod.stdExp (β * b) * apExpSum z r q b -
        CircleMethod.stdExp (β * a) * apExpSum z r q a -
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
          ∫ t in a..b, apExpSum z r q t * CircleMethod.stdExp (β * t) := by
  let f : ℝ → ℂ := fun t ↦ CircleMethod.stdExp (β * t)
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else
      generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ))
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = apExpSum z r q t := fun t ↦ by
    rw [apExpSum_def]
    have h0 : (0 : ℕ) ∈ Finset.Icc 0 ⌊t⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    rw [← Finset.add_sum_erase _ _ h0]
    have hc0 : c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have herase : (Finset.Icc 0 ⌊t⌋₊).erase 0 = Finset.Icc 1 ⌊t⌋₊ := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [c, hk0]
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t :=
    fun t _ ↦ (hasDerivAt_stdExp_mul β t).differentiableAt
  have hderiv_f : deriv f = fun t ↦
      2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * CircleMethod.stdExp (β * t) :=
    funext fun t ↦ (hasDerivAt_stdExp_mul β t).deriv
  have hf_int : IntegrableOn (deriv f) (Set.Icc a b) := by
    rw [hderiv_f]
    exact ContinuousOn.integrableOn_Icc (by fun_prop)
  have habel := sum_mul_eq_sub_sub_integral_mul (c := c) (f := f) ha hab hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) * c k =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        generalizedDivisor (z : ℂ) n *
          CircleMethod.stdExp ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    dsimp only [f, c]
    rw [ite_eq_right hn0, ← mul_assoc, mul_comm (CircleMethod.stdExp (β * (n : ℝ))), mul_assoc,
      ← CircleMethod.stdExp_add]
    congr 2; ring
  rw [hlhs, hsum_c b, hsum_c a, ← intervalIntegral.integral_of_le hab] at habel
  rw [habel]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hderiv_f, hsum_c t]; ring

private lemma hasDerivAt_mul_log_rpow {t : ℝ} (ht : 1 < t) (w : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (((Real.log u) ^ w : ℝ) : ℂ))
      ((((Real.log t) ^ w : ℝ) : ℂ) + (w : ℂ) * (((Real.log t) ^ (w - 1) : ℝ) : ℂ)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have h1 : HasDerivAt (fun u : ℝ ↦ u * (Real.log u) ^ w)
      (1 * (Real.log t) ^ w + t * (w * (Real.log t) ^ (w - 1) * t⁻¹)) t := by
    have hlog := (Real.hasDerivAt_log ht0.ne').rpow_const (p := w) (Or.inl hlog_pos.ne')
    exact (hasDerivAt_id t).mul (hlog.congr_deriv (by ring))
  have h2 := h1.ofReal_comp
  have hfun : (fun u : ℝ ↦ ((u * (Real.log u) ^ w : ℝ) : ℂ)) =
      fun u : ℝ ↦ (u : ℂ) * (((Real.log u) ^ w : ℝ) : ℂ) :=
    funext fun u ↦ by simp
  rw [hfun] at h2
  refine h2.congr_deriv ?_
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  push_cast; field_simp [ht_ne]

private lemma sum_majorArcTheta_deriv_eq (z : ℝ) (q J : ℕ) (hJ : 1 ≤ J) (P : ℕ → ℂ) :
    (∑ j ∈ Finset.range J, majorArcTheta z q j * (P j + ((z : ℂ) - 1 - (j : ℂ)) * P (j + 1))) =
      (∑ j ∈ Finset.range J, majorArcCoeff z q j * P j) +
        ((z : ℂ) - (J : ℂ)) * majorArcTheta z q (J - 1) * P J := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  clear hJ
  induction m with
  | zero =>
    simp [majorArcCoeff_zero_eq]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m + 1), majorArcCoeff_succ]
    have h1 : m + 1 - 1 = m := by omega
    have h2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1, h2]
    push_cast; ring

private lemma continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_ofReal_log_rpow {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (w : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (((Real.log t) ^ w : ℝ) : ℂ)) (Set.uIcc a b) := by
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have hcr : ContinuousAt (fun u : ℝ ↦ (Real.log u) ^ w) t :=
    (Real.continuousAt_log (zero_lt_one.trans ht1).ne').rpow_const (Or.inl (Real.log_pos ht1).ne')
  exact (Complex.continuous_ofReal.continuousAt.comp hcr).continuousWithinAt

private lemma exists_sqrt_le_mul_log_rpow (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x → Real.sqrt x ≤ K * x * (Real.log x) ^ a := by
  let b : ℝ := max (-a) 0
  let k : ℕ := ⌊b⌋₊ + 1
  have hbk : b ≤ (k : ℝ) := by push_cast [k]; exact (Nat.lt_floor_add_one b).le
  let K : ℝ := (k.factorial : ℝ) * (2 : ℝ) ^ k
  refine ⟨K, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx)
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hexp := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * Real.log x) (by positivity) k
  have hexp_eq : Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [hexp_eq, mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hexp
  have h2k : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hLb : (Real.log x) ^ (-a) ≤ K * Real.sqrt x := by
    calc (Real.log x) ^ (-a) ≤ (Real.log x) ^ b :=
          Real.rpow_le_rpow_of_exponent_le hL_gt1.le (le_max_left _ _)
      _ ≤ (Real.log x) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_gt1.le hbk
      _ = (Real.log x) ^ k := Real.rpow_natCast _ k
      _ = ((1 / 2 : ℝ) ^ k * (Real.log x) ^ k) * (2 : ℝ) ^ k := by rw [mul_right_comm, h2k, one_mul]
      _ ≤ (Real.sqrt x * (k.factorial : ℝ)) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = K * Real.sqrt x := by dsimp only [K]; ring
  have hcancel : (Real.log x) ^ (-a) * (Real.log x) ^ a = 1 := by
    rw [← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero]
  calc Real.sqrt x = Real.sqrt x * ((Real.log x) ^ (-a) * (Real.log x) ^ a) := by
        rw [hcancel, mul_one]
    _ ≤ Real.sqrt x * ((K * Real.sqrt x) * (Real.log x) ^ a) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hLb (Real.rpow_nonneg hL_pos.le _)) (Real.sqrt_nonneg x)
    _ = K * (Real.sqrt x * Real.sqrt x) * (Real.log x) ^ a := by ring
    _ = K * x * (Real.log x) ^ a := by rw [Real.mul_self_sqrt hx_pos.le]

/-! ### Main Theorem `thm:major` -/

/-- Sharp form of Theorem `thm:major`: major-arc expansion with error term
$O_{z, B, J}(x (\log x)^{z - 1 - J + B})$. -/
theorem thm_major_strong {z B : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) (hB : 0 < B)
    (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x β : ℝ) (r : ℤ) (q : ℕ),
      3 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B → IsCoprime r (q : ℤ) →
      |β| ≤ (Real.log x) ^ B / x →
      ‖expSum (z : ℂ) x ((r : ℝ) / (q : ℝ) + β) -
        ∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
  have hz : |z| ≤ 1 := hz1.le
  have hz_lo : -1 < z := (abs_lt.mp hz1).1
  have hz_hi : z < 1 := (abs_lt.mp hz1).2
  obtain ⟨C₀, hC₀_pos, hbeta0⟩ := prop_beta0_asymptotic hz0 hz1 (by linarith : 0 < B + 1) J
  choose Cθ hCθ_pos hCθ_bd using fun j : ℕ ↦
    exists_norm_majorArcTheta_le hz1 j (by norm_num : (0 : ℝ) < 1 / 2)
  choose Clam hClam_pos hClam_bd using fun j : ℕ ↦
    exists_norm_majorArcCoeff_le hz1 j (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨K_sq, hK_sq_pos, hK_sq⟩ := exists_sqrt_le_mul_log_rpow (z - 1 - (J : ℝ))
  let L₀ : ℝ := max 4 (2 * (2 : ℝ) ^ B)
  let x₀ : ℝ := max 9 (Real.exp L₀)
  have hx₀9 : 9 ≤ x₀ := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_trunc : ℝ := K_sq
  let C_err : ℝ :=
    C₀ * (1 + (2 : ℝ) ^ ((J : ℝ) + 1 - z) + 2 * Real.pi * (2 : ℝ) ^ ((J : ℝ) + 1 - z))
  let C_last : ℝ := |z - (J : ℝ)| * Cθ (J - 1) * (2 : ℝ) ^ ((J : ℝ) + 1 - z)
  let C_ext : ℝ := (∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) * K_sq
  let C_large : ℝ := C_trunc + C_err + C_last + C_ext
  let C_small : ℝ :=
    (1 + ∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) *
      (Real.log x₀) ^ ((J : ℝ) + 1 - z)
  let C : ℝ := max C_large C_small
  have hC_pos : 0 < C := by
    have h1 : 0 < C_trunc := hK_sq_pos
    have h2 : 0 ≤ C_err := by
      dsimp only [C_err]
      have : 0 ≤ (2 : ℝ) ^ ((J : ℝ) + 1 - z) := Real.rpow_nonneg zero_le_two _
      have : 0 ≤ Real.pi := Real.pi_pos.le
      positivity
    have h3 : 0 ≤ C_last := by
      dsimp only [C_last]
      have : 0 ≤ Cθ (J - 1) := (hCθ_pos (J - 1)).le
      have : 0 ≤ (2 : ℝ) ^ ((J : ℝ) + 1 - z) := Real.rpow_nonneg zero_le_two _
      positivity
    have h4 : 0 ≤ C_ext := mul_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hClam_pos j).le (Real.rpow_nonneg hlog2_pos.le _)) hK_sq_pos.le
    exact lt_of_lt_of_le (by dsimp only [C_large]; linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x β r q hx3 hq1 hqB hcop hβ ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx3)
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hlam_le : ∀ j : ℕ, ‖majorArcCoeff z q j‖ ≤ Clam j := fun j ↦
    (hClam_bd j q hq1).trans
      (mul_le_of_le_one_right (hClam_pos j).le
        (Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)))
  have hθ_le : ∀ j : ℕ, ‖majorArcTheta z q j‖ ≤ Cθ j := fun j ↦
    (hCθ_bd j q hq1).trans
      (mul_le_of_le_one_right (hCθ_pos j).le
        (Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)))
  -- Compact range 3 ≤ x < x₀
  by_cases hsmall : x < x₀
  · have htriv1 : ‖expSum (z : ℂ) x ((r : ℝ) / (q : ℝ) + β)‖ ≤ x :=
      (norm_expSum_le_of_abs_le_one hz x _).trans (Nat.floor_le hx_pos.le)
    have htriv2 :
        ‖∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ ≤
          (∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) * x := by
      calc _ ≤ ∑ j ∈ Finset.range J,
              ‖majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, (Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) * x :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              have hint : ‖logOscIntegral (z - 1 - (j : ℝ)) x β‖ ≤
                  (Real.log 2) ^ (z - 1 - (j : ℝ)) * x := by
                rw [logOscIntegral_def]
                have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 : ℝ))
                  (b := x) (f := fun t : ℝ ↦
                    (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))
                  (C := (Real.log 2) ^ (z - 1 - (j : ℝ))) fun t ht ↦ by
                    rw [Set.uIoc_of_le (by linarith)] at ht
                    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
                      Real.norm_of_nonneg (Real.rpow_nonneg
                        (Real.log_pos (by linarith [ht.1])).le _)]
                    exact Real.rpow_le_rpow_of_nonpos hlog2_pos
                      (Real.log_le_log zero_lt_two ht.1.le)
                      (by linarith [Nat.cast_nonneg (α := ℝ) j])
                rw [abs_of_nonneg (by linarith : 0 ≤ x - 2)] at hbd
                exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith)
                  (Real.rpow_nonneg hlog2_pos.le _))
              exact (mul_le_mul (hlam_le j) hint (norm_nonneg _) (hClam_pos j).le).trans_eq
                (by ring)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hL_pow : (Real.log x) ^ ((J : ℝ) + 1 - z) ≤ (Real.log x₀) ^ ((J : ℝ) + 1 - z) :=
      Real.rpow_le_rpow hL_pos.le (Real.log_le_log hx_pos hsmall.le) (by linarith)
    have hcancel : (Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)) = 1 := by
      rw [← Real.rpow_add hL_pos, show (J : ℝ) + 1 - z + (z - 1 - (J : ℝ)) = 0 by ring,
        Real.rpow_zero]
    have hB_ge1 : (Real.log x) ^ (z - 1 - (J : ℝ)) ≤ (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    have hsum_nn : 0 ≤ 1 + ∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hClam_pos j).le (Real.rpow_nonneg hlog2_pos.le _))
    calc ‖expSum (z : ℂ) x ((r : ℝ) / (q : ℝ) + β) - _‖
        ≤ (1 + ∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) * x :=
          (norm_sub_le _ _).trans (by linarith)
      _ = (1 + ∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) *
            ((Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x := by
          rw [hcancel, mul_one]
      _ ≤ (1 + ∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) *
            ((Real.log x₀) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x := by
          gcongr
      _ = C_small * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by dsimp only [C_small]; ring
      _ ≤ C_small * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
          have hCs_nn : 0 ≤ C_small := mul_nonneg hsum_nn
            (Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ x₀)) _)
          gcongr
      _ ≤ C * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
          gcongr; exact le_max_right _ _
  -- Large range x ≥ x₀
  push Not at hsmall
  have hx9 : 9 ≤ x := hx₀9.trans hsmall
  have hL_ge : L₀ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L₀) ((le_max_right 9 (Real.exp L₀)).trans hsmall)
    rwa [Real.log_exp] at this
  have h2B_le : (2 : ℝ) ^ B ≤ Real.log x / 2 := by
    have := (le_max_right (4 : ℝ) (2 * (2 : ℝ) ^ B)).trans hL_ge
    linarith
  have hsq_ge3 : 3 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
  have hsq_le : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left hx_pos.le]; nlinarith
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
  -- Split expSum at √x
  let S_lo : ℂ := ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
    generalizedDivisor (z : ℂ) n * CircleMethod.stdExp ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β))
  let S_hi : ℂ := ∑ n ∈ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊,
    generalizedDivisor (z : ℂ) n * CircleMethod.stdExp ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β))
  have hS_split : expSum (z : ℂ) x ((r : ℝ) / (q : ℝ) + β) = S_lo + S_hi := by
    rw [expSum_def]
    have hfl : ⌊Real.sqrt x⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hsq_le
    have hunion :
        Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊Real.sqrt x⌋₊ ∪ Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊Real.sqrt x⌋₊) (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊x⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hS_lo_bd : ‖S_lo‖ ≤ C_trunc * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
    have h1 : ‖S_lo‖ ≤ Real.sqrt x := by
      calc ‖S_lo‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
              ‖generalizedDivisor (z : ℂ) n *
                CircleMethod.stdExp ((n : ℝ) * ((r : ℝ) / (q : ℝ) + β))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
              rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
              exact norm_generalizedDivisor_le_one hz n
        _ = (⌊Real.sqrt x⌋₊ : ℝ) := by simp
        _ ≤ Real.sqrt x := Nat.floor_le hsq_pos.le
    have hB_ge : (Real.log x) ^ (z - 1 - (J : ℝ)) ≤ (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    exact (h1.trans (hK_sq x hx3)).trans (mul_le_mul_of_nonneg_left hB_ge (by positivity))
  -- Define M(t) and E(t) on [√x, x]
  let M : ℝ → ℂ := fun t ↦ (t : ℂ) * ∑ j ∈ Finset.range J,
    majorArcTheta z q j * (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t ↦ apExpSum z r q t - M t
  have hE_bd : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      ‖E t‖ ≤ C₀ * t * (Real.log t) ^ (z - 1 - (J : ℝ)) := by
    intro t ht
    have ht3 : 3 ≤ t := hsq_ge3.trans ht.1
    have hlog_t_ge : Real.log x / 2 ≤ Real.log t := by
      rw [← hlog_sq]; exact Real.log_le_log hsq_pos ht.1
    have hlt_pos : 0 < Real.log t := by linarith
    have hq_t : (q : ℝ) ≤ (Real.log t) ^ (B + 1) := by
      calc (q : ℝ) ≤ (Real.log x) ^ B := hqB
        _ ≤ (2 * Real.log t) ^ B := Real.rpow_le_rpow hL_pos.le (by linarith) hB.le
        _ = (2 : ℝ) ^ B * (Real.log t) ^ B := Real.mul_rpow zero_le_two hlt_pos.le
        _ ≤ Real.log t * (Real.log t) ^ B :=
            mul_le_mul_of_nonneg_right (h2B_le.trans hlog_t_ge) (Real.rpow_nonneg hlt_pos.le _)
        _ = (Real.log t) ^ (B + 1) := by rw [Real.rpow_add hlt_pos, Real.rpow_one, mul_comm]
    exact hbeta0 t r q ht3 hq1 hq_t hcop
  -- Integrability of M * e(β t) and T * e(β t) on [√x, x]
  have hM_cont : ContinuousOn M (Set.uIcc (Real.sqrt x) x) := by
    refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn ?_
    exact continuousOn_finsetSum (Finset.range J) fun j _ ↦
      continuousOn_const.mul (continuousOn_ofReal_log_rpow (by linarith) hsq_le _)
  have he_cont : Continuous (fun t : ℝ ↦ CircleMethod.stdExp (β * t)) :=
    CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
  have hM_int : IntervalIntegrable (fun t : ℝ ↦ M t * CircleMethod.stdExp (β * t))
      volume (Real.sqrt x) x :=
    (hM_cont.mul he_cont.continuousOn).intervalIntegrable
  have hT_int : IntervalIntegrable (fun t : ℝ ↦ apExpSum z r q t * CircleMethod.stdExp (β * t))
      volume (Real.sqrt x) x := by
    let c : ℕ → ℂ := fun n ↦
      if n = 0 then 0 else
        generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ))
    have hsum_c : ∀ t : ℝ, apExpSum z r q t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := fun t ↦ by
      rw [apExpSum_def]
      have h0 : (0 : ℕ) ∈ Finset.Icc 0 ⌊t⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      rw [← Finset.add_sum_erase _ _ h0]
      have hc0 : c 0 = 0 := by simp [c]
      rw [hc0, zero_add]
      have herase : (Finset.Icc 0 ⌊t⌋₊).erase 0 = Finset.Icc 1 ⌊t⌋₊ := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [c, hk0]
    have hfun : (fun t : ℝ ↦ apExpSum z r q t * CircleMethod.stdExp (β * t)) =
        fun t : ℝ ↦ CircleMethod.stdExp (β * t) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k :=
      funext fun t ↦ by rw [hsum_c t, mul_comm]
    rw [hfun, intervalIntegrable_iff_integrableOn_Icc_of_le hsq_le]
    exact integrableOn_mul_sum_Icc c hsq_pos.le he_cont.continuousOn.integrableOn_Icc
  have hE_int : IntervalIntegrable (fun t : ℝ ↦ E t * CircleMethod.stdExp (β * t))
      volume (Real.sqrt x) x := by
    have hfun : (fun t : ℝ ↦ E t * CircleMethod.stdExp (β * t)) =
        fun t : ℝ ↦ apExpSum z r q t * CircleMethod.stdExp (β * t) -
          M t * CircleMethod.stdExp (β * t) := funext fun t ↦ by dsimp only [E]; ring
    rw [hfun]; exact hT_int.sub hM_int
  -- Partial summation split into main part and error part
  let Part_M : ℂ := CircleMethod.stdExp (β * x) * M x -
    CircleMethod.stdExp (β * Real.sqrt x) * M (Real.sqrt x) -
    2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
      ∫ t in Real.sqrt x..x, M t * CircleMethod.stdExp (β * t)
  let Part_E : ℂ := CircleMethod.stdExp (β * x) * E x -
    CircleMethod.stdExp (β * Real.sqrt x) * E (Real.sqrt x) -
    2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
      ∫ t in Real.sqrt x..x, E t * CircleMethod.stdExp (β * t)
  have hS_hi_eq : S_hi = Part_M + Part_E := by
    dsimp only [S_hi]
    rw [abel_partial_summation_apExpSum z β r q hsq_pos.le hsq_le]
    have hadd : (∫ t in Real.sqrt x..x, apExpSum z r q t * CircleMethod.stdExp (β * t)) =
        (∫ t in Real.sqrt x..x, M t * CircleMethod.stdExp (β * t)) +
        (∫ t in Real.sqrt x..x, E t * CircleMethod.stdExp (β * t)) := by
      rw [← intervalIntegral.integral_add hM_int hE_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [E]; ring
    have hTx : apExpSum z r q x = M x + E x := by dsimp only [E]; ring
    have hTsq : apExpSum z r q (Real.sqrt x) = M (Real.sqrt x) + E (Real.sqrt x) := by
      dsimp only [E]; ring
    rw [hadd, hTx, hTsq]; dsimp only [Part_M, Part_E]; ring
  -- Bound Part_E
  have hPart_E_bd : ‖Part_E‖ ≤ C_err * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
    have hLsq_pow : (Real.log (Real.sqrt x)) ^ (z - 1 - (J : ℝ)) =
        (2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
      rw [hlog_sq, Real.div_rpow hL_pos.le zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, mul_comm]
      congr 2; ring
    have hEx : ‖CircleMethod.stdExp (β * x) * E x‖ ≤ C₀ * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
      rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
      exact hE_bd x ⟨hsq_le, le_rfl⟩
    have hEsq : ‖CircleMethod.stdExp (β * Real.sqrt x) * E (Real.sqrt x)‖ ≤
        C₀ * (2 : ℝ) ^ ((J : ℝ) + 1 - z) * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
      rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
      have h1 := hE_bd (Real.sqrt x) ⟨le_rfl, hsq_le⟩
      rw [hLsq_pow] at h1
      calc ‖E (Real.sqrt x)‖ ≤ C₀ * Real.sqrt x *
            ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) := h1
        _ ≤ C₀ * x * ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) := by gcongr
        _ = C₀ * (2 : ℝ) ^ ((J : ℝ) + 1 - z) * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by ring
    have hEint : ‖2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
        ∫ t in Real.sqrt x..x, E t * CircleMethod.stdExp (β * t)‖ ≤
        C₀ * (2 * Real.pi * (2 : ℝ) ^ ((J : ℝ) + 1 - z)) * x *
          (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
      have hint_le : ‖∫ t in Real.sqrt x..x, E t * CircleMethod.stdExp (β * t)‖ ≤
          C₀ * x * ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.sqrt x) (b := x)
          (f := fun t : ℝ ↦ E t * CircleMethod.stdExp (β * t))
          (C := C₀ * x * ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))))
          fun t ht ↦ by
            rw [Set.uIoc_of_le hsq_le] at ht
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
            have hEt := hE_bd t ⟨ht.1.le, ht.2⟩
            have hpow : (Real.log t) ^ (z - 1 - (J : ℝ)) ≤
                (Real.log (Real.sqrt x)) ^ (z - 1 - (J : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
                (Real.log_le_log hsq_pos ht.1.le) (by linarith)
            rw [hLsq_pow] at hpow
            exact hEt.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hC₀_pos.le) hpow
              (Real.rpow_nonneg (Real.log_pos (by linarith [ht.1])).le _) (by positivity))
        rw [abs_of_nonneg (by linarith : 0 ≤ x - Real.sqrt x)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hc_norm : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (β : ℂ)‖ = 2 * Real.pi * |β| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      rw [norm_mul, hc_norm]
      have hpow_add : (Real.log x) ^ B * (Real.log x) ^ (z - 1 - (J : ℝ)) =
          (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
        rw [← Real.rpow_add hL_pos, add_comm]
      calc (2 * Real.pi * |β|) * ‖∫ t in Real.sqrt x..x, E t * CircleMethod.stdExp (β * t)‖
          ≤ (2 * Real.pi * ((Real.log x) ^ B / x)) *
              (C₀ * x * ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) hint_le (norm_nonneg _)
              (by positivity)
        _ = C₀ * (2 * Real.pi * (2 : ℝ) ^ ((J : ℝ) + 1 - z)) * x *
              ((Real.log x) ^ B * (Real.log x) ^ (z - 1 - (J : ℝ))) := by
            field_simp [hx_pos.ne']
        _ = C₀ * (2 * Real.pi * (2 : ℝ) ^ ((J : ℝ) + 1 - z)) * x *
              (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by rw [hpow_add]
    have hB_ge : (Real.log x) ^ (z - 1 - (J : ℝ)) ≤ (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    have hEx' : ‖CircleMethod.stdExp (β * x) * E x‖ ≤
        C₀ * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      hEx.trans (mul_le_mul_of_nonneg_left hB_ge (by positivity))
    have hEsq' : ‖CircleMethod.stdExp (β * Real.sqrt x) * E (Real.sqrt x)‖ ≤
        C₀ * (2 : ℝ) ^ ((J : ℝ) + 1 - z) * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      hEsq.trans (mul_le_mul_of_nonneg_left hB_ge (by positivity))
    dsimp only [Part_E]
    calc ‖_ - _ - _‖ ≤ ‖CircleMethod.stdExp (β * x) * E x‖ +
            ‖CircleMethod.stdExp (β * Real.sqrt x) * E (Real.sqrt x)‖ +
            ‖2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
              ∫ t in Real.sqrt x..x, E t * CircleMethod.stdExp (β * t)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by dsimp only [C_err]; linarith
  -- Evaluate Part_M by reverse integration by parts
  let M' : ℝ → ℂ := fun t ↦
    ∑ j ∈ Finset.range J, majorArcTheta z q j *
      ((((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) +
        ((z : ℂ) - 1 - (j : ℂ)) * (((Real.log t) ^ (z - 1 - ((j + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
  have hM_deriv : ∀ t ∈ Set.uIcc (Real.sqrt x) x, HasDerivAt M (M' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hsq_le] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hM_eq : M = fun u : ℝ ↦ ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((u : ℂ) * (((Real.log u) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ)) :=
      funext fun u ↦ by
        dsimp only [M]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hM_eq]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hd := (hasDerivAt_mul_log_rpow ht1 (z - 1 - (j : ℝ))).const_mul (majorArcTheta z q j)
    refine hd.congr_deriv ?_
    have hexp : z - 1 - (j : ℝ) - 1 = z - 1 - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]; push_cast; ring
  have hM'_cont : ContinuousOn M' (Set.uIcc (Real.sqrt x) x) := by
    refine continuousOn_finsetSum (Finset.range J) fun j _ ↦ continuousOn_const.mul ?_
    exact (continuousOn_ofReal_log_rpow (by linarith) hsq_le _).add
      (continuousOn_const.mul (continuousOn_ofReal_log_rpow (by linarith) hsq_le _))
  have hPart_M_eq : Part_M = ∫ t in Real.sqrt x..x, M' t * CircleMethod.stdExp (β * t) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := M) (u' := M') (v := fun t ↦ CircleMethod.stdExp (β * t))
      (v' := fun t ↦ 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * CircleMethod.stdExp (β * t))
      hM_deriv (fun t _ ↦ hasDerivAt_stdExp_mul β t) hM'_cont.intervalIntegrable
      ((continuous_const.mul he_cont).intervalIntegrable _ _)
    have hmul_out : (∫ t in Real.sqrt x..x,
        M t * (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * CircleMethod.stdExp (β * t))) =
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
          ∫ t in Real.sqrt x..x, M t * CircleMethod.stdExp (β * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hmul_out] at hibp
    dsimp only [Part_M]; linear_combination -hibp
  -- Regroup M'(t) into ∑ λ_j (log t)^{z - 1 - j} + (z - J) θ_{J - 1} (log t)^{z - 1 - J}
  have hM'_regroup : ∀ t : ℝ, M' t =
      (∑ j ∈ Finset.range J,
        majorArcCoeff z q j * (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ)) +
      ((z : ℂ) - (J : ℂ)) * majorArcTheta z q (J - 1) *
        (((Real.log t) ^ (z - 1 - (J : ℝ)) : ℝ) : ℂ) := fun t ↦ by
    simpa only [M'] using sum_majorArcTheta_deriv_eq z q J hJ
      (fun j ↦ (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ))
  let Tail_last : ℂ := ∫ t in Real.sqrt x..x,
    ((z : ℂ) - (J : ℂ)) * majorArcTheta z q (J - 1) *
      (((Real.log t) ^ (z - 1 - (J : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t)
  let Tail_ext : ℂ := ∑ j ∈ Finset.range J, majorArcCoeff z q j *
    ∫ t in (2 : ℝ)..Real.sqrt x,
      (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t)
  have hPart_M_decomp : Part_M =
      (∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β) -
        Tail_ext + Tail_last := by
    rw [hPart_M_eq]
    have hfun : (fun t : ℝ ↦ M' t * CircleMethod.stdExp (β * t)) =
        fun t : ℝ ↦
          (∑ j ∈ Finset.range J, majorArcCoeff z q j *
            ((((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))) +
          ((z : ℂ) - (J : ℂ)) * majorArcTheta z q (J - 1) *
            (((Real.log t) ^ (z - 1 - (J : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t) := by
      funext t; rw [hM'_regroup t, add_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_j : ∀ j ∈ Finset.range J, IntervalIntegrable
        (fun t : ℝ ↦ majorArcCoeff z q j *
          ((((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t)))
        volume (Real.sqrt x) x := fun j _ ↦
      (continuousOn_const.mul
        ((continuousOn_ofReal_log_rpow (by linarith) hsq_le _).mul
          he_cont.continuousOn)).intervalIntegrable
    have hint_sum : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range J,
        majorArcCoeff z q j *
          ((((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t)))
        volume (Real.sqrt x) x :=
      (continuousOn_finsetSum (Finset.range J) fun j _ ↦ continuousOn_const.mul
        ((continuousOn_ofReal_log_rpow (by linarith) hsq_le _).mul
          he_cont.continuousOn)).intervalIntegrable
    have hint_last : IntervalIntegrable (fun t : ℝ ↦
        ((z : ℂ) - (J : ℂ)) * majorArcTheta z q (J - 1) *
          (((Real.log t) ^ (z - 1 - (J : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))
        volume (Real.sqrt x) x :=
      ((continuousOn_const.mul (continuousOn_ofReal_log_rpow (by linarith) hsq_le _)).mul
        he_cont.continuousOn).intervalIntegrable
    rw [hfun, intervalIntegral.integral_add hint_sum hint_last,
      intervalIntegral.integral_finsetSum hint_j]
    have hsplit_j : (∑ j ∈ Finset.range J, ∫ t in Real.sqrt x..x,
        majorArcCoeff z q j *
          ((((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))) =
        (∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β) -
          Tail_ext := by
      dsimp only [Tail_ext]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← mul_sub]
      congr 1
      have hi1 : IntervalIntegrable (fun t : ℝ ↦
          (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))
          volume 2 (Real.sqrt x) :=
        ((continuousOn_ofReal_log_rpow (by norm_num : (1 : ℝ) < 2) (by linarith) _).mul
          he_cont.continuousOn).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t : ℝ ↦
          (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))
          volume (Real.sqrt x) x :=
        ((continuousOn_ofReal_log_rpow (by linarith) hsq_le _).mul
          he_cont.continuousOn).intervalIntegrable
      have hjoin := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [logOscIntegral_def]
      exact eq_sub_of_add_eq' hjoin
    rw [hsplit_j]
  -- Bound Tail_last
  have hTail_last_bd : ‖Tail_last‖ ≤ C_last * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
    have hLsq_pow : (Real.log (Real.sqrt x)) ^ (z - 1 - (J : ℝ)) =
        (2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
      rw [hlog_sq, Real.div_rpow hL_pos.le zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, mul_comm]
      congr 2; ring
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.sqrt x) (b := x)
      (f := fun t : ℝ ↦ ((z : ℂ) - (J : ℂ)) * majorArcTheta z q (J - 1) *
        (((Real.log t) ^ (z - 1 - (J : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))
      (C := |z - (J : ℝ)| * Cθ (J - 1) *
        ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)))) fun t ht ↦ by
        rw [Set.uIoc_of_le hsq_le] at ht
        rw [norm_mul, norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one,
          show (z : ℂ) - (J : ℂ) = ((z - (J : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith [ht.1])).le _)]
        have hpow : (Real.log t) ^ (z - 1 - (J : ℝ)) ≤
            (Real.log (Real.sqrt x)) ^ (z - 1 - (J : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
            (Real.log_le_log hsq_pos ht.1.le) (by linarith)
        rw [hLsq_pow] at hpow
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hθ_le (J - 1)) (abs_nonneg _)) hpow
          (Real.rpow_nonneg (Real.log_pos (by linarith [ht.1])).le _)
          (mul_nonneg (abs_nonneg _) (hCθ_pos (J - 1)).le)
    rw [abs_of_nonneg (by linarith : 0 ≤ x - Real.sqrt x)] at h1
    have hB_ge : (Real.log x) ^ (z - 1 - (J : ℝ)) ≤ (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    calc ‖Tail_last‖ ≤ |z - (J : ℝ)| * Cθ (J - 1) *
            ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * (x - Real.sqrt x) :=
          h1
      _ ≤ |z - (J : ℝ)| * Cθ (J - 1) *
            ((2 : ℝ) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by
            have := (hCθ_pos (J - 1)).le
            have : 0 ≤ (2 : ℝ) ^ ((J : ℝ) + 1 - z) := Real.rpow_nonneg zero_le_two _
            positivity)
      _ = C_last * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by dsimp only [C_last]; ring
      _ ≤ C_last * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
          have hCl_nn : 0 ≤ C_last := by
            have := (hCθ_pos (J - 1)).le
            have : 0 ≤ (2 : ℝ) ^ ((J : ℝ) + 1 - z) := Real.rpow_nonneg zero_le_two _
            dsimp only [C_last]; positivity
          gcongr
  -- Bound Tail_ext
  have hTail_ext_bd : ‖Tail_ext‖ ≤ C_ext * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
    have h1 : ‖Tail_ext‖ ≤
        (∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) * Real.sqrt x := by
      dsimp only [Tail_ext]
      calc _ ≤ ∑ j ∈ Finset.range J, ‖majorArcCoeff z q j *
              ∫ t in (2 : ℝ)..Real.sqrt x,
                (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, (Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) * Real.sqrt x :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 : ℝ))
                (b := Real.sqrt x)
                (f := fun t : ℝ ↦
                  (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t))
                (C := (Real.log 2) ^ (z - 1 - (j : ℝ))) fun t ht ↦ by
                  rw [Set.uIoc_of_le (by linarith)] at ht
                  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
                    Real.norm_of_nonneg (Real.rpow_nonneg
                      (Real.log_pos (by linarith [ht.1])).le _)]
                  exact Real.rpow_le_rpow_of_nonpos hlog2_pos
                    (Real.log_le_log zero_lt_two ht.1.le)
                    (by linarith [Nat.cast_nonneg (α := ℝ) j])
              rw [abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x - 2)] at hint
              have hint2 : ‖∫ t in (2 : ℝ)..Real.sqrt x,
                    (((Real.log t) ^ (z - 1 - (j : ℝ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * t)‖ ≤
                  (Real.log 2) ^ (z - 1 - (j : ℝ)) * Real.sqrt x :=
                hint.trans (mul_le_mul_of_nonneg_left (by linarith)
                  (Real.rpow_nonneg hlog2_pos.le _))
              exact (mul_le_mul (hlam_le j) hint2 (norm_nonneg _) (hClam_pos j).le).trans_eq
                (by ring)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hB_ge : (Real.log x) ^ (z - 1 - (J : ℝ)) ≤ (Real.log x) ^ (z - 1 - (J : ℝ) + B) :=
      Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hClam_pos j).le (Real.rpow_nonneg hlog2_pos.le _)
    calc ‖Tail_ext‖ ≤ (∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) *
            Real.sqrt x := h1
      _ ≤ (∑ j ∈ Finset.range J, Clam j * (Real.log 2) ^ (z - 1 - (j : ℝ))) *
            (K_sq * x * (Real.log x) ^ (z - 1 - (J : ℝ))) :=
          mul_le_mul_of_nonneg_left (hK_sq x hx3) hsum_nn
      _ = C_ext * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by dsimp only [C_ext]; ring
      _ ≤ C_ext * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
          have hCe_nn : 0 ≤ C_ext := mul_nonneg hsum_nn hK_sq_pos.le
          gcongr
  -- Assemble all four error pieces
  have hdiff_eq : expSum (z : ℂ) x ((r : ℝ) / (q : ℝ) + β) -
        ∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β =
      S_lo + (Part_E + (Tail_last - Tail_ext)) := by
    rw [hS_split, hS_hi_eq, hPart_M_decomp]; ring
  rw [hdiff_eq]
  have htri : ‖S_lo + (Part_E + (Tail_last - Tail_ext))‖ ≤
      C_large * x * (Real.log x) ^ (z - 1 - (J : ℝ) + B) := by
    refine ((norm_add_le _ _).trans <| add_le_add hS_lo_bd <|
      (norm_add_le _ _).trans <| add_le_add hPart_E_bd <|
      (norm_sub_le _ _).trans <| add_le_add hTail_last_bd hTail_ext_bd).trans ?_
    dsimp only [C_large]; linarith
  exact htri.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) (Real.rpow_nonneg hL_pos.le _))

/-- Theorem `thm:major`: major-arc asymptotic expansion of $S_z(x, r/q + \beta)$ for
$0 < |z| < 1$, $B > 0$, $J \ge 1$, $x \ge 3$, $1 \le q \le (\log x)^B$, $(r, q) = 1$, and
$|\beta| \le (\log x)^B / x$. -/
theorem thm_major {z B : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) (hB : 0 < B)
    (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x β : ℝ) (r : ℤ) (q : ℕ),
      3 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B → IsCoprime r (q : ℤ) →
      |β| ≤ (Real.log x) ^ B / x →
      ‖expSum (z : ℂ) x ((r : ℝ) / (q : ℝ) + β) -
        ∑ j ∈ Finset.range J, majorArcCoeff z q j * logOscIntegral (z - 1 - (j : ℝ)) x β‖ ≤
        C * x * (Real.log x) ^ (-(J : ℝ) - 1 + z + 2 * B) := by
  obtain ⟨C, hC, hstrong⟩ := thm_major_strong hz0 hz1 hB J hJ
  refine ⟨C, hC, fun x β r q hx3 hq1 hqB hcop hβ ↦ ?_⟩
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx3)
  have hpow : (Real.log x) ^ (z - 1 - (J : ℝ) + B) ≤
      (Real.log x) ^ (-(J : ℝ) - 1 + z + 2 * B) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  exact (hstrong x β r q hx3 hq1 hqB hcop hβ).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))

end Papers.arxiv_2608_07198

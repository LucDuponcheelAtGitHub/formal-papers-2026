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

public import Papers.arxiv_2608_07198.MajorArcSmoothTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2608_07198.AnalyticKernelTools

/-!
# Principal-Character Expansion for Major Arcs at $\beta = 0$

Implements the four-step Selberg–Delange, Taylor-expansion, moment-completion, and re-indexing
asymptotic for the principal character contribution $T_0$ in Proposition 5.9(ii) (`prop:beta0`)
of Nicolas Robles, "Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).
-/

public section

namespace Papers.arxiv_2608_07198

open AnalyticNumberTheory Complex Finset Real

private noncomputable def princMain1 (z : ℝ) (q J₁ : ℕ) (x : ℝ) (A : Finset ℕ) : ℂ :=
  ((q.totient : ℂ)⁻¹) *
    ∑ a ∈ A, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
      ((x / (a : ℝ) : ℂ) * ∑ j' ∈ Finset.range J₁,
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          ((Real.log (x / (a : ℝ)) : ℂ) ^ ((z : ℂ) - 1 - (j' : ℂ))))

private noncomputable def princMain2 (z : ℝ) (q J₁ I : ℕ) (x : ℝ) (A : Finset ℕ) : ℂ :=
  ((q.totient : ℂ)⁻¹) * (x : ℂ) *
    ∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I,
      selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
        ((realChoose (z - 1 - (j' : ℝ)) i : ℝ) : ℂ) * (-1 : ℂ) ^ i *
        (((Real.log x) ^ (z - 1 - (j' : ℝ) - (i : ℝ)) : ℝ) : ℂ) *
        ∑ a ∈ A, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          ((Real.log (a : ℝ) : ℂ) ^ i) / (a : ℂ)

private noncomputable def princMain3 (z : ℝ) (q J₁ I : ℕ) (x : ℝ) : ℂ :=
  ((q.totient : ℂ)⁻¹) * (x : ℂ) *
    ∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I,
      selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
        ((realChoose (z - 1 - (j' : ℝ)) i : ℝ) : ℂ) * (-1 : ℂ) ^ i *
        (((Real.log x) ^ (z - 1 - (j' : ℝ) - (i : ℝ)) : ℝ) : ℂ) *
        localLogMoment z q i

private lemma princ_step1_sd {z B : ℝ} (hz : |z| ≤ 1) (hz_hi : z < 1)
    {J J₁ : ℕ} (hJ₁_B : (J : ℝ) + 2 * B + 2 ≤ (J₁ : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ),
      9 ≤ x → Real.exp (Real.sqrt (Real.log x)) ≤ Real.sqrt x →
      1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      let x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
      let A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
      ‖((q.totient : ℂ)⁻¹) *
          (∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
            charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ))) -
        princMain1 z q J₁ x A_lo‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
  have hw : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  obtain ⟨C_SD, hC_SD, _, hSD⟩ :=
    prop_LSD (c₀ := 1 / 4) (δ := 1) (by norm_num) zero_lt_one le_rfl J₁
  obtain ⟨K12, hK12_pos, hK12⟩ := exists_pow_omega_le (C := 12) (by norm_num) zero_lt_one
  refine ⟨C_SD * (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * K12,
    mul_pos (mul_pos hC_SD (Real.rpow_pos_of_pos zero_lt_two _)) hK12_pos,
    fun x q hx9 hx1_le_sq hq1 hqB ↦ ?_⟩
  dsimp only
  set x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
  set A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9])
      (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hx1_pos : 0 < x₁ := Real.exp_pos _
  have hP := lem_propertyP hz q hq1
  have hM1 : (1 : ℝ) ≤ (3 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
  have ha_bd : ∀ n : ℕ, 1 ≤ n → ‖coprimeDivisorCoeff z q n‖ ≤ 1 := fun n _ ↦ by
    rw [coprimeDivisorCoeff_def]; split_ifs
    · exact norm_generalizedDivisor_le_one hz n
    · rw [norm_zero]; exact zero_le_one
  have hAlo_spec : ∀ a ∈ A_lo, 1 ≤ a ∧ rad a ∣ q := fun a ha ↦
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
  have hsub : ((q.totient : ℂ)⁻¹) *
        (∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ))) -
        princMain1 z q J₁ x A_lo =
      ((q.totient : ℂ)⁻¹) *
        ∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          (charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ)) -
            (x / (a : ℝ) : ℂ) * ∑ j' ∈ Finset.range J₁,
              selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
                ((Real.log (x / (a : ℝ)) : ℂ) ^ ((z : ℂ) - 1 - (j' : ℂ)))) := by
    rw [princMain1, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_bd :
      ‖∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          (charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ)) -
            (x / (a : ℝ) : ℂ) * ∑ j' ∈ Finset.range J₁,
              selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
                ((Real.log (x / (a : ℝ)) : ℂ) ^ ((z : ℂ) - 1 - (j' : ℂ))))‖ ≤
        ((q : ℝ) * (C_SD * (3 : ℝ) ^ q.primeFactors.card * x *
          (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J₁ : ℝ)))) *
          ((q : ℝ) / (q.totient : ℝ)) := by
    calc _ ≤ ∑ a ∈ A_lo, ((q : ℝ) * (C_SD * (3 : ℝ) ^ q.primeFactors.card * x *
            (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J₁ : ℝ)))) * (a : ℝ)⁻¹ :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a ha ↦ by
            have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haI.1
            have hy_ge_sq : Real.sqrt x ≤ x / (a : ℝ) := by
              rw [le_div_iff₀ ha_pos]
              exact (mul_le_mul_of_nonneg_left (((Nat.cast_le.mpr haI.2).trans
                (Nat.floor_le hx1_pos.le)).trans hx1_le_sq) (Real.sqrt_nonneg x)).trans_eq
                  (Real.mul_self_sqrt hx_pos.le)
            have hy3 : 3 ≤ x / (a : ℝ) :=
              ((Real.le_sqrt (by norm_num) hx_pos.le).mpr (by linarith)).trans hy_ge_sq
            have hlog_ge : Real.log x / 2 ≤ Real.log (x / (a : ℝ)) := by
              have := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hy_ge_sq
              rwa [Real.log_sqrt hx_pos.le] at this
            have hsd_a := hSD _ _ (z : ℂ) _ hw hM1 ha_bd hP (x / (a : ℝ)) hy3
            rw [← charTwistedSum_one_eq_coprime, Complex.ofReal_re, Complex.ofReal_div] at hsd_a
            have hly_pow : (Real.log (x / (a : ℝ))) ^ (z - 1 - (J₁ : ℝ)) ≤
                (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J₁ : ℝ)) := by
              refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlog_ge (by linarith)).trans_eq ?_
              rw [Real.div_rpow hL_pos.le zero_le_two, div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, mul_comm]; congr 2; ring
            rw [norm_mul, norm_mul]
            calc ‖generalizedDivisor (z : ℂ) a‖ * ‖(ZMod.intRamanujanSum q (a : ℤ) : ℂ)‖ *
                  ‖charTwistedSum z 1 (x / (a : ℝ)) - _‖
                ≤ 1 * (q : ℝ) * (C_SD * (3 : ℝ) ^ q.primeFactors.card * (x / (a : ℝ)) *
                    ((2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J₁ : ℝ)))) := by
                  gcongr
                  · exact norm_generalizedDivisor_le_one hz a
                  · exact norm_intRamanujanSum_le_q a
                  · exact hsd_a.trans (mul_le_mul_of_nonneg_left hly_pow (by positivity))
              _ = _ := by ring
      _ = _ * ∑ a ∈ A_lo, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rad_inv_le_div_totient hq1 A_lo hAlo_spec)
          (by positivity)
  have hq_rat : ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (3 : ℝ) ^ q.primeFactors.card ≤
      (12 : ℝ) ^ q.primeFactors.card := by
    have h4 : ((2 : ℝ) ^ q.primeFactors.card) ^ 2 = (4 : ℝ) ^ q.primeFactors.card := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc _ ≤ ((2 : ℝ) ^ q.primeFactors.card) ^ 2 * (3 : ℝ) ^ q.primeFactors.card := by
          gcongr; exact div_totient_le_two_pow_omega hq1
      _ = (4 : ℝ) ^ q.primeFactors.card * (3 : ℝ) ^ q.primeFactors.card := by rw [h4]
      _ = (12 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
  have hK12_q : (12 : ℝ) ^ q.primeFactors.card ≤ K12 * (q : ℝ) := by
    simpa [Real.rpow_one] using hK12 q hq1
  have hq2_le : (q : ℝ) ^ 2 * (Real.log x) ^ (z - 1 - (J₁ : ℝ)) ≤
      (Real.log x) ^ (z - 1 - (J : ℝ)) := by
    have hq2 : (q : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * B) := by
      calc (q : ℝ) ^ 2 = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ ((Real.log x) ^ B) ^ (2 : ℝ) := Real.rpow_le_rpow hq_pos.le hqB (by norm_num)
        _ = (Real.log x) ^ (2 * B) := by rw [← Real.rpow_mul hL_pos.le]; ring_nf
    calc _ ≤ (Real.log x) ^ (2 * B) * (Real.log x) ^ (z - 1 - (J₁ : ℝ)) := by gcongr
      _ = (Real.log x) ^ (2 * B + (z - 1 - (J₁ : ℝ))) := (Real.rpow_add hL_pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  calc ((q.totient : ℝ))⁻¹ * ‖∑ a ∈ A_lo, _‖
      ≤ C_SD * (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) *
          (((q : ℝ) / (q.totient : ℝ)) ^ 2 * (3 : ℝ) ^ q.primeFactors.card) *
          x * (Real.log x) ^ (z - 1 - (J₁ : ℝ)) :=
        (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring)
    _ ≤ C_SD * (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * (K12 * (q : ℝ) ^ 2) *
          x * (Real.log x) ^ (z - 1 - (J₁ : ℝ)) := by
        have h1 : ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (3 : ℝ) ^ q.primeFactors.card ≤
            K12 * (q : ℝ) ^ 2 :=
          hq_rat.trans (hK12_q.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK12_pos.le))
        gcongr
    _ = C_SD * (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * K12 * x *
          ((q : ℝ) ^ 2 * (Real.log x) ^ (z - 1 - (J₁ : ℝ))) := by ring
    _ ≤ C_SD * (2 : ℝ) ^ ((J₁ : ℝ) + 1 - z) * K12 * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
        gcongr

private lemma princ_step2_taylor {z B : ℝ} (hz : |z| ≤ 1)
    {J J₁ I : ℕ} (hI_pos : 1 ≤ I) (hI_B : (J : ℝ) + 2 * B + 1 ≤ (I : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (q : ℕ),
      9 ≤ x → 4 ≤ Real.sqrt (Real.log x) → Real.exp (Real.sqrt (Real.log x)) ≤ Real.sqrt x →
      1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      let x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
      let A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
      ‖princMain1 z q J₁ x A_lo - princMain2 z q J₁ I x A_lo‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
  have hw : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  choose Cμ hCμ_pos hCμ_bd using fun j' : ℕ ↦
    exists_norm_selbergDelangeMu_le (c₀ := 1 / 4) (δ := 1) (by norm_num) zero_lt_one le_rfl j'
  choose Ctay hCtay_pos hCtay_bd using fun j' : ℕ ↦
    exists_rpow_one_sub_taylor_bound (z - 1 - (j' : ℝ)) hI_pos
  obtain ⟨K12, hK12_pos, hK12⟩ := exists_pow_omega_le (C := 12) (by norm_num) zero_lt_one
  let M_tay : ℝ := ∑ j' ∈ Finset.range J₁, Cμ j' * Ctay j'
  have hM_tay_nn : 0 ≤ M_tay := Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (hCμ_pos j').le (hCtay_pos j').le
  refine ⟨M_tay * ((I.factorial : ℝ) * (4 : ℝ) ^ I) * K12, by positivity,
    fun x q hx9 hsq4 hx1_le_sq hq1 hqB ↦ ?_⟩
  dsimp only
  set x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
  set A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9])
      (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hx1_pos : 0 < x₁ := Real.exp_pos _
  have hP := lem_propertyP hz q hq1
  have hK12_q : (12 : ℝ) ^ q.primeFactors.card ≤ K12 * (q : ℝ) := by
    simpa [Real.rpow_one] using hK12 q hq1
  have hq_fac := inv_totient_mul_twelve_pow_le hq1 hK12_q hL_pos hqB
  have hAlo_spec : ∀ a ∈ A_lo, 1 ≤ a ∧ rad a ∣ q := fun a ha ↦
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
  let w_a : ℕ → ℂ := fun a ↦
    generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) / (a : ℂ)
  have hMain1_rw : princMain1 z q J₁ x A_lo = ((q.totient : ℂ)⁻¹) * (x : ℂ) *
      ∑ j' ∈ Finset.range J₁,
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ A_lo, w_a a *
            (((1 - Real.log (a : ℝ) / Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) := by
    rw [princMain1]
    have hterm : ∀ a ∈ A_lo,
        generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          ((x / (a : ℝ) : ℂ) * ∑ j' ∈ Finset.range J₁,
            selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
              ((Real.log (x / (a : ℝ)) : ℂ) ^ ((z : ℂ) - 1 - (j' : ℂ)))) =
          (x : ℂ) * ∑ j' ∈ Finset.range J₁,
            selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
              (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
              (w_a a *
                (((1 - Real.log (a : ℝ) / Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ)) := by
      intro a ha
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haI.1
      have hy_ge_sq : Real.sqrt x ≤ x / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        exact (mul_le_mul_of_nonneg_left (((Nat.cast_le.mpr haI.2).trans
          (Nat.floor_le hx1_pos.le)).trans hx1_le_sq) (Real.sqrt_nonneg x)).trans_eq
            (Real.mul_self_sqrt hx_pos.le)
      have hlog_y_pos : 0 < Real.log (x / (a : ℝ)) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hy_ge_sq
        rw [Real.log_sqrt hx_pos.le] at h1; linarith
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hcp : ((Real.log (x / (a : ℝ)) : ℂ) ^ ((z : ℂ) - 1 - (j' : ℂ))) =
          (((Real.log (x / (a : ℝ))) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) := by
        rw [show (z : ℂ) - 1 - (j' : ℂ) = ((z - 1 - (j' : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow hlog_y_pos.le]
      have hlog_eq : Real.log (x / (a : ℝ)) = Real.log x * (1 - Real.log (a : ℝ) / Real.log x) := by
        rw [Real.log_div hx_pos.ne' ha_pos.ne']; field_simp [hL_pos.ne']
      have hbase_pos : 0 < 1 - Real.log (a : ℝ) / Real.log x :=
        pos_of_mul_pos_right (hlog_eq ▸ hlog_y_pos) hL_pos.le
      rw [hcp, hlog_eq, Real.mul_rpow hL_pos.le hbase_pos.le, Complex.ofReal_mul]
      dsimp only [w_a]; simp only [Complex.ofReal_natCast]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hMain2_rw : princMain2 z q J₁ I x A_lo = ((q.totient : ℂ)⁻¹) * (x : ℂ) *
      ∑ j' ∈ Finset.range J₁,
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ A_lo, w_a a *
            ((∑ i ∈ Finset.range I,
              realChoose (z - 1 - (j' : ℝ)) i *
                (-(Real.log (a : ℝ) / Real.log x)) ^ i : ℝ) : ℂ) := by
    rw [princMain2]; congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hinner : (∑ a ∈ A_lo, w_a a *
          ((∑ i ∈ Finset.range I, realChoose (z - 1 - (j' : ℝ)) i *
            (-(Real.log (a : ℝ) / Real.log x)) ^ i : ℝ) : ℂ)) =
        ∑ i ∈ Finset.range I, ∑ a ∈ A_lo,
          w_a a * ((realChoose (z - 1 - (j' : ℝ)) i *
            (-(Real.log (a : ℝ) / Real.log x)) ^ i : ℝ) : ℂ) := by
      have h1 : ∀ a ∈ A_lo, w_a a * ((∑ i ∈ Finset.range I, realChoose (z - 1 - (j' : ℝ)) i *
            (-(Real.log (a : ℝ) / Real.log x)) ^ i : ℝ) : ℂ) =
          ∑ i ∈ Finset.range I, w_a a * ((realChoose (z - 1 - (j' : ℝ)) i *
            (-(Real.log (a : ℝ) / Real.log x)) ^ i : ℝ) : ℂ) := fun a _ ↦ by
        rw [Complex.ofReal_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Real.rpow_sub hL_pos, Real.rpow_natCast, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_div, ← neg_div,
      div_pow, show (-((Real.log (a : ℝ) : ℂ))) ^ i = (-1 : ℂ) ^ i * (Real.log (a : ℝ) : ℂ) ^ i by
        rw [← mul_pow, neg_one_mul]]
    dsimp only [w_a]; ring
  rw [hMain1_rw, hMain2_rw, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul,
    norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  let rem : ℕ → ℕ → ℝ := fun j' a ↦
    (1 - Real.log (a : ℝ) / Real.log x) ^ (z - 1 - (j' : ℝ)) -
      ∑ i ∈ Finset.range I, realChoose (z - 1 - (j' : ℝ)) i *
        (-(Real.log (a : ℝ) / Real.log x)) ^ i
  have hsum_j' :
      ‖∑ j' ∈ Finset.range J₁,
          selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
            ∑ a ∈ A_lo, w_a a * (rem j' a : ℂ)‖ ≤
        M_tay * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) *
          ((I.factorial : ℝ) * (4 : ℝ) ^ I * (4 : ℝ) ^ q.primeFactors.card) *
          (Real.log x) ^ (z - 1 - (I : ℝ))) := by
    calc _ ≤ ∑ j' ∈ Finset.range J₁,
            (Cμ j' * Ctay j') * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) *
              ((I.factorial : ℝ) * (4 : ℝ) ^ I * (4 : ℝ) ^ q.primeFactors.card) *
              (Real.log x) ^ (z - 1 - (I : ℝ))) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j' _ ↦ by
            have hCμj_nn : 0 ≤ Cμ j' := (hCμ_pos j').le
            have hCtayj_nn : 0 ≤ Ctay j' := (hCtay_pos j').le
            rw [norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)]
            have hμ := hCμ_bd j' _ _ _ _ hw hP.toHasPropertyP
            have hL_j' : (Real.log x) ^ (z - 1 - (j' : ℝ)) ≤ (Real.log x) ^ (z - 1) :=
              Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith [Nat.cast_nonneg (α := ℝ) j'])
            have hinner_a : ‖∑ a ∈ A_lo, w_a a * (rem j' a : ℂ)‖ ≤
                Ctay j' * (q : ℝ) * (Real.log x) ^ (-(I : ℝ)) *
                  ((I.factorial : ℝ) * (4 : ℝ) ^ I * (4 : ℝ) ^ q.primeFactors.card) := by
              calc _ ≤ ∑ a ∈ A_lo, (Ctay j' * (q : ℝ) * (Real.log x) ^ (-(I : ℝ))) *
                      ((Real.log (a : ℝ)) ^ I / (a : ℝ)) :=
                    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a ha ↦ by
                      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
                      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haI.1
                      have hu0 : 0 ≤ Real.log (a : ℝ) / Real.log x :=
                        div_nonneg (Real.log_nonneg (by exact_mod_cast haI.1)) hL_pos.le
                      have hu1 : Real.log (a : ℝ) / Real.log x ≤ 1 / 2 := by
                        have hlog_a : Real.log (a : ℝ) ≤ Real.sqrt (Real.log x) := by
                          simpa [x₁, Real.log_exp] using Real.log_le_log ha_pos
                            ((Nat.cast_le.mpr haI.2).trans (Nat.floor_le hx1_pos.le))
                        rw [div_le_iff₀ hL_pos]
                        have hsq_half : Real.sqrt (Real.log x) ≤ Real.log x / 2 := by
                          rw [Real.sqrt_le_left (by linarith)]
                          have : (4 : ℝ) ^ 2 ≤ (Real.sqrt (Real.log x)) ^ 2 := by nlinarith
                          rw [Real.sq_sqrt hL_pos.le] at this; nlinarith
                        linarith
                      dsimp only [w_a]
                      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
                        Real.norm_eq_abs]
                      calc _ ≤ 1 * (q : ℝ) / (a : ℝ) *
                            (Ctay j' * (Real.log (a : ℝ) / Real.log x) ^ I) := by
                            gcongr
                            · exact norm_generalizedDivisor_le_one hz a
                            · exact norm_intRamanujanSum_le_q a
                            · exact hCtay_bd j' _ hu0 hu1
                        _ = _ := by
                            rw [div_pow, Real.rpow_neg hL_pos.le, Real.rpow_natCast]; ring
                _ = _ * ∑ a ∈ A_lo, (Real.log (a : ℝ)) ^ I / (a : ℝ) := (Finset.mul_sum _ _ _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left
                    (sum_rad_log_pow_div_le hq1 I A_lo hAlo_spec) (by positivity)
            have hpow_add : (Real.log x) ^ (z - 1) * (Real.log x) ^ (-(I : ℝ)) =
                (Real.log x) ^ (z - 1 - (I : ℝ)) := by
              rw [← Real.rpow_add hL_pos]; congr 1
            have h12_mul := mul_le_mul hμ hL_j' (Real.rpow_nonneg hL_pos.le _) (by positivity)
            have h123 := mul_le_mul h12_mul hinner_a (norm_nonneg _) (by positivity)
            exact h123.trans_eq (by rw [← hpow_add]; ring)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsum_eq : (∑ j' ∈ Finset.range J₁,
        (selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ A_lo, w_a a *
            (((1 - Real.log (a : ℝ) / Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) -
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ A_lo, w_a a *
            ((∑ i ∈ Finset.range I, realChoose (z - 1 - (j' : ℝ)) i *
              (-(Real.log (a : ℝ) / Real.log x)) ^ i : ℝ) : ℂ))) =
      ∑ j' ∈ Finset.range J₁,
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          (((Real.log x) ^ (z - 1 - (j' : ℝ)) : ℝ) : ℂ) *
          ∑ a ∈ A_lo, w_a a * (rem j' a : ℂ) := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
      dsimp only [rem]; rw [Complex.ofReal_sub]; ring
  rw [hsum_eq]
  have hpow_I : (Real.log x) ^ (2 * B) * (Real.log x) ^ (z - 1 - (I : ℝ)) ≤
      (Real.log x) ^ (z - 1 - (J : ℝ)) := by
    rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  calc ((q.totient : ℝ))⁻¹ * x * ‖∑ j' ∈ Finset.range J₁, _‖
      ≤ M_tay * ((I.factorial : ℝ) * (4 : ℝ) ^ I) *
          (((q.totient : ℝ))⁻¹ * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) *
            (4 : ℝ) ^ q.primeFactors.card)) * x * (Real.log x) ^ (z - 1 - (I : ℝ)) :=
        (mul_le_mul_of_nonneg_left hsum_j' (by positivity)).trans_eq (by ring)
    _ ≤ M_tay * ((I.factorial : ℝ) * (4 : ℝ) ^ I) * (K12 * (Real.log x) ^ (2 * B)) *
          x * (Real.log x) ^ (z - 1 - (I : ℝ)) := by gcongr
    _ = M_tay * ((I.factorial : ℝ) * (4 : ℝ) ^ I) * K12 * x *
          ((Real.log x) ^ (2 * B) * (Real.log x) ^ (z - 1 - (I : ℝ))) := by ring
    _ ≤ M_tay * ((I.factorial : ℝ) * (4 : ℝ) ^ I) * K12 * x *
          (Real.log x) ^ (z - 1 - (J : ℝ)) := by gcongr

private lemma princ_step3_complete {z B : ℝ} (hz : |z| ≤ 1) (hz_lo : -1 < z) (hz_hi : z < 1)
    (hB : 0 < B) (J J₁ I : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (q : ℕ),
      3 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      let x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
      let A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
      ‖princMain2 z q J₁ I x A_lo - princMain3 z q J₁ I x‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
  have hw : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  choose Cμ hCμ_pos hCμ_bd using fun j' : ℕ ↦
    exists_norm_selbergDelangeMu_le (c₀ := 1 / 4) (δ := 1) (by norm_num) zero_lt_one le_rfl j'
  obtain ⟨K12, hK12_pos, hK12⟩ := exists_pow_omega_le (C := 12) (by norm_num) zero_lt_one
  obtain ⟨E_qtr, hE_qtr_pos, hE_qtr⟩ := real_log_rpow_le_exp_sqrt (c := 1 / 4) (by norm_num)
    (3 * B + (J : ℝ) + 2)
  let M_comp : ℝ := ∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I,
    Cμ j' * |realChoose (z - 1 - (j' : ℝ)) i| * ((i.factorial : ℝ) * (4 : ℝ) ^ i)
  have hM_comp_nn : 0 ≤ M_comp := Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun i _ ↦ by
    have := (hCμ_pos j').le; positivity
  refine ⟨M_comp * K12 * E_qtr, by positivity, fun x q hx3 hq1 hqB ↦ ?_⟩
  dsimp only
  set x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
  set A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx3)
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hx1_ge1 : 1 ≤ x₁ := Real.one_le_exp (Real.sqrt_nonneg _)
  have hP := lem_propertyP hz q hq1
  have hK12_q : (12 : ℝ) ^ q.primeFactors.card ≤ K12 * (q : ℝ) := by
    simpa [Real.rpow_one] using hK12 q hq1
  have hq_fac := inv_totient_mul_twelve_pow_le hq1 hK12_q hL_pos hqB
  have hsub : princMain2 z q J₁ I x A_lo - princMain3 z q J₁ I x =
      -(((q.totient : ℂ)⁻¹) * (x : ℂ) *
        ∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I,
          selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            ((realChoose (z - 1 - (j' : ℝ)) i : ℝ) : ℂ) * (-1 : ℂ) ^ i *
            (((Real.log x) ^ (z - 1 - (j' : ℝ) - (i : ℝ)) : ℝ) : ℂ) *
            (localLogMoment z q i -
              ∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
                ((Real.log (a : ℝ) : ℂ) ^ i) / (a : ℂ))) := by
    rw [princMain2, princMain3, ← mul_sub, ← mul_neg]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, norm_neg, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hx_pos.le]
  have hsum_bd :
      ‖∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I,
          selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
            ((realChoose (z - 1 - (j' : ℝ)) i : ℝ) : ℂ) * (-1 : ℂ) ^ i *
            (((Real.log x) ^ (z - 1 - (j' : ℝ) - (i : ℝ)) : ℝ) : ℂ) *
            (localLogMoment z q i -
              ∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
                ((Real.log (a : ℝ) : ℂ) ^ i) / (a : ℂ))‖ ≤
        M_comp * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) * (4 : ℝ) ^ q.primeFactors.card *
          x₁ ^ (-(1 / 4 : ℝ))) := by
    calc _ ≤ ∑ j' ∈ Finset.range J₁, ∑ i ∈ Finset.range I,
            (Cμ j' * |realChoose (z - 1 - (j' : ℝ)) i| * ((i.factorial : ℝ) * (4 : ℝ) ^ i)) *
              ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) * (4 : ℝ) ^ q.primeFactors.card *
                x₁ ^ (-(1 / 4 : ℝ))) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j' _ ↦
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
              have hCμj_nn : 0 ≤ Cμ j' := (hCμ_pos j').le
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
                mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)]
              have hμ := hCμ_bd j' _ _ _ _ hw hP.toHasPropertyP
              have hlog_le1 : (Real.log x) ^ (z - 1 - (j' : ℝ) - (i : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hL_gt1.le
                  (by linarith [Nat.cast_nonneg (α := ℝ) j', Nat.cast_nonneg (α := ℝ) i])
              have hmom := norm_localLogMoment_sub_trunc_le hz hq1 i hx1_ge1
              have h1 :=
                mul_le_mul_of_nonneg_right hμ (abs_nonneg (realChoose (z - 1 - (j' : ℝ)) i))
              have h2 := mul_le_mul h1 hlog_le1 (Real.rpow_nonneg hL_pos.le _) (by positivity)
              have h3 := mul_le_mul h2 hmom (norm_nonneg _) (by positivity)
              exact h3.trans_eq (by ring)
      _ = M_comp * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) * (4 : ℝ) ^ q.primeFactors.card *
            x₁ ^ (-(1 / 4 : ℝ))) := by dsimp only [M_comp]; simp_rw [← Finset.sum_mul]
  have hx1_qtr : x₁ ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
    dsimp only [x₁]; rw [← Real.exp_mul]; congr 1; ring
  have hcancel : (Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)) = 1 := by
    rw [← Real.rpow_add hL_pos, show (J : ℝ) + 1 - z + (z - 1 - (J : ℝ)) = 0 by ring,
      Real.rpow_zero]
  have hpow_cmp : (Real.log x) ^ (2 * B) * (Real.log x) ^ ((J : ℝ) + 1 - z) ≤
      (Real.log x) ^ (3 * B + (J : ℝ) + 2) := by
    rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  calc ((q.totient : ℝ))⁻¹ * x * ‖∑ j' ∈ Finset.range J₁, _‖
      ≤ M_comp * (((q.totient : ℝ))⁻¹ * ((3 : ℝ) ^ q.primeFactors.card * (q : ℝ) *
          (4 : ℝ) ^ q.primeFactors.card)) * x *
          Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
        rw [← hx1_qtr]; exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring)
    _ ≤ M_comp * (K12 * (Real.log x) ^ (2 * B)) * x *
          Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by gcongr
    _ = M_comp * K12 * ((Real.log x) ^ (2 * B) * (Real.log x) ^ ((J : ℝ) + 1 - z) *
          Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) *
          x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
        calc _ = M_comp * K12 * (Real.log x) ^ (2 * B) *
              ((Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) *
              x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by rw [hcancel]; ring
          _ = _ := by ring
    _ ≤ M_comp * K12 * E_qtr * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
        have h1 : (Real.log x) ^ (2 * B) * (Real.log x) ^ ((J : ℝ) + 1 - z) *
            Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) ≤ E_qtr :=
          (mul_le_mul_of_nonneg_right hpow_cmp (Real.exp_pos _).le).trans (hE_qtr x hx3)
        gcongr

private lemma princ_step4_low_eq (z : ℝ) (q J : ℕ) (x : ℝ) :
    ((q.totient : ℂ)⁻¹) * (x : ℂ) *
      (∑ j ∈ Finset.range J, ∑ j' ∈ Finset.range (j + 1),
        selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
          ((realChoose (z - 1 - (j' : ℝ)) (j - j') : ℝ) : ℂ) * (-1 : ℂ) ^ (j - j') *
          (((Real.log x) ^ (z - 1 - (j' : ℝ) - ((j - j' : ℕ) : ℝ)) : ℝ) : ℂ) *
          localLogMoment z q (j - j')) =
      (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ) := by
  rw [mul_comm ((q.totient : ℂ)⁻¹) (x : ℂ), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majorArcTheta_def, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j' hj' ↦ ?_
  have hexp : z - 1 - (j' : ℝ) - ((j - j' : ℕ) : ℝ) = z - 1 - (j : ℝ) := by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))]; ring
  rw [hexp]; ring

private lemma princ_step4_reindex {z : ℝ} (hz : |z| ≤ 1)
    {J J₁ I : ℕ} (hJJ₁ : J ≤ J₁) (hJI : J ≤ I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (q : ℕ), 3 ≤ x → 1 ≤ q →
      ‖princMain3 z q J₁ I x - (x : ℂ) * ∑ j ∈ Finset.range J,
          majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ)‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
  have hw : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  choose Cμ hCμ_pos hCμ_bd using fun j' : ℕ ↦
    exists_norm_selbergDelangeMu_le (c₀ := 1 / 4) (δ := 1) (by norm_num) zero_lt_one le_rfl j'
  obtain ⟨K24, hK24_pos, hK24⟩ := exists_pow_omega_le (C := 24) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2)
  let S_hi : Finset (ℕ × ℕ) :=
    (Finset.range J₁ ×ˢ Finset.range I).filter (fun p ↦ J ≤ p.1 + p.2)
  let M_hi : ℝ := ∑ p ∈ S_hi,
    Cμ p.1 * |realChoose (z - 1 - (p.1 : ℝ)) p.2| *
      ((p.2.factorial : ℝ) * (1 / 4 : ℝ) ^ (-(p.2 : ℤ)))
  have hM_hi_nn : 0 ≤ M_hi := Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (hCμ_pos p.1).le (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _))
  refine ⟨M_hi * K24, mul_nonneg hM_hi_nn hK24_pos.le, fun x q hx3 hq1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx3)
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hP := lem_propertyP hz q hq1
  let F : ℕ → ℕ → ℂ := fun j' i ↦
    selbergDelangeMu (coprimeEulerCorrection z q) (z : ℂ) j' *
      ((realChoose (z - 1 - (j' : ℝ)) i : ℝ) : ℂ) * (-1 : ℂ) ^ i *
      (((Real.log x) ^ (z - 1 - (j' : ℝ) - (i : ℝ)) : ℝ) : ℂ) * localLogMoment z q i
  have hsub : princMain3 z q J₁ I x - (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ) =
      ((q.totient : ℂ)⁻¹) * (x : ℂ) * ∑ p ∈ S_hi, F p.1 p.2 := by
    rw [princMain3, pair_sum_split hJJ₁ hJI F, mul_add, princ_step4_low_eq, add_sub_cancel_left]
  rw [hsub, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hx_pos.le]
  have hLr_nn : 0 ≤ (Real.log x) ^ (z - 1 - (J : ℝ)) := Real.rpow_nonneg hL_pos.le _
  have hhi_bd :
      ‖∑ p ∈ S_hi, F p.1 p.2‖ ≤
        M_hi * ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) *
          (Real.log x) ^ (z - 1 - (J : ℝ))) := by
    calc _ ≤ ∑ p ∈ S_hi,
            (Cμ p.1 * |realChoose (z - 1 - (p.1 : ℝ)) p.2| *
              ((p.2.factorial : ℝ) * (1 / 4 : ℝ) ^ (-(p.2 : ℤ)))) *
              ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) *
                (Real.log x) ^ (z - 1 - (J : ℝ))) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun p hp ↦ by
            have hCμp_nn : 0 ≤ Cμ p.1 := (hCμ_pos p.1).le
            have hJle : (J : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hp).2
            dsimp only [F]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
              mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _), localLogMoment_def, norm_mul,
              norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have hμ := hCμ_bd p.1 _ _ _ _ hw hP.toHasPropertyP
            have hSig := norm_iteratedDeriv_localModulusSeries_one_le hz hq1 p.2
              (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
            have hL_le : (Real.log x) ^ (z - 1 - (p.1 : ℝ) - (p.2 : ℝ)) ≤
                (Real.log x) ^ (z - 1 - (J : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
            have h12 : (3 : ℝ) ^ q.primeFactors.card * (4 : ℝ) ^ q.primeFactors.card =
                (12 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
            have h1 :=
              mul_le_mul_of_nonneg_right hμ (abs_nonneg (realChoose (z - 1 - (p.1 : ℝ)) p.2))
            have h1_nn : 0 ≤ Cμ p.1 * (3 : ℝ) ^ q.primeFactors.card *
                |realChoose (z - 1 - (p.1 : ℝ)) p.2| :=
              mul_nonneg (mul_nonneg hCμp_nn (pow_nonneg (by norm_num) _)) (abs_nonneg _)
            have h2 := mul_le_mul h1 hL_le (Real.rpow_nonneg hL_pos.le _) h1_nn
            have h3 := mul_le_mul h2 hSig (norm_nonneg _) (mul_nonneg h1_nn hLr_nn)
            exact h3.trans_eq (by rw [← h12]; ring)
      _ = M_hi * ((12 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) *
            (Real.log x) ^ (z - 1 - (J : ℝ))) := (Finset.sum_mul _ _ _).symm
  have h24 : (2 : ℝ) ^ q.primeFactors.card * (12 : ℝ) ^ q.primeFactors.card =
      (24 : ℝ) ^ q.primeFactors.card := by rw [← mul_pow]; norm_num
  have hq_le1 : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hq_pos, div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ),
      ← Real.rpow_add hq_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)
  have hstep1 : ((q.totient : ℝ))⁻¹ * x * ‖∑ p ∈ S_hi, F p.1 p.2‖ ≤
      M_hi * ((24 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ)) *
        x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
    rw [← h24]
    have hinv_nn : 0 ≤ (2 : ℝ) ^ q.primeFactors.card / (q : ℝ) * x :=
      mul_nonneg (div_nonneg (pow_nonneg zero_le_two _) hq_pos.le) hx_pos.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (inv_totient_le_two_pow_omega_div hq1)
      hx_pos.le) hhi_bd (norm_nonneg _) hinv_nn).trans_eq (by ring)
  have hstep2 : (24 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ) ≤
      K24 * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ)) := by
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hK24 q hq1) (Real.rpow_nonneg hq_pos.le (1 / 4 : ℝ))) hq_pos.le
    simpa only [mul_assoc, mul_div_assoc] using hmul
  have hstep3 : M_hi * ((24 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ)) ≤
      M_hi * K24 := by
    calc M_hi * ((24 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ))
        ≤ M_hi * (K24 * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep2 hM_hi_nn
      _ = M_hi * K24 * ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ)) := by ring
      _ ≤ M_hi * K24 := mul_le_of_le_one_right (mul_nonneg hM_hi_nn hK24_pos.le) hq_le1
  exact hstep1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep3 hx_pos.le) hLr_nn)

/-- Combined principal-part bound for `prop_beta0_asymptotic`. -/
theorem prop_beta0_large_principal {z B : ℝ} (hz : |z| ≤ 1) (hz_lo : -1 < z) (hz_hi : z < 1)
    (hB : 0 < B) {J J₁ I : ℕ} (hJJ₁ : J ≤ J₁) (hJI : J ≤ I) (hI_pos : 1 ≤ I)
    (hJ₁_B : (J : ℝ) + 2 * B + 2 ≤ (J₁ : ℝ)) (hI_B : (J : ℝ) + 2 * B + 1 ≤ (I : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ),
      9 ≤ x → 4 ≤ Real.sqrt (Real.log x) → Real.exp (Real.sqrt (Real.log x)) ≤ Real.sqrt x →
      1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      let x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
      let A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
      ‖((q.totient : ℂ)⁻¹) *
          (∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
            charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ))) -
        (x : ℂ) * ∑ j ∈ Finset.range J,
          majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ)‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := princ_step1_sd hz hz_hi hJ₁_B
  obtain ⟨C₂, hC₂, h2⟩ := princ_step2_taylor hz hI_pos hI_B
  obtain ⟨C₃, hC₃, h3⟩ := princ_step3_complete hz hz_lo hz_hi hB J J₁ I
  obtain ⟨C₄, hC₄, h4⟩ := princ_step4_reindex hz hJJ₁ hJI
  refine ⟨C₁ + C₂ + C₃ + C₄, by linarith, fun x q hx9 hsq4 hx1_le_sq hq1 hqB ↦ ?_⟩
  dsimp only
  set x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
  set A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
  have hdecomp : ((q.totient : ℂ)⁻¹) *
        (∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ))) -
      (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ) =
      (((q.totient : ℂ)⁻¹) *
        (∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
          charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ))) -
        princMain1 z q J₁ x A_lo) +
      ((princMain1 z q J₁ x A_lo - princMain2 z q J₁ I x A_lo) +
      ((princMain2 z q J₁ I x A_lo - princMain3 z q J₁ I x) +
      (princMain3 z q J₁ I x - (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ)))) := by ring
  rw [hdecomp]
  have hb1 := h1 x q hx9 hx1_le_sq hq1 hqB
  have hb2 := h2 x q hx9 hsq4 hx1_le_sq hq1 hqB
  have hb3 := h3 x q (by linarith) hq1 hqB
  have hb4 := h4 x q (by linarith) hq1
  refine ((norm_add_le _ _).trans <| add_le_add hb1 <|
    (norm_add_le _ _).trans <| add_le_add hb2 <|
    (norm_add_le _ _).trans <| add_le_add hb3 hb4).trans ?_
  linarith

end Papers.arxiv_2608_07198

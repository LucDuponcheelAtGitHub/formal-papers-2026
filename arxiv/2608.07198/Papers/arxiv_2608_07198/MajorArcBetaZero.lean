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

public import Papers.arxiv_2608_07198.SelbergDelangeInput

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2608_07198.AnalyticKernelTools
import Papers.arxiv_2608_07198.ArithAppTools
import Papers.arxiv_2608_07198.MajorArcPrincipal
import Papers.arxiv_2608_07198.SiegelWalfiszTwist

/-!
# Major-Arc Expansion at $\beta = 0$

Formalizes Proposition 5.9(ii) (`prop:beta0`) of Nicolas Robles, "Heath-Brown identities for
fractional powers of $\zeta$" (`arXiv:2608.07198`): for fixed real $z$ with $0 < |z| < 1$,
$B > 0$, and $J \ge 1$, the arithmetic-progression exponential sum
$$T(x; r, q) = \sum_{1 \le n \le x} d_z(n) e(rn/q)$$
satisfies
$$T(x; r, q) = x \sum_{j = 0}^{J - 1} \theta_j(z, q) (\log x)^{z - 1 - j}
  + O_{z, B, J}\big(x (\log x)^{z - 1 - J}\big)$$
uniformly for $x \ge 3$, $1 \le q \le (\log x)^B$, and $(r, q) = 1$.
-/

public section

namespace Papers.arxiv_2608_07198

open AnalyticNumberTheory Complex Finset Real

/-- Arithmetic-progression exponential sum $T(x; r, q) = \sum_{1 \le n \le x} d_z(n) e(rn/q)$. -/
noncomputable def apExpSum (z : ℝ) (r : ℤ) (q : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ))

/-- Definitional equality for `apExpSum`. -/
theorem apExpSum_def (z : ℝ) (r : ℤ) (q : ℕ) (x : ℝ) :
    apExpSum z r q x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ)) := by
  rfl

/-- Trivial bound $\|T(x; r, q)\| \le x$ for $|z| \le 1$ and $0 \le x$. -/
theorem norm_apExpSum_le {z : ℝ} (hz : |z| ≤ 1) (r : ℤ) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖apExpSum z r q x‖ ≤ x := by
  rw [apExpSum_def]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖generalizedDivisor (z : ℂ) n * CircleMethod.stdExp (((r : ℝ) * (n : ℝ)) / (q : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
        exact norm_generalizedDivisor_le_one hz n
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

/-- Proposition `prop:beta0`(ii): asymptotic expansion of $T(x; r, q)$ at $\beta = 0$ for
$0 < |z| < 1$, $B > 0$, $J \ge 1$, $x \ge 3$, $1 \le q \le (\log x)^B$, and $(r, q) = 1$. -/
theorem prop_beta0_asymptotic {z B : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) (hB : 0 < B) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (r : ℤ) (q : ℕ),
      3 ≤ x → 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B → IsCoprime r (q : ℤ) →
      ‖apExpSum z r q x -
        (x : ℂ) * ∑ j ∈ Finset.range J,
          majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ)‖ ≤
        C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
  classical
  have hz : |z| ≤ 1 := hz1.le
  have hz_lo : -1 < z := (abs_lt.mp hz1).1
  have hz_hi : z < 1 := (abs_lt.mp hz1).2
  let J₁ : ℕ := J + ⌈2 * B⌉₊ + 2
  let I : ℕ := 2 * J₁
  let A' : ℝ := (J : ℝ) + 2 + 2 * B
  obtain ⟨x₀, hx₀9, hx₀⟩ := exists_x0_major_beta0 B
  obtain ⟨C_SW, hC_SW, hSW⟩ := prop_SW_charTwistedSum hz0 hz (A := A')
    (by dsimp only [A']; positivity) (by linarith : 0 < B + 1)
  obtain ⟨K4, hK4_pos, hK4⟩ := exists_pow_omega_le (C := 4) (by norm_num) zero_lt_one
  obtain ⟨E_half, hE_half_pos, hE_half⟩ := real_log_rpow_le_exp_sqrt (c := 1 / 2) (by norm_num)
    (3 * B + (J : ℝ) + 2)
  obtain ⟨C_princ, hC_princ_pos, hPrinc⟩ := prop_beta0_large_principal hz hz_lo hz_hi hB
    (J := J) (J₁ := J₁) (I := I) (by dsimp only [J₁]; omega) (by dsimp only [I, J₁]; omega)
    (by dsimp only [I, J₁]; omega)
    (by dsimp only [J₁]; push_cast; linarith [Nat.le_ceil (2 * B)])
    (by dsimp only [I, J₁]; push_cast; linarith [Nat.le_ceil (2 * B)])
  choose Cθ hCθ_pos hCθ_bd using fun j : ℕ ↦
    exists_norm_majorArcTheta_le hz1 j (by norm_num : (0 : ℝ) < 1 / 2)
  let C_tail : ℝ := K4 * E_half
  let C_T1 : ℝ := C_SW * (2 : ℝ) ^ A'
  let C_large : ℝ := C_tail + C_T1 + C_princ
  let C_small : ℝ := (1 + ∑ j ∈ Finset.range J, Cθ j) * (Real.log x₀) ^ ((J : ℝ) + 1 - z)
  let C : ℝ := max C_large C_small
  have hC_pos : 0 < C := by
    have h1 : 0 < C_tail := mul_pos hK4_pos hE_half_pos
    have h2 : 0 ≤ C_T1 := mul_nonneg hC_SW.le (Real.rpow_nonneg zero_le_two _)
    exact lt_of_lt_of_le (by dsimp only [C_large]; linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x r q hx3 hq1 hqB hcop ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hx_pos : 0 < x := by linarith
  have hL_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx3)
  have hL_pos : 0 < Real.log x := zero_lt_one.trans hL_gt1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  -- Compact range 3 ≤ x < x₀
  by_cases hsmall : x < x₀
  · have hθ_sum : ‖(x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ)‖ ≤
        (∑ j ∈ Finset.range J, Cθ j) * x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_)
        hx_pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)]
      have hθj := (hCθ_bd j q hq1).trans (mul_le_of_le_one_right (hCθ_pos j).le
        (Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)))
      have hpow : (Real.log x) ^ (z - 1 - (j : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL_gt1.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact (mul_le_mul hθj hpow (Real.rpow_nonneg hL_pos.le _) (hCθ_pos j).le).trans_eq (mul_one _)
    have hL_pow : (Real.log x) ^ ((J : ℝ) + 1 - z) ≤ (Real.log x₀) ^ ((J : ℝ) + 1 - z) :=
      Real.rpow_le_rpow hL_pos.le (Real.log_le_log hx_pos hsmall.le) (by linarith)
    have hcancel : (Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)) = 1 := by
      rw [← Real.rpow_add hL_pos, show (J : ℝ) + 1 - z + (z - 1 - (J : ℝ)) = 0 by ring,
        Real.rpow_zero]
    have hsum_nn : 0 ≤ 1 + ∑ j ∈ Finset.range J, Cθ j :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ (hCθ_pos j).le)
    calc _ ≤ (1 + ∑ j ∈ Finset.range J, Cθ j) * x :=
          (norm_sub_le _ _).trans (by linarith [norm_apExpSum_le hz r q hx_pos.le])
      _ = (1 + ∑ j ∈ Finset.range J, Cθ j) *
            ((Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x := by
          rw [hcancel, mul_one]
      _ ≤ (1 + ∑ j ∈ Finset.range J, Cθ j) *
            ((Real.log x₀) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) * x := by gcongr
      _ = C_small * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by dsimp only [C_small]; ring
      _ ≤ C * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by gcongr; exact le_max_right _ _
  -- Large range x ≥ x₀
  push Not at hsmall
  obtain ⟨hsq4, hx1_le_sq, h2B_le⟩ := hx₀ x hsmall
  have hx9 : 9 ≤ x := hx₀9.trans hsmall
  set x₁ : ℝ := Real.exp (Real.sqrt (Real.log x))
  have hx1_ge1 : 1 ≤ x₁ := Real.one_le_exp (Real.sqrt_nonneg _)
  have hx1_pos : 0 < x₁ := by linarith
  have hx1_le_x : x₁ ≤ x := hx1_le_sq.trans (by rw [Real.sqrt_le_left hx_pos.le]; nlinarith)
  have hfl_le : ⌊x₁⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hx1_le_x
  set A_all : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ rad a ∣ q)
  set A_lo : Finset ℕ := (Finset.Icc 1 ⌊x₁⌋₊).filter (fun a ↦ rad a ∣ q)
  set A_hi : Finset ℕ := (Finset.Ioc ⌊x₁⌋₊ ⌊x⌋₊).filter (fun a ↦ rad a ∣ q)
  let T0_lo : ℂ := ((q.totient : ℂ)⁻¹) *
    ∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * (ZMod.intRamanujanSum q (a : ℤ) : ℂ) *
      charTwistedSum z (1 : DirichletCharacter ℂ q) (x / (a : ℝ))
  let T1_lo : ℂ := ((q.totient : ℂ)⁻¹) *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
        charTwistedSum z (star χ) (x / (a : ℝ))
  let T_tail : ℂ := ((q.totient : ℂ)⁻¹) *
    ∑ χ : DirichletCharacter ℂ q,
      ∑ a ∈ A_hi, generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
        charTwistedSum z (star χ) (x / (a : ℝ))
  have hT_decomp : apExpSum z r q x = T0_lo + T1_lo + T_tail := by
    rw [apExpSum_def, lem_reduction z x hq1 r]
    have hA_split :
        ∀ g : ℕ → ℂ, ∑ a ∈ A_all, g a = (∑ a ∈ A_lo, g a) + ∑ a ∈ A_hi, g a := fun g ↦ by
      have hunion : A_all = A_lo ∪ A_hi := by
        ext a; simp only [A_all, A_lo, A_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
          Finset.mem_Ioc]; omega
      have hdisj : Disjoint A_lo A_hi := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        simp only [A_lo, A_hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hsplit1 : (∑ χ : DirichletCharacter ℂ q, ∑ a ∈ A_all,
          generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
            charTwistedSum z (star χ) (x / (a : ℝ))) =
        (∑ χ : DirichletCharacter ℂ q, ∑ a ∈ A_lo,
          generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
            charTwistedSum z (star χ) (x / (a : ℝ))) +
        (∑ χ : DirichletCharacter ℂ q, ∑ a ∈ A_hi,
          generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
            charTwistedSum z (star χ) (x / (a : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ hA_split _
    rw [hsplit1, mul_add]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), mul_add]
    congr 1; dsimp only [T0_lo]; congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [twistedGaussSum_one_mul_coprime hcop a, star_one]
  -- Tail bound ‖T_tail‖
  have hT_tail_bd : ‖T_tail‖ ≤ C_tail * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
    dsimp only [T_tail]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hAhi_spec : ∀ a ∈ A_hi, 1 ≤ a ∧ rad a ∣ q ∧ x₁ < (a : ℝ) := fun a ha ↦ by
      have hm := Finset.mem_filter.mp ha; have hI := Finset.mem_Ioc.mp hm.1
      exact ⟨by omega, hm.2, (Nat.lt_floor_add_one x₁).trans_le (by exact_mod_cast hI.1)⟩
    have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = (q.totient : ℝ) := by
      exact_mod_cast card_dirichletChar_eq_totient q
    have hsum_chi :
        ‖∑ χ : DirichletCharacter ℂ q, ∑ a ∈ A_hi,
            generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
              charTwistedSum z (star χ) (x / (a : ℝ))‖ ≤
          (q.totient : ℝ) *
            ((q.totient : ℝ) * x * ((4 : ℝ) ^ q.primeFactors.card / Real.sqrt x₁)) := by
      calc _ ≤ ∑ _χ : DirichletCharacter ℂ q,
              ((q.totient : ℝ) * x * ((4 : ℝ) ^ q.primeFactors.card / Real.sqrt x₁)) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun χ _ ↦ by
              calc _ ≤ ∑ a ∈ A_hi, ((q.totient : ℝ) * x) * (a : ℝ)⁻¹ :=
                    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a ha ↦ by
                      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (hAhi_spec a ha).1
                      rw [norm_mul, norm_mul]
                      calc _ ≤ 1 * (q.totient : ℝ) * (x / (a : ℝ)) := by
                            gcongr
                            · exact norm_generalizedDivisor_le_one hz a
                            · exact norm_twistedGaussSum_le χ _
                            · exact norm_charTwistedSum_le hz _ (div_nonneg hx_pos.le ha_pos.le)
                        _ = _ := by ring
                _ = ((q.totient : ℝ) * x) * ∑ a ∈ A_hi, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rad_gt_inv_le hq1 hx1_ge1 A_hi hAhi_spec)
                    (by positivity)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsqrt_x1 : (Real.sqrt x₁)⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by
      dsimp only [x₁]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
    have hphi_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hq2_le : (q : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * B) := by
      calc (q : ℝ) ^ 2 = (q : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ ((Real.log x) ^ B) ^ (2 : ℝ) := Real.rpow_le_rpow hq_pos.le hqB (by norm_num)
        _ = (Real.log x) ^ (2 * B) := by rw [← Real.rpow_mul hL_pos.le]; ring_nf
    have hK4_q : (4 : ℝ) ^ q.primeFactors.card ≤ K4 * (q : ℝ) := by
      simpa [Real.rpow_one] using hK4 q hq1
    have hpow_cmp : (Real.log x) ^ (2 * B) * (Real.log x) ^ ((J : ℝ) + 1 - z) ≤
        (Real.log x) ^ (3 * B + (J : ℝ) + 2) := by
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
    have hcancel : (Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ)) = 1 := by
      rw [← Real.rpow_add hL_pos, show (J : ℝ) + 1 - z + (z - 1 - (J : ℝ)) = 0 by ring,
        Real.rpow_zero]
    calc ((q.totient : ℝ))⁻¹ * ‖∑ χ, _‖
        ≤ (q.totient : ℝ) * (4 : ℝ) ^ q.primeFactors.card * x * (Real.sqrt x₁)⁻¹ := by
          refine (mul_le_mul_of_nonneg_left hsum_chi (by positivity)).trans_eq ?_
          field_simp [hphi_pos.ne']
      _ ≤ K4 * (Real.log x) ^ (2 * B) * x * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by
          rw [hsqrt_x1]
          calc _ ≤ (q : ℝ) * (K4 * (q : ℝ)) * x *
                Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by gcongr
            _ = K4 * (q : ℝ) ^ 2 * x * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by ring
            _ ≤ _ := by gcongr
      _ = K4 * ((Real.log x) ^ (2 * B) * (Real.log x) ^ ((J : ℝ) + 1 - z) *
            Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x))) *
            x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
          calc _ = K4 * (Real.log x) ^ (2 * B) *
                ((Real.log x) ^ ((J : ℝ) + 1 - z) * (Real.log x) ^ (z - 1 - (J : ℝ))) *
                x * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) := by rw [hcancel, mul_one]
            _ = _ := by ring
      _ ≤ C_tail * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
          have h1 : (Real.log x) ^ (2 * B) * (Real.log x) ^ ((J : ℝ) + 1 - z) *
              Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x)) ≤ E_half :=
            (mul_le_mul_of_nonneg_right hpow_cmp (Real.exp_pos _).le).trans (hE_half x hx3)
          dsimp only [C_tail]; gcongr
  -- Non-principal bound ‖T1_lo‖ via prop:SW
  have hT1_lo_bd : ‖T1_lo‖ ≤ C_T1 * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
    dsimp only [T1_lo]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hAlo_spec : ∀ a ∈ A_lo, 1 ≤ a ∧ rad a ∣ q := fun a ha ↦
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
    have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) ≤
        (q.totient : ℝ) := by
      have h1 := (Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
        (a := 1)).trans le_rfl
      rw [Finset.card_univ, card_dirichletChar_eq_totient q] at h1; exact_mod_cast h1
    have hχ_bd : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖∑ a ∈ A_lo, generalizedDivisor (z : ℂ) a * twistedGaussSum χ (r * (a : ℤ)) *
            charTwistedSum z (star χ) (x / (a : ℝ))‖ ≤
          (q.totient : ℝ) * (C_SW * (2 : ℝ) ^ A' * x * (Real.log x) ^ (-A')) *
            ((q : ℝ) / (q.totient : ℝ)) := fun χ hχ ↦ by
      have hstar_ne : star χ ≠ 1 := fun h1 ↦
        (Finset.mem_erase.mp hχ).1 (by simpa using congrArg star h1)
      calc _ ≤ ∑ a ∈ A_lo, ((q.totient : ℝ) * (C_SW * (2 : ℝ) ^ A' * x * (Real.log x) ^ (-A'))) *
              (a : ℝ)⁻¹ :=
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
              have hly_pos : 0 < Real.log (x / (a : ℝ)) := by linarith
              have hq_y : (q : ℝ) ≤ (Real.log (x / (a : ℝ))) ^ (B + 1) := by
                calc (q : ℝ) ≤ (Real.log x) ^ B := hqB
                  _ ≤ (2 * Real.log (x / (a : ℝ))) ^ B :=
                      Real.rpow_le_rpow hL_pos.le (by linarith) hB.le
                  _ = (2 : ℝ) ^ B * (Real.log (x / (a : ℝ))) ^ B :=
                      Real.mul_rpow zero_le_two hly_pos.le
                  _ ≤ Real.log (x / (a : ℝ)) * (Real.log (x / (a : ℝ))) ^ B :=
                      mul_le_mul_of_nonneg_right (h2B_le.trans hlog_ge)
                        (Real.rpow_nonneg hly_pos.le _)
                  _ = (Real.log (x / (a : ℝ))) ^ (B + 1) := by
                      rw [Real.rpow_add hly_pos, Real.rpow_one, mul_comm]
              have hinv_log : ((Real.log (x / (a : ℝ))) ^ A')⁻¹ ≤
                  (2 : ℝ) ^ A' * (Real.log x) ^ (-A') := by
                have h2 := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) A')
                  (Real.rpow_le_rpow (by positivity) hlog_ge (by dsimp only [A']; positivity))
                rw [Real.div_rpow hL_pos.le zero_le_two, inv_div] at h2
                exact h2.trans_eq (by rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le])
              rw [norm_mul, norm_mul]
              calc _ ≤ 1 * (q.totient : ℝ) *
                    (C_SW * (x / (a : ℝ)) / (Real.log (x / (a : ℝ))) ^ A') := by
                    gcongr
                    · exact norm_generalizedDivisor_le_one hz a
                    · exact norm_twistedGaussSum_le χ _
                    · exact hSW (x / (a : ℝ)) q (star χ) hy3 hq_y hstar_ne
                _ = (q.totient : ℝ) * (C_SW * x) * ((Real.log (x / (a : ℝ))) ^ A')⁻¹ *
                      (a : ℝ)⁻¹ := by ring
                _ ≤ (q.totient : ℝ) * (C_SW * x) * ((2 : ℝ) ^ A' * (Real.log x) ^ (-A')) *
                      (a : ℝ)⁻¹ := by gcongr
                _ = _ := by ring
        _ = _ * ∑ a ∈ A_lo, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_rad_inv_le_div_totient hq1 A_lo hAlo_spec)
            (by positivity)
    have hpow_le : (Real.log x) ^ B * (Real.log x) ^ (-A') ≤ (Real.log x) ^ (z - 1 - (J : ℝ)) := by
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by dsimp only [A']; linarith)
    calc ((q.totient : ℝ))⁻¹ * ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, _‖
        ≤ ((q.totient : ℝ))⁻¹ *
            ((q.totient : ℝ) *
              ((q.totient : ℝ) * (C_SW * (2 : ℝ) ^ A' * x * (Real.log x) ^ (-A')) *
                ((q : ℝ) / (q.totient : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) * _ := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact (norm_sum_le _ _).trans (Finset.sum_le_sum hχ_bd)
            _ ≤ _ := by gcongr
      _ = C_T1 * x * ((q : ℝ) * (Real.log x) ^ (-A')) := by
          dsimp only [C_T1]; field_simp [hphi_pos.ne']
      _ ≤ C_T1 * x * ((Real.log x) ^ B * (Real.log x) ^ (-A')) := by gcongr
      _ ≤ C_T1 * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by gcongr
  -- Principal bound from prop_beta0_large_principal
  have hT0_bd := hPrinc x q hx9 hsq4 hx1_le_sq hq1 hqB
  -- Final assembly
  have hfinal_eq : apExpSum z r q x - (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ) =
      T_tail + (T1_lo + (T0_lo - (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ))) := by
    rw [hT_decomp]; ring
  rw [hfinal_eq]
  have htri : ‖T_tail + (T1_lo + (T0_lo - (x : ℂ) * ∑ j ∈ Finset.range J,
        majorArcTheta z q j * ((Real.log x) ^ (z - 1 - (j : ℝ)) : ℝ)))‖ ≤
      C_large * x * (Real.log x) ^ (z - 1 - (J : ℝ)) := by
    refine ((norm_add_le _ _).trans <| add_le_add hT_tail_bd <|
      (norm_add_le _ _).trans <| add_le_add hT1_lo_bd hT0_bd).trans ?_
    dsimp only [C_large]; linarith
  exact htri.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) (Real.rpow_nonneg hL_pos.le _))

end Papers.arxiv_2608_07198

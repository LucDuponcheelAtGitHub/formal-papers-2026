module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2609_14471.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2609_14471.FejerKernel
import Papers.arxiv_2609_14471.MinorArcs

/-!
# Short-Interval Major-Arc Reduction for $\widehat{gw}$ (`arXiv:2609.14471`)

This module formalizes the short-interval Fourier reduction and $L^1$ estimates in
Section 5 of Qijun Gu and Minh Quang Nguyễn's conditional power-saving bound for Sárközy's
theorem on shifted primes (`arXiv:2609.14471v4`, `conditional_paper_v4.tex`, lines 669–723 and
792–803) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.shortIntervalL`,
  `Papers.arxiv_2609_14471.shortIntervalH`,
  `Papers.arxiv_2609_14471.shortIntervalMainH`:
  Short-interval half-length $L = \lfloor N / Q^2 \rfloor_+$, short-interval exponential average
  $H_{q,a}(t)$, and $t$-independent main term $H(q,a)$ (`\eqref{eq:def of H(q,a)}`).
- `Papers.arxiv_2609_14471.abs_heathBrownLambda_le_rpow`,
  `Papers.arxiv_2609_14471.tauFourT_le_rpow`,
  `Papers.arxiv_2609_14471.abs_proofG_le_of_two_le`,
  `Papers.arxiv_2609_14471.proofG_one_eq_zero_of_one_lt_T`,
  `Papers.arxiv_2609_14471.abs_proofG_one_le`,
  `Papers.arxiv_2609_14471.abs_proofG_one_le_mul_rpow_inv_sq`,
  `Papers.arxiv_2609_14471.sum_abs_proofG_le`,
  `Papers.arxiv_2609_14471.sum_Icc_shortIntervalL_abs_proofG_le`:
  Sub-polynomial pointwise bounds on $\Lambda_X$, $\tau_{4,T}$, and $g$, the $n = 1$ boundary
  vanishing and upper bound, and the $L^1$ estimates.
- `Papers.arxiv_2609_14471.norm_fourierHat_fejerWeight_sub_shortInterval_general_le`,
  `Papers.arxiv_2609_14471.norm_fourierHat_proofG_fejerWeight_sub_shortIntervalH_le`:
  Short-interval Fourier reduction.

## Source correspondence

- `conditional_paper_v4.tex`, Section 5 (`\label{sec5}`,
  lines 669–723 and 792–803): `\label{gw hat as short interval sum plus error}`,
  `\eqref{eq:def of H(q,a)}`, and `\label{L1 norm of g}`.

## Formalization Notes

- In the proof of `\label{gw hat as short interval sum plus error}` (line 718), the lower cutoff
  $w(t) = 0$ for $t \le 0$ affects $1 \le n \le \min(N, L)$, introducing an additional
  $2 \sum_{1 \le n \le \min(N, L)} |g(n)|$ boundary contribution controlled via
  `sum_Icc_shortIntervalL_abs_proofG_le`.
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Short-interval length scale and exponential averages -/

/-- Short-interval half-length $L = \lfloor N / Q^2 \rfloor_+$ (`\label{sec5}`, line 676). -/
@[expose] noncomputable def shortIntervalL (N : ℕ) (Q : ℝ) : ℕ :=
  ⌊(N : ℝ) / Q ^ 2⌋₊

/-- Definitional expansion of `shortIntervalL`. -/
theorem shortIntervalL_def (N : ℕ) (Q : ℝ) : shortIntervalL N Q = ⌊(N : ℝ) / Q ^ 2⌋₊ := rfl

/-- Short-interval exponential average
$H_{q,a}(t) = \frac{1}{2L + 1} \sum_{|n - t| \le L} g(n)\,e_q(an)$ around $t \in \mathbb{Z}$
(`\label{sec5}`, line 678). -/
@[expose] noncomputable def shortIntervalH (N : ℕ) (R Q T : ℝ) (q : ℕ) (a t : ℤ) : ℂ :=
  let L := shortIntervalL N Q
  (1 / (2 * (L : ℝ) + 1) : ℂ) *
    ∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
      (proofG N R Q T n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))

/-- Definitional expansion of `shortIntervalH`. -/
theorem shortIntervalH_def (N : ℕ) (R Q T : ℝ) (q : ℕ) (a t : ℤ) :
    shortIntervalH N R Q T q a t =
      (1 / (2 * (shortIntervalL N Q : ℝ) + 1) : ℂ) *
        ∑ n ∈ Finset.Icc (t - (shortIntervalL N Q : ℤ)) (t + (shortIntervalL N Q : ℤ)),
          (proofG N R Q T n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) := rfl

/-- The $t$-independent main term
$H(q,a) = \sum_{(d_1, d_2, d_3) \in \mathcal{G},\, q \mid [d_1, d_2, d_3]}
\frac{\lambda_R(d_1)\lambda_Q(d_2)\rho_T(d_3)}{[d_1, d_2, d_3]} e_q(a\,n_0(d_1, d_2, d_3))$
from `\eqref{eq:def of H(q,a)}` (`\label{sec5}`, line 733). -/
@[expose] noncomputable def shortIntervalMainH (R Q T : ℝ) (q : ℕ) (a : ℤ) : ℂ :=
  ∑ d ∈ (crtTripleSet R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
    ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
        (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
      CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ))

/-- Definitional expansion of `shortIntervalMainH`. -/
theorem shortIntervalMainH_def (R Q T : ℝ) (q : ℕ) (a : ℤ) :
    shortIntervalMainH R Q T q a =
      ∑ d ∈ (crtTripleSet R Q T).filter (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
            (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ)) := rfl

/-! ### Pointwise and $L^1$ bounds on `proofG` -/

/-- Logarithmic-to-polynomial bound: $(1 + \log X)^k \le (1 + (k + 1)/\varepsilon)^k X^\varepsilon$
for $X \ge 1$ and $\varepsilon > 0$. -/
theorem one_add_log_pow_le_rpow (k : ℕ) {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) :
    (1 + Real.log X) ^ k ≤ (1 + ((k : ℝ) + 1) / ε) ^ k * X ^ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η : ℝ := ε / ((k : ℝ) + 1); have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have h1 : 1 + Real.log X ≤ (1 + ((k : ℝ) + 1) / ε) * X ^ η := by
    rw [show Real.log X = (((k : ℝ) + 1) / ε) * Real.log (X ^ η) by
        rw [Real.log_rpow hX_pos]; dsimp [η]; field_simp [hε.ne', hk_pos.ne'], add_mul, one_mul]
    exact add_le_add (Real.one_le_rpow hX (div_pos hε hk_pos).le)
      (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos η)).trans
        (by linarith)) (by positivity))
  calc (1 + Real.log X) ^ k ≤ ((1 + ((k : ℝ) + 1) / ε) * X ^ η) ^ k :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hX)) h1 k
    _ = (1 + ((k : ℝ) + 1) / ε) ^ k * X ^ (η * (k : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ η) k, ← Real.rpow_mul hX_pos.le]
    _ ≤ (1 + ((k : ℝ) + 1) / ε) ^ k * X ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX <| by
          dsimp [η]; rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]; linarith) (by positivity)

/-- Monotonicity + power bound $(1 + \log X)^k \le (1 + (k + 1)/\varepsilon)^k Y^\varepsilon$ for
$1 \le X \le Y$. -/
theorem one_add_log_le_mul_rpow (k : ℕ) {ε X Y : ℝ} (hε : 0 < ε) (hX : 1 ≤ X)
    (hXY : X ≤ Y) : (1 + Real.log X) ^ k ≤ (1 + ((k : ℝ) + 1) / ε) ^ k * Y ^ ε :=
  (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hX))
    (by linarith [Real.log_le_log (zero_lt_one.trans_le hX) hXY]) k).trans
    (one_add_log_pow_le_rpow k hε (hX.trans hXY))

/-- Product log-power bound $(1 + \log R)^k (1 + \log Q)^k \ll_{k,\varepsilon} N^\varepsilon$ for
$1 \le R, Q \le N$. -/
theorem prod_one_add_log_pow_le_rpow (k : ℕ) {ε R Q N : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hRN : R ≤ N) (hQ : 1 ≤ Q) (hQN : Q ≤ N) :
    (1 + Real.log R) ^ k * (1 + Real.log Q) ^ k ≤
      (1 + ((2 * k : ℕ) + 1 : ℝ) / ε) ^ (2 * k) * N ^ ε := by
  have hlogN : 0 ≤ 1 + Real.log N := add_nonneg zero_le_one (Real.log_nonneg (hR.trans hRN))
  have h1 : 1 + Real.log R ≤ 1 + Real.log N := by linarith [Real.log_le_log (by linarith) hRN]
  have h2 : 1 + Real.log Q ≤ 1 + Real.log N := by linarith [Real.log_le_log (by linarith) hQN]
  calc (1 + Real.log R) ^ k * (1 + Real.log Q) ^ k
      ≤ (1 + Real.log N) ^ k * (1 + Real.log N) ^ k :=
        mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hR)) h1 k)
          (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hQ)) h2 k)
          (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hQ)) k) (pow_nonneg hlogN k)
    _ = (1 + Real.log N) ^ (2 * k) := by rw [two_mul, pow_add]
    _ ≤ _ := one_add_log_pow_le_rpow (2 * k) hε (hR.trans hRN)

/-- Pointwise bound $|\mu(d)| \le 1$ on the Möbius function. -/
theorem abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]

private lemma inv_sq_eq_rpow_neg_two {Q : ℝ} (hQ : 0 ≤ Q) : (Q ^ 2)⁻¹ = Q ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hQ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Cardinality of the symmetric short interval $[t - L, t + L] \cap \mathbb{Z}$. -/
theorem card_Icc_int_two_mul_add_one (t : ℤ) (L : ℕ) :
    ((Finset.Icc (t - (L : ℤ)) (t + (L : ℤ))).card : ℝ) = 2 * (L : ℝ) + 1 := by
  rw [Int.card_Icc, show (t + (L : ℤ) + 1 - (t - (L : ℤ))).toNat = 2 * L + 1 by omega]
  push_cast; ring

private lemma abs_sieveLambda_le_div_totient {X : ℝ} (hX : 1 ≤ X) (d : ℕ) :
    |sieveLambda X d| ≤ ((d : ℝ) / (d.totient : ℝ)) * Real.exp 12 * (1 + Real.log X) ^ 3 := by
  by_cases h0 : sieveLambda X d = 0
  · rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hX)) 3)
  · obtain ⟨hd1, hdX, _⟩ := sieveLambda_support h0
    have hd0 : d ≠ 0 := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hXd1 : 1 ≤ X / d :=
      (one_le_div hd_pos).mpr ((Nat.cast_le.mpr hdX).trans (Nat.floor_le (by linarith)))
    have hfilt_eq : (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·) =
        (Finset.Icc 1 (⌊X⌋₊ / d)).image (d * ·) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨⟨_, hℓX⟩, ⟨m, hm⟩⟩ ↦ ⟨m, ⟨by rcases eq_or_ne m 0 with rfl | _ <;> omega,
          (Nat.le_div_iff_mul_le hd1).mpr (mul_comm d m ▸ hm ▸ hℓX)⟩, hm.symm⟩,
        fun ⟨m, ⟨hm1, hmX⟩, hm⟩ ↦ ⟨⟨hm ▸ Nat.mul_pos hd1 hm1,
          hm ▸ (mul_comm d m ▸ (Nat.le_div_iff_mul_le hd1).mp hmX)⟩, hm ▸ dvd_mul_right d m⟩⟩
    have hdiv_le : ⌊X⌋₊ / d ≤ ⌊X / d⌋₊ := Nat.le_floor ((le_div_iff₀' hd_pos).mpr <| by
      have hnat : ((d * (⌊X⌋₊ / d) : ℕ) : ℝ) ≤ ⌊X⌋₊ := Nat.cast_le.mpr (Nat.mul_div_le ⌊X⌋₊ d)
      push_cast at hnat; exact hnat.trans (Nat.floor_le (by linarith)))
    have hterm_le (m : ℕ) : (ArithmeticFunction.moebius (d * m) : ℝ) ^ 2 / ((d * m).totient : ℝ) ≤
        (d.totient : ℝ)⁻¹ * ((ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ)) := by
      by_cases hsq : Squarefree (d * m)
      · have h1 : (ArithmeticFunction.moebius (d * m) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        have h2 : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq.of_mul_right
        rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hsq), Nat.cast_mul, h1, h2]
        ring_nf; rfl
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero,
          zero_pow two_ne_zero, zero_div]
        positivity
    have hsum_nn : 0 ≤ ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpow3 : (1 + Real.log (X / d)) ^ 3 ≤ (1 + Real.log X) ^ 3 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hXd1)) (by
        linarith [Real.log_le_log (zero_lt_one.trans_le hXd1)
          (div_le_self (by linarith) (by exact_mod_cast hd1))]) 3
    rw [sieveLambda_eq_mu_mul_sum_sq, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0),
      abs_mul, abs_mul, abs_of_nonneg hd_pos.le, abs_of_nonneg hsum_nn]
    calc (d : ℝ) * |(ArithmeticFunction.moebius d : ℝ)| *
          ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
            (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)
        ≤ (d : ℝ) * 1 * ∑ m ∈ Finset.Icc 1 (⌊X⌋₊ / d),
            (ArithmeticFunction.moebius (d * m) : ℝ) ^ 2 / ((d * m).totient : ℝ) := by
          gcongr; exacts [abs_moebius_le_one d,
            (hfilt_eq ▸ Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hd0 h)).le]
      _ ≤ ((d : ℝ) / (d.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊,
            (ArithmeticFunction.moebius m : ℝ) ^ 2 / (m.totient : ℝ) := by
          rw [mul_one, div_eq_mul_inv, mul_assoc, Finset.mul_sum]
          refine (Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hterm_le m) hd_pos.le).trans ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]; gcongr
      _ ≤ ((d : ℝ) / (d.totient : ℝ)) * Real.exp 12 * (1 + Real.log X) ^ 3 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            ((sum_moebius_sq_div_totient_le hXd1).trans (by gcongr)) (by positivity)

/-- Sub-polynomial bound on Heath-Brown's approximant $\Lambda_X(m)$ for nonzero $m \in \mathbb{Z}$:
for every $\varepsilon > 0$ there exists $C > 0$ such that
$|\Lambda_X(m)| \le C (1 + \log X)^3 |m|^\varepsilon$ for all $X \ge 1$ and $m \ne 0$. -/
theorem abs_heathBrownLambda_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X → ∀ (m : ℤ), m ≠ 0 →
      |heathBrownLambda X m| ≤ C * (1 + Real.log X) ^ 3 * (m.natAbs : ℝ) ^ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  let C₁ := Nat.divisorRpowBoundConst (ε / 2)
  let C₂ : ℝ := (1 + ((2 : ℕ) + 1 : ℝ) / (ε / 2)) ^ 2
  refine ⟨C₁ * C₂ * Real.exp 24,
    mul_pos (mul_pos (Nat.divisorRpowBoundConst_pos hε2) (by positivity)) (Real.exp_pos 24),
    fun X hX m hm ↦ ?_⟩
  rw [heathBrownLambda_eq_sum_divisors_sieveLambda X hm]
  have hm_pos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  have hlogX_nn : 0 ≤ 1 + Real.log X := add_nonneg zero_le_one (Real.log_nonneg hX)
  have hexp24 : Real.exp 12 * Real.exp 12 = Real.exp 24 := by rw [← Real.exp_add]; norm_num
  have hterm : ∀ d ∈ m.natAbs.divisors, |sieveLambda X d| ≤
      C₂ * Real.exp 24 * (1 + Real.log X) ^ 3 * (m.natAbs : ℝ) ^ (ε / 2) := fun d hd ↦ by
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdt : (d : ℝ) / (d.totient : ℝ) ≤ Real.exp 12 * (C₂ * (m.natAbs : ℝ) ^ (ε / 2)) :=
      (div_totient_le_exp_log hd1).trans (mul_le_mul_of_nonneg_left
        (one_add_log_le_mul_rpow 2 hε2 (by exact_mod_cast hd1)
          (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hd))))
        (Real.exp_pos 12).le)
    refine (abs_sieveLambda_le_div_totient hX d).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdt (Real.exp_pos 12).le) (by positivity)).trans_eq ?_)
    rw [← hexp24]; ring
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ((mul_le_mul_of_nonneg_right
      (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε2 m.natAbs)
      (by positivity)).trans_eq ?_)
  rw [show C₁ * (m.natAbs : ℝ) ^ (ε / 2) *
      (C₂ * Real.exp 24 * (1 + Real.log X) ^ 3 * (m.natAbs : ℝ) ^ (ε / 2)) =
    C₁ * C₂ * Real.exp 24 * (1 + Real.log X) ^ 3 *
      ((m.natAbs : ℝ) ^ (ε / 2) * (m.natAbs : ℝ) ^ (ε / 2)) by ring,
    ← Real.rpow_add (Nat.cast_pos.mpr hm_pos), add_halves]

private lemma tauFourT_le_card_divisors_cube (T : ℝ) (n : ℕ) :
    tauFourT T n ≤ n.divisors.card ^ 3 := by
  rw [tauFourT_def]; split_ifs with hn0
  · exact Nat.zero_le _
  · refine (Finset.card_le_card (α := ℕ × ℕ × ℕ) (t := n.divisors ×ˢ (n.divisors ×ˢ n.divisors))
      fun p hp ↦ ?_).trans_eq (by rw [Finset.card_product, Finset.card_product]; ring)
    rw [Finset.mem_filter] at hp; simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨(dvd_mul_right p.1 (p.2.1 * p.2.2)).trans (mul_assoc p.1 p.2.1 p.2.2 ▸ hp.2), hn0⟩,
      ⟨(dvd_mul_of_dvd_left (dvd_mul_left p.2.1 p.1) p.2.2).trans hp.2, hn0⟩,
      ⟨(dvd_mul_left p.2.2 (p.1 * p.2.1)).trans hp.2, hn0⟩⟩

/-- Sub-polynomial bound on the restricted $4$-fold divisor function $\tau_{4,T}(n)$:
for every $\varepsilon > 0$ there exists $C > 0$ such that
$\tau_{4,T}(n) \le C n^\varepsilon$ for all $T \in \mathbb{R}$ and $n \ge 1$. -/
theorem tauFourT_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (n : ℕ), 1 ≤ n → (tauFourT T n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hε3 : 0 < ε / 3 := by linarith
  refine ⟨Nat.divisorRpowBoundConst (ε / 3) ^ 3,
    pow_pos (Nat.divisorRpowBoundConst_pos hε3) 3, fun T n _ ↦ ?_⟩
  have h1 : (tauFourT T n : ℝ) ≤ (n.divisors.card : ℝ) ^ 3 := by
    exact_mod_cast tauFourT_le_card_divisors_cube T n
  refine h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε3 n) 3).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / 3)) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; norm_num

/-- Uniform pointwise sub-polynomial bound on $g(n)$ for $2 \le n \le N$:
for every $\varepsilon > 0$ there exists $C > 0$ such that
$|g(n)| \le C N^\varepsilon$ whenever $1 \le R \le N$, $1 \le Q \le N$, and $2 \le n \le N$. -/
theorem abs_proofG_le_of_two_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R Q T : ℝ), 1 ≤ R → R ≤ (N : ℝ) → 1 ≤ Q → Q ≤ (N : ℝ) →
      ∀ (n : ℤ), 2 ≤ n → n ≤ (N : ℤ) → |proofG N R Q T n| ≤ C * (N : ℝ) ^ ε := by
  have hδ : 0 < ε / 5 := by linarith
  obtain ⟨C₁, _, hHB⟩ := abs_heathBrownLambda_le_rpow hδ
  obtain ⟨C₂, hC₂_pos, hTau⟩ := tauFourT_le_rpow hδ
  let C₃ : ℝ := (1 + ((2 * 3 : ℕ) + 1 : ℝ) / (2 * (ε / 5))) ^ (2 * 3)
  refine ⟨C₁ ^ 2 * C₂ * C₃ * (2 : ℝ) ^ (ε / 5), by positivity,
    fun N R Q T hR hRN hQ hQN n hn2 hnN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega : 1 ≤ N)
  have hlogR_nn : 0 ≤ 1 + Real.log R := add_nonneg zero_le_one (Real.log_nonneg hR)
  have hlogQ_nn : 0 ≤ 1 + Real.log Q := add_nonneg zero_le_one (Real.log_nonneg hQ)
  have h1 : |heathBrownLambda R (n - 1)| ≤ C₁ * (1 + Real.log R) ^ 3 * (N : ℝ) ^ (ε / 5) :=
    (hHB R hR (n - 1) (by omega)).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : (n - 1).natAbs ≤ N))
        hδ.le) (by positivity)
  have h2 : |(tauFourT T n.natAbs : ℝ)| ≤ C₂ * (N : ℝ) ^ (ε / 5) := by
    rw [abs_of_nonneg (Nat.cast_nonneg (tauFourT T n.natAbs))]
    exact (hTau T n.natAbs (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n.natAbs ≤ N))
        hδ.le) hC₂_pos.le)
  have h3 : |heathBrownLambda Q (n + 1)| ≤
      C₁ * (1 + Real.log Q) ^ 3 * ((2 : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5)) :=
    (hHB Q hQ (n + 1) (by omega)).trans <| mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : (n + 1).natAbs ≤ 2 * N)) hδ.le).trans_eq
        (Real.mul_rpow (by norm_num) hN_pos.le)) (by positivity)
  have hlog6 := prod_one_add_log_pow_le_rpow 3 (by positivity : 0 < 2 * (ε / 5)) hR hRN hQ hQN
  have hrpow : (N : ℝ) ^ (2 * (ε / 5)) * (N : ℝ) ^ (ε / 5) *
      (N : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
  rw [proofG_of_mem R Q T (by omega) hnN, abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _)
    (by positivity)).trans ?_
  calc (C₁ * (1 + Real.log R) ^ 3 * (N : ℝ) ^ (ε / 5)) * (C₂ * (N : ℝ) ^ (ε / 5)) *
        (C₁ * (1 + Real.log Q) ^ 3 * ((2 : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5)))
      = C₁ ^ 2 * C₂ * (2 : ℝ) ^ (ε / 5) * ((1 + Real.log R) ^ 3 * (1 + Real.log Q) ^ 3) *
          ((N : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5)) := by ring
    _ ≤ C₁ ^ 2 * C₂ * (2 : ℝ) ^ (ε / 5) * (C₃ * (N : ℝ) ^ (2 * (ε / 5))) *
          ((N : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5) * (N : ℝ) ^ (ε / 5)) := by gcongr
    _ = C₁ ^ 2 * C₂ * C₃ * (2 : ℝ) ^ (ε / 5) * (N : ℝ) ^ ε := by rw [← hrpow]; ring

/-- Vanishing of $g(1)$ when $T > 1$, since $\lceil T \rceil_+ \ge 2$ forces $\tau_{4,T}(1) = 0$. -/
theorem proofG_one_eq_zero_of_one_lt_T (N : ℕ) (R Q : ℝ) {T : ℝ} (hT : 1 < T) :
    proofG N R Q T 1 = 0 := by
  have htau0 : tauFourT T 1 = 0 := by
    rw [tauFourT_def, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hp1_ge2 : 2 ≤ p.1 := le_trans (Nat.lt_ceil.mpr (by exact_mod_cast hT))
      ((le_max_right 1 ⌈T⌉₊).trans hp.1.1.1)
    have hp1_le1 : p.1 ≤ 1 := Nat.le_of_dvd (by decide)
      ((dvd_mul_right p.1 (p.2.1 * p.2.2)).trans (mul_assoc p.1 p.2.1 p.2.2 ▸ hp.2))
    omega
  rw [proofG_def]; split_ifs <;> [simp [htau0]; rfl]

/-- Uniform upper bound on $|g(1)|$ for general $T \in \mathbb{R}$ and $R, Q \ge 1$. -/
theorem abs_proofG_one_le (N : ℕ) {R Q : ℝ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) (T : ℝ) :
    |proofG N R Q T 1| ≤ 3 * Real.exp 12 * R * (1 + Real.log Q) ^ 4 := by
  by_cases hN1 : (1 : ℤ) ≤ N
  · have hlamR0 : |heathBrownLambda R 0| ≤ R := by
      rw [heathBrownLambda_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
        fun ℓ hℓ ↦ ?_).trans (by simpa using Nat.floor_le (zero_le_one.trans hR)))
      rw [ZMod.intRamanujanSum_zero_right, Int.cast_natCast, div_mul_cancel₀ _
        (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hℓ).1).ne')]
      exact abs_moebius_le_one ℓ
    have htau1 : |(tauFourT T 1 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (tauFourT_le_card_divisors_cube T 1).trans (by decide)
    have hlamQ2 : |heathBrownLambda Q 2| ≤ 3 * Real.exp 12 * (1 + Real.log Q) ^ 4 := by
      rw [heathBrownLambda_eq_sum_divisors_sieveLambda Q (by norm_num : (2 : ℤ) ≠ 0),
        show ((2 : ℤ).natAbs).divisors = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
      have hs1 := abs_sieveLambda_le_div_totient hQ 1
      have hs2 := abs_sieveLambda_le_div_totient hQ 2
      simp only [Nat.cast_one, Nat.totient_one, div_one, one_mul, Nat.cast_ofNat,
        Nat.totient_two] at hs1 hs2
      have hpow : (1 + Real.log Q) ^ 3 ≤ (1 + Real.log Q) ^ 4 :=
        pow_le_pow_right₀ (by linarith [Real.log_nonneg hQ]) (by decide)
      exact (abs_add_le _ _).trans ((add_le_add hs1 hs2).trans (by nlinarith [Real.exp_pos 12]))
    rw [proofG_of_mem R Q T le_rfl hN1, Int.natAbs_one, show (1 : ℤ) - 1 = 0 by ring,
      show (1 : ℤ) + 1 = 2 by ring, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hlamR0 htau1 (abs_nonneg _) (zero_le_one.trans hR))
      hlamQ2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [proofG_of_not_mem R Q T (by omega), abs_zero]; positivity

/-- Upper bound on $|g(1)|$ scaled by $N^{1+\varepsilon} Q^{-2}$ under $1 < T$ or
$R Q^2 \le N$. -/
theorem abs_proofG_one_le_mul_rpow_inv_sq {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    {R Q T : ℝ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hQN : Q ≤ (N : ℝ))
    (hTR : 1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) :
    |proofG N R Q T 1| ≤ (3 * Real.exp 12 * (1 + ((4 : ℕ) + 1 : ℝ) / ε) ^ 4) *
        ((N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε := by
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  rcases hTR with hT1 | hRQ2
  · rw [proofG_one_eq_zero_of_one_lt_T N R Q hT1, abs_zero]; positivity
  · have hR_le : R ≤ (N : ℝ) * Q ^ (-2 : ℝ) := by
      have h := (le_div_iff₀ (sq_pos_of_pos hQ_pos)).mpr hRQ2
      rwa [div_eq_mul_inv, inv_sq_eq_rpow_neg_two hQ_pos.le] at h
    exact (abs_proofG_one_le N hR hQ T).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hR_le (by positivity)) (one_add_log_le_mul_rpow 4 hε hQ hQN)
      (by positivity) (by positivity)).trans_eq (by ring))

/-- Weighted $L^1$ bound on $g$:
for every $\varepsilon > 0$ there exists $C > 0$ such that
$Q^{-2} \sum_{1 \le n \le N} |g(n)| \le C N^{1+\varepsilon} Q^{-2}$ whenever $N \ge 1$,
$1 \le R \le N$, and $1 \le Q \le N$. -/
theorem sum_abs_proofG_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ R → R ≤ (N : ℝ) → 1 ≤ Q → Q ≤ (N : ℝ) →
      Q ^ (-2 : ℝ) * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |proofG N R Q T n|) ≤
        C * (N : ℝ) ^ (1 + ε) * Q ^ (-2 : ℝ) := by
  obtain ⟨C₂, _, h2⟩ := abs_proofG_le_of_two_le hε
  let C₁ : ℝ := 3 * Real.exp 12 * (1 + ((4 : ℕ) + 1 : ℝ) / ε) ^ 4
  refine ⟨C₁ + C₂, by positivity, fun N hN R Q T hR hRN hQ hQN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hIcc : Finset.Icc (1 : ℤ) (N : ℤ) = insert 1 (Finset.Icc (2 : ℤ) (N : ℤ)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hone : |proofG N R Q T 1| ≤ C₁ * (N : ℝ) ^ (1 + ε) :=
    (abs_proofG_one_le N hR hQ T).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hRN (by positivity))
      (one_add_log_le_mul_rpow 4 hε hQ hQN) (by positivity) (by positivity)).trans_eq
      (by rw [Real.rpow_add hN_pos, Real.rpow_one]; dsimp [C₁]; ring))
  have hcard : ((Finset.Icc (2 : ℤ) (N : ℤ)).card : ℝ) ≤ N := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : ((N : ℤ) + 1 - 2).toNat ≤ N)
  have hrest : ∑ n ∈ Finset.Icc (2 : ℤ) (N : ℤ), |proofG N R Q T n| ≤ C₂ * (N : ℝ) ^ (1 + ε) :=
    ((Finset.sum_le_sum fun n hn ↦ h2 N R Q T hR hRN hQ hQN n (Finset.mem_Icc.mp hn).1
      (Finset.mem_Icc.mp hn).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
        (by rw [Real.rpow_add hN_pos, Real.rpow_one]; ring))
  have htot : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |proofG N R Q T n| ≤
      (C₁ + C₂) * (N : ℝ) ^ (1 + ε) := by
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; linarith
  exact (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg (zero_le_one.trans hQ) _)).trans_eq
    (by ring)

/-- Lower-boundary $L^1$ bound on $g$ over $1 \le n \le \min(N, L)$:
under $1 < T$ or $R Q^2 \le N$,
$\sum_{1 \le n \le \min(N, L)} |g(n)| \le C N^{1+\varepsilon} Q^{-2}$. -/
theorem sum_Icc_shortIntervalL_abs_proofG_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ R → R ≤ (N : ℝ) → 1 ≤ Q → Q ≤ (N : ℝ) → (1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) →
      ∑ n ∈ Finset.Icc (1 : ℤ) (min (N : ℤ) (shortIntervalL N Q : ℤ)),
        |proofG N R Q T n| ≤ C * (N : ℝ) ^ (1 + ε) * Q ^ (-2 : ℝ) := by
  obtain ⟨C₂, _, h2⟩ := abs_proofG_le_of_two_le hε
  let C₁ : ℝ := 3 * Real.exp 12 * (1 + ((4 : ℕ) + 1 : ℝ) / ε) ^ 4
  refine ⟨C₁ + C₂, by positivity, fun N hN R Q T hR hRN hQ hQN hTR ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M : ℤ := min (N : ℤ) (shortIntervalL N Q : ℤ)
  have hL_le : (shortIntervalL N Q : ℝ) ≤ (N : ℝ) * Q ^ (-2 : ℝ) :=
    (Nat.floor_le (by positivity)).trans_eq
      (by rw [div_eq_mul_inv, inv_sq_eq_rpow_neg_two (zero_le_one.trans hQ)])
  by_cases hM1 : 1 ≤ M
  · have hIcc : Finset.Icc (1 : ℤ) M = insert 1 (Finset.Icc (2 : ℤ) M) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hone : |proofG N R Q T 1| ≤ C₁ * (N : ℝ) ^ (1 + ε) * Q ^ (-2 : ℝ) :=
      (abs_proofG_one_le_mul_rpow_inv_sq hε hN hR hQ hQN hTR).trans_eq
        (by rw [Real.rpow_add hN_pos, Real.rpow_one]; dsimp [C₁]; ring)
    have hcard : ((Finset.Icc (2 : ℤ) M).card : ℝ) ≤ (N : ℝ) * Q ^ (-2 : ℝ) := by
      rw [Int.card_Icc]
      exact (Nat.cast_le.mpr (by have : M ≤ (shortIntervalL N Q : ℤ) := min_le_right _ _; omega :
        (M + 1 - 2).toNat ≤ shortIntervalL N Q)).trans hL_le
    have hrest : ∑ n ∈ Finset.Icc (2 : ℤ) M, |proofG N R Q T n| ≤
        C₂ * (N : ℝ) ^ (1 + ε) * Q ^ (-2 : ℝ) :=
      ((Finset.sum_le_sum fun n hn ↦ h2 N R Q T hR hRN hQ hQN n (Finset.mem_Icc.mp hn).1
        ((Finset.mem_Icc.mp hn).2.trans (min_le_left _ _))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
          (by rw [Real.rpow_add hN_pos, Real.rpow_one]; ring))
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; linarith
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]; positivity

/-! ### Short-interval Fourier reduction -/

private lemma sum_Icc_symm_sub_mul (f : ℤ → ℂ) (n : ℤ) (L : ℕ) :
    (∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), f t) - ((2 * (L : ℝ) + 1 : ℝ) : ℂ) * f n =
      ∑ h ∈ Finset.Icc 1 L, (f (n + (h : ℤ)) + f (n - (h : ℤ)) - 2 * f n) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : Finset.Icc (n - ((L + 1 : ℕ) : ℤ)) (n + ((L + 1 : ℕ) : ℤ)) =
        insert (n - ((L + 1 : ℕ) : ℤ)) (insert (n + ((L + 1 : ℕ) : ℤ))
          (Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)))) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), h2,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
    push_cast; ring

private lemma six_mul_sum_Icc_sq (L : ℕ) :
    6 * ∑ h ∈ Finset.Icc 1 L, (h : ℝ) ^ 2 = (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) by
        ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]
    push_cast; ring

private lemma norm_stdExp_add_neg_sub_two_le (x : ℝ) :
    ‖CircleMethod.stdExp x + CircleMethod.stdExp (-x) - 2‖ ≤ 4 * Real.pi ^ 2 * x ^ 2 := by
  have hsq : CircleMethod.stdExp x + CircleMethod.stdExp (-x) - 2 =
      (CircleMethod.stdExp (x / 2) - CircleMethod.stdExp (-(x / 2))) ^ 2 := by
    rw [sub_sq, sq, sq, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add,
      show 2 * CircleMethod.stdExp (x / 2) * CircleMethod.stdExp (-(x / 2)) =
        2 * (CircleMethod.stdExp (x / 2) * CircleMethod.stdExp (-(x / 2))) by ring,
      ← CircleMethod.stdExp_add]
    simp only [add_halves, show -(x / 2) + -(x / 2) = -x by ring, add_neg_cancel,
      CircleMethod.stdExp_zero, mul_one]; ring
  rw [hsq, norm_pow]
  have hb := CircleMethod.norm_stdExp_sub_stdExp_le (x / 2) (-(x / 2))
  rw [show x / 2 - -(x / 2) = x by ring] at hb
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [mul_pow, sq_abs]; ring)

private noncomputable def phiTilde (N : ℕ) (β : ℝ) (t : ℤ) : ℂ :=
  ((1 - (t : ℝ) / (N : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp (β * (t : ℝ))

private noncomputable def phiFejer (N : ℕ) (β : ℝ) (t : ℤ) : ℂ :=
  (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))

/-- Norm of the short-interval averaging factor $(2L + 1)^{-1}$. -/
theorem norm_one_div_two_mul_add_one (L : ℕ) :
    ‖(1 / (2 * (L : ℝ) + 1) : ℂ)‖ = 1 / (2 * (L : ℝ) + 1) := by
  rw [show (1 / (2 * (L : ℝ) + 1) : ℂ) = ((1 / (2 * (L : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_phiTilde_avg_sub_le {N : ℕ} (hN : 1 ≤ N) {Q : ℝ} (hQ : 1 ≤ Q)
    {β : ℝ} (hβ : |β| ≤ Q / (N : ℝ)) {n : ℤ} (hn1 : 1 ≤ n) (hnN : n ≤ (N : ℤ)) :
    ‖(1 / (2 * (shortIntervalL N Q : ℝ) + 1) : ℂ) *
        (∑ t ∈ Finset.Icc (n - (shortIntervalL N Q : ℤ)) (n + (shortIntervalL N Q : ℤ)),
          phiTilde N β t) - phiTilde N β n‖ ≤ 40 / Q ^ 2 := by
  set L : ℕ := shortIntervalL N Q
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hL0 : L = 0
  · have hzero : ‖(1 / (2 * (L : ℝ) + 1) : ℂ) *
        (∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiTilde N β t) -
        phiTilde N β n‖ = 0 := by simp [hL0]
    rw [hzero]
    positivity
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have h2L1_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
    have hdiff : (1 / (2 * (L : ℝ) + 1) : ℂ) *
          (∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiTilde N β t) - phiTilde N β n =
        (1 / (2 * (L : ℝ) + 1) : ℂ) * ∑ h ∈ Finset.Icc 1 L,
          (phiTilde N β (n + (h : ℤ)) + phiTilde N β (n - (h : ℤ)) - 2 * phiTilde N β n) := by
      rw [← sum_Icc_symm_sub_mul (phiTilde N β) n L]; push_cast
      field_simp [show (2 * (L : ℂ) + 1) ≠ 0 by exact_mod_cast h2L1_pos.ne']
    have hw_le1 : |1 - (n : ℝ) / (N : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(div_le_one hN_pos).mpr (by exact_mod_cast hnN : (n : ℝ) ≤ N)],
       by linarith [div_nonneg (by exact_mod_cast (by omega : 0 ≤ n) : (0 : ℝ) ≤ n) hN_pos.le]⟩
    have hterm : ∀ h ∈ Finset.Icc 1 L,
        ‖phiTilde N β (n + (h : ℤ)) + phiTilde N β (n - (h : ℤ)) - 2 * phiTilde N β n‖ ≤
          80 * (Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 := fun h _ ↦ by
      have hpm (s : ℝ) : CircleMethod.stdExp (β * ((n : ℝ) + s)) =
          CircleMethod.stdExp (β * (n : ℝ)) * CircleMethod.stdExp (β * s) := by
        rw [mul_add, CircleMethod.stdExp_add]
      have hid : phiTilde N β (n + (h : ℤ)) + phiTilde N β (n - (h : ℤ)) - 2 * phiTilde N β n =
          CircleMethod.stdExp (β * (n : ℝ)) * (((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) *
              (CircleMethod.stdExp (β * (h : ℝ)) + CircleMethod.stdExp (-(β * (h : ℝ))) - 2) -
              (((h : ℝ) / (N : ℝ) : ℝ) : ℂ) *
                (CircleMethod.stdExp (β * (h : ℝ)) - CircleMethod.stdExp (-(β * (h : ℝ))))) := by
        dsimp only [phiTilde]; push_cast
        rw [hpm (h : ℝ), show (n : ℝ) - (h : ℝ) = (n : ℝ) + -(h : ℝ) by ring,
          hpm (-(h : ℝ)), mul_neg]
        ring
      have hbh_sq : (β * (h : ℝ)) ^ 2 ≤ (Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 := by
        have hba : |β * (h : ℝ)| ≤ (Q / (N : ℝ)) * (h : ℝ) := by
          rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg h)
        exact (sq_abs (β * (h : ℝ)) ▸ pow_le_pow_left₀ (abs_nonneg _) hba 2).trans_eq (by ring)
      have hc1 : ‖((1 - (n : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            (CircleMethod.stdExp (β * (h : ℝ)) + CircleMethod.stdExp (-(β * (h : ℝ))) - 2)‖ ≤
          4 * Real.pi ^ 2 * (Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul hw_le1 (norm_stdExp_add_neg_sub_two_le _) (norm_nonneg _)
          zero_le_one).trans ?_
        rw [one_mul, show 4 * Real.pi ^ 2 * (Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 =
          4 * Real.pi ^ 2 * ((Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2) by ring]; gcongr
      have hc2 : ‖(((h : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            (CircleMethod.stdExp (β * (h : ℝ)) - CircleMethod.stdExp (-(β * (h : ℝ))))‖ ≤
          4 * Real.pi * (Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 := by
        have hb : ‖CircleMethod.stdExp (β * (h : ℝ)) - CircleMethod.stdExp (-(β * (h : ℝ)))‖ ≤
            4 * Real.pi * (Q / (N : ℝ)) * (h : ℝ) := by
          have hb0 := CircleMethod.norm_stdExp_sub_stdExp_le (β * (h : ℝ)) (-(β * (h : ℝ)))
          rw [show β * (h : ℝ) - -(β * (h : ℝ)) = 2 * (β * (h : ℝ)) by ring, abs_mul,
            abs_of_pos two_pos, abs_mul, Nat.abs_cast] at hb0
          have hbh_le : |β| * (h : ℝ) ≤ (Q / (N : ℝ)) * (h : ℝ) :=
            mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg h)
          exact hb0.trans (by nlinarith [Real.pi_pos])
        have hQ_sq : Q ≤ Q ^ 2 := (le_mul_of_one_le_right hQ_pos.le hQ).trans_eq (sq Q).symm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
        rw [show ((h : ℝ) / (N : ℝ)) * (4 * Real.pi * (Q / (N : ℝ)) * (h : ℝ)) =
          4 * Real.pi * (Q / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 by ring]; gcongr
      rw [hid, norm_mul, CircleMethod.norm_stdExp, one_mul]
      have hpi4 : 4 * Real.pi ^ 2 + 4 * Real.pi ≤ 80 := by nlinarith [Real.pi_pos, Real.pi_le_four]
      have hnn : (0 : ℝ) ≤ (Q ^ 2 / (N : ℝ) ^ 2) * (h : ℝ) ^ 2 := by positivity
      exact (norm_sub_le _ _).trans ((add_le_add hc1 hc2).trans (by nlinarith))
    have hL_sq : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / Q ^ 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg L)
        (Nat.floor_le (by positivity) : (L : ℝ) ≤ (N : ℝ) / Q ^ 2) 2
      rwa [div_pow, ← pow_mul] at this
    have hsum_sq : (1 / (2 * (L : ℝ) + 1)) * ∑ h ∈ Finset.Icc 1 L, (h : ℝ) ^ 2 ≤
        (L : ℝ) ^ 2 / 3 := by
      have h6 := six_mul_sum_Icc_sq L; have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ h2L1_pos (by norm_num)]; nlinarith
    rw [hdiff, norm_mul, norm_one_div_two_mul_add_one]
    have havg : (1 / (2 * (L : ℝ) + 1)) *
          ‖∑ h ∈ Finset.Icc 1 L,
            (phiTilde N β (n + (h : ℤ)) + phiTilde N β (n - (h : ℤ)) - 2 * phiTilde N β n)‖ ≤
        80 * (Q ^ 2 / (N : ℝ) ^ 2) *
          ((1 / (2 * (L : ℝ) + 1)) * ∑ h ∈ Finset.Icc 1 L, (h : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
        (by positivity)).trans_eq (by rw [← Finset.mul_sum]; ring)
    have hq_nn : 0 ≤ 80 * (Q ^ 2 / (N : ℝ) ^ 2) := by positivity
    refine havg.trans ((mul_le_mul_of_nonneg_left hsum_sq hq_nn).trans ?_)
    have hL_bound : 80 * (Q ^ 2 / (N : ℝ) ^ 2) * ((L : ℝ) ^ 2 / 3) ≤
        120 * (Q ^ 2 / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 / Q ^ 4) / 3) := by
      have h1 := mul_le_mul_of_nonneg_left hL_sq (by positivity : 0 ≤ Q ^ 2 / (N : ℝ) ^ 2)
      nlinarith [mul_nonneg (by positivity : 0 ≤ Q ^ 2 / (N : ℝ) ^ 2) (sq_nonneg (L : ℝ))]
    exact hL_bound.trans_eq (by field_simp [hN_pos.ne', hQ_pos.ne']; ring)

private lemma norm_phiFejer_avg_sub_le_of_gt_L {N : ℕ} (hN : 1 ≤ N) {Q : ℝ} (hQ : 1 ≤ Q)
    {β : ℝ} (hβ : |β| ≤ Q / (N : ℝ)) {n : ℤ}
    (hnL : (shortIntervalL N Q : ℤ) + 1 ≤ n) (hnN : n ≤ (N : ℤ)) :
    ‖(1 / (2 * (shortIntervalL N Q : ℝ) + 1) : ℂ) *
        (∑ t ∈ Finset.Icc (n - (shortIntervalL N Q : ℤ)) (n + (shortIntervalL N Q : ℤ)),
          phiFejer N β t) - phiFejer N β n‖ ≤ 42 * Q ^ (-2 : ℝ) := by
  set L : ℕ := shortIntervalL N Q; have hn1 : 1 ≤ n := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have h2L1_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hpt : ∀ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)),
      ‖phiFejer N β t - phiTilde N β t‖ ≤ (L : ℝ) / (N : ℝ) := fun t ht ↦ by
    rw [Finset.mem_Icc] at ht; dsimp only [phiFejer, phiTilde]
    by_cases htN : t ≤ (N : ℤ)
    · rw [fejerWeight_of_mem (by omega) htN, sub_self, norm_zero]; positivity
    · rw [fejerWeight_of_not_mem (by omega), Complex.ofReal_zero, zero_mul, zero_sub, norm_neg,
        norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1_lt : 1 < (t : ℝ) / N :=
        (one_lt_div hN_pos).mpr (by exact_mod_cast (by omega : (N : ℤ) < t))
      have ht_le : (t : ℝ) ≤ (N : ℝ) + L := by exact_mod_cast (by omega : t ≤ (N : ℤ) + (L : ℤ))
      rw [abs_of_neg (by linarith), neg_sub,
        show (t : ℝ) / N - 1 = ((t : ℝ) - N) / N by field_simp [hN_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hL_le : (L : ℝ) / (N : ℝ) ≤ 1 / Q ^ 2 := by
    rw [div_le_div_iff₀ hN_pos (sq_pos_of_pos hQ_pos), one_mul]
    exact (le_div_iff₀ (sq_pos_of_pos hQ_pos)).mp (Nat.floor_le (by positivity))
  have hcut : ‖(1 / (2 * (L : ℝ) + 1) : ℂ) *
        (∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiFejer N β t) -
      (1 / (2 * (L : ℝ) + 1) : ℂ) *
        (∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiTilde N β t)‖ ≤ 1 / Q ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_one_div_two_mul_add_one]
    refine ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt))
      (by positivity)).trans_eq ?_).trans hL_le
    rw [Finset.sum_const, nsmul_eq_mul, card_Icc_int_two_mul_add_one]; field_simp [h2L1_pos.ne']
  rw [show phiFejer N β n = phiTilde N β n by
    dsimp only [phiFejer, phiTilde]; rw [fejerWeight_of_mem hn1 hnN]]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hcut (norm_phiTilde_avg_sub_le hN hQ hβ hn1 hnN)).trans ?_)
  rw [← inv_sq_eq_rpow_neg_two hQ_pos.le]
  linarith [show 0 ≤ (Q ^ 2)⁻¹ by positivity, show 1 / Q ^ 2 + 40 / Q ^ 2 = 41 * (Q ^ 2)⁻¹ by ring]

private lemma norm_phiFejer_avg_sub_le_two (N : ℕ) (Q β : ℝ) (n : ℤ) :
    ‖(1 / (2 * (shortIntervalL N Q : ℝ) + 1) : ℂ) *
        (∑ t ∈ Finset.Icc (n - (shortIntervalL N Q : ℤ)) (n + (shortIntervalL N Q : ℤ)),
          phiFejer N β t) - phiFejer N β n‖ ≤ 2 := by
  set L : ℕ := shortIntervalL N Q; have h2L1_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hphi_le1 : ∀ t : ℤ, ‖phiFejer N β t‖ ≤ 1 := fun t ↦ by
    dsimp only [phiFejer]
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (fejerWeight_nonneg N t)]
    exact fejerWeight_le_one N t
  have havg_le1 : ‖(1 / (2 * (L : ℝ) + 1) : ℂ) *
      ∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiFejer N β t‖ ≤ 1 := by
    rw [norm_mul, norm_one_div_two_mul_add_one]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun t _ ↦ hphi_le1 t)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_int_two_mul_add_one,
      one_div_mul_cancel h2L1_pos.ne']
  exact (norm_sub_le _ _).trans (by linarith [hphi_le1 n])

/-- General short-interval Fourier reduction:
for any function $G : \mathbb{Z} \to \mathbb{R}$ supported on $[1, N]$, $N \ge 1$, $Q \ge 1$,
and $|\beta| \le Q / N$, replacing $\widehat{Gw}(a/q + \beta)$ by the Fejér-weighted sum of
short-interval averages incurs error at most
$42 Q^{-2} \sum_{1 \le n \le N} |G(n)| + 2 \sum_{1 \le n \le \min(N, L)} |G(n)|$. -/
theorem norm_fourierHat_fejerWeight_sub_shortInterval_general_le
    {N : ℕ} (hN : 1 ≤ N) {Q : ℝ} (hQ : 1 ≤ Q) (G : ℤ → ℝ)
    (hG : ∀ n : ℤ, ¬(1 ≤ n ∧ n ≤ (N : ℤ)) → G n = 0)
    (q : ℕ) (a : ℤ) {β : ℝ} (hβ : |β| ≤ Q / (N : ℝ)) :
    ‖CircleMethod.trigPoly (fun n ↦ ((G n * fejerWeight N n : ℝ) : ℂ)) 0 N
        ((a : ℝ) / (q : ℝ) + β) -
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ((1 / (2 * (shortIntervalL N Q : ℝ) + 1) : ℂ) *
            ∑ n ∈ Finset.Icc (t - (shortIntervalL N Q : ℤ)) (t + (shortIntervalL N Q : ℤ)),
              (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))) *
            (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))‖ ≤
      42 * Q ^ (-2 : ℝ) * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |G n|) +
        2 * (∑ n ∈ Finset.Icc (1 : ℤ) (min (N : ℤ) (shortIntervalL N Q : ℤ)), |G n|) := by
  set L : ℕ := shortIntervalL N Q
  have hswap :
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), ((1 / (2 * (L : ℝ) + 1) : ℂ) *
            ∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
              (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))) *
            (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ)) =
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) *
            ((1 / (2 * (L : ℝ) + 1) : ℂ) *
              ∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiFejer N β t) := by
    have h1 : ∀ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), ((1 / (2 * (L : ℝ) + 1) : ℂ) *
          ∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
            (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))) *
          (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ)) =
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), if t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)) then
          (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) *
            ((1 / (2 * (L : ℝ) + 1) : ℂ) * phiFejer N β t) else 0 := fun t _ ↦ by
      have ht_eq : ∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
            (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) =
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), if t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)) then
            (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) else 0 := by
        rw [← Finset.sum_filter]; refine (Finset.sum_subset (fun n hn ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega) fun n hn hnot ↦ ?_).symm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn hnot
        simp [hG n (fun hc ↦ hnot ⟨hc, by omega⟩)]
      rw [ht_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> [(dsimp only [phiFejer]; ring); simp]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_subset (fun t ht ↦ (Finset.mem_filter.mp ht).2) fun t ht hnot ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hnot
    simp [phiFejer, fejerWeight_of_not_mem (fun hc ↦ hnot ⟨hc, ht⟩)]
  have hhat :
      CircleMethod.trigPoly (fun n ↦ ((G n * fejerWeight N n : ℝ) : ℂ)) 0 N
          ((a : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) * phiFejer N β n := by
    rw [CircleMethod.trigPoly_def, Ioc_zero_eq_Icc_one]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [phiFejer]
    rw [Complex.ofReal_mul, show (n : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
      (a : ℝ) * (n : ℝ) / (q : ℝ) + β * (n : ℝ) by ring, CircleMethod.stdExp_add]; ring
  rw [hswap, hhat, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ‖(G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) * phiFejer N β n -
          (G n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) *
            ((1 / (2 * (L : ℝ) + 1) : ℂ) *
              ∑ t ∈ Finset.Icc (n - (L : ℤ)) (n + (L : ℤ)), phiFejer N β t)‖ ≤
        42 * Q ^ (-2 : ℝ) * |G n| + if n ≤ (L : ℤ) then 2 * |G n| else 0 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; rw [← mul_sub, norm_mul, norm_mul, CircleMethod.norm_stdExp,
      mul_one, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    by_cases hnL : n ≤ (L : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnL h)]
      have hQ_nn : 0 ≤ Q ^ (-2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hQ) _
      nlinarith [abs_nonneg (G n), mul_nonneg (by positivity : 0 ≤ 42 * Q ^ (-2 : ℝ))
        (abs_nonneg (G n)),
        mul_le_mul_of_nonneg_left (norm_phiFejer_avg_sub_le_two N Q β n) (abs_nonneg (G n))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnL), add_zero]
      exact (mul_le_mul_of_nonneg_left (norm_phiFejer_avg_sub_le_of_gt_L hN hQ hβ (by omega) hn.2)
        (abs_nonneg (G n))).trans_eq (mul_comm _ _)
  have hfilt : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (if n ≤ (L : ℤ) then 2 * |G n| else 0) =
      2 * ∑ n ∈ Finset.Icc (1 : ℤ) (min (N : ℤ) (L : ℤ)), |G n| := by
    rw [← Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hfilt]

/-- Short-interval Fourier reduction for $\widehat{gw}$
(`\label{gw hat as short interval sum plus error}` combined with `\label{L1 norm of g}`):
for every $\varepsilon > 0$ there exists $C > 0$ such that under $1 \le Q \le N$, $1 \le R \le N$,
$(1 < T \lor R Q^2 \le N)$, $q \ge 1$, and $|\beta| \le Q / N$,
$\bigl\|\widehat{gw}(a/q + \beta) - \sum_{1 \le t \le N} H_{q,a}(t)\,w(t)\,e(\beta t)\bigr\|
\le C N^{1+\varepsilon} Q^{-2}$. -/
theorem norm_fourierHat_proofG_fejerWeight_sub_shortIntervalH_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ Q → Q ≤ (N : ℝ) → 1 ≤ R → R ≤ (N : ℝ) → (1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) →
      ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ) (β : ℝ), |β| ≤ Q / (N : ℝ) →
      ‖CircleMethod.trigPoly (fun n ↦ ((proofG N R Q T n * fejerWeight N n : ℝ) : ℂ)) 0 N
          ((a : ℝ) / (q : ℝ) + β) -
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          shortIntervalH N R Q T q a t * (fejerWeight N t : ℂ) *
            CircleMethod.stdExp (β * (t : ℝ))‖ ≤
        C * (N : ℝ) ^ (1 + ε) * Q ^ (-2 : ℝ) := by
  obtain ⟨C₁, _, hL1⟩ := sum_abs_proofG_le hε
  obtain ⟨C₂, _, hBdy⟩ := sum_Icc_shortIntervalL_abs_proofG_le hε
  refine ⟨42 * C₁ + 2 * C₂, by positivity, fun N hN R Q T hQ hQN hR hRN hTR q _ a β hβ ↦ ?_⟩
  have hgen := norm_fourierHat_fejerWeight_sub_shortInterval_general_le hN hQ (proofG N R Q T)
    (fun _ hn ↦ proofG_of_not_mem R Q T hn) q a hβ
  have h1 := hL1 N hN R Q T hR hRN hQ hQN; have h2 := hBdy N hN R Q T hR hRN hQ hQN hTR
  simp_rw [shortIntervalH_def] at *
  linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 42)]

end Papers.arxiv_2609_14471

end

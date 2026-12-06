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

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2609_14471.Defs
public import Papers.arxiv_2609_14471.ShortIntervalMultSum

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2609_14471.FejerKernel
import Papers.arxiv_2609_14471.FourierCloseness
import Papers.arxiv_2609_14471.ShortIntervalDecomp
import Papers.arxiv_2609_14471.ShortIntervalError
import Papers.arxiv_2609_14471.ShortIntervalReduction

/-!
# Major Arc Lower Bound and Origin Estimate (`arXiv:2609.14471`)

This module formalizes Section 5B, Proposition 2.4, and
Proposition 2.5 of Qijun Gu and Minh Quang Nguyễn's conditional
power-saving bound for Sárközy's theorem on shifted primes (`arXiv:2609.14471v4`,
`conditional_paper_v4.tex`, lines 241–258 and 806–839). All declarations except the headline
Dirichlet-GRH companion `re_fourierHat_proofF_ge_near_zero` compile under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.exists_reduced_majorArc_params`:
  Extracts coprime approximation parameters $a/q + \beta = \alpha$ with $1 \le q \le Q$,
  $\gcd(a, q) = 1$, and $|\beta| \le Q/N$ from $\alpha \in \mathfrak{M}(Q)$.
- `Papers.arxiv_2609_14471.norm_fourierHat_proofG_fejerWeight_sub_mainHZero_fejer_le`:
  Unified major-arc approximation error bound comparing $\widehat{gw}(a/q + \beta)$ with
  $H_0(q, a) \sum_{1 \le t \le N} w(t) e(\beta t)$.
- `Papers.arxiv_2609_14471.re_fourierHat_proofG_fejerWeight_ge_of_mem_majorArc`:
  Proposition 2.4, establishing
  $\mathrm{Re}(\widehat{gw}(\alpha)) \ge -C N^\varepsilon (N Q^{-\theta} + N T^{-\theta} +
  R Q^4 T^3)$ on $\alpha \in \mathfrak{M}(Q)$.
- `Papers.arxiv_2609_14471.re_fourierHat_proofG_fejerWeight_ge_sub_error_near_zero`,
  `Papers.arxiv_2609_14471.re_fourierHat_proofG_fejerWeight_ge_near_zero`,
  `Papers.arxiv_2609_14471.re_fourierHat_proofF_ge_near_zero_of_grh`,
  `Papers.arxiv_2609_14471.re_fourierHat_proofF_ge_near_zero`:
  Proposition 2.5, giving $\mathrm{Re}(\widehat{gw}(\alpha)) \gg N$
  and (under GRH, with standard-axiom `_of_grh` companion and Dirichlet-GRH headline)
  $\mathrm{Re}(\widehat{f}(\alpha)) \gg N$ for $|\alpha| \le \eta / N$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 2 (lines 241–258) and
  Section 5 (lines 806–839).

## Formalization Notes

None in the statements of this module (relying on the repaired lower-cutoff boundary and
$q^\varepsilon$ estimates in `ShortIntervalReduction.lean`, `ShortIntervalError.lean`, and
`ShortIntervalDecomp.lean`).
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Reduced major-arc coordinates and Fejér-kernel real-part bounds -/

/-- From membership $\alpha \in \mathfrak{M}(Q)$ with $N, Q \in \mathbb{R}$, extract reduced
parameters $1 \le q \le Q$, $a \in \mathbb{Z}$ with $\gcd(a, q) = 1$, and $\beta \in \mathbb{R}$
satisfying $\alpha = a/q + \beta$ and $|\beta| \le Q/N$. -/
theorem exists_reduced_majorArc_params {N : ℕ} {Q α : ℝ} (hα : α ∈ majorArc N Q) :
    ∃ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ Int.gcd a q = 1 ∧
      α = (a : ℝ) / (q : ℝ) + β ∧ |β| ≤ Q / (N : ℝ) := by
  rw [mem_majorArc_iff] at hα
  rcases hα.2 with ⟨q', hq'1, hq'Q, a', hdist⟩
  set g : ℕ := Int.gcd a' q'
  have hg_dvd_q' : g ∣ q' := Int.ofNat_dvd.mp (Int.gcd_dvd_right a' q')
  have hg_dvd_a' : (g : ℤ) ∣ a' := Int.gcd_dvd_left a' q'
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_q' hq'1
  set q : ℕ := q' / g
  set a0 : ℤ := a' / (g : ℤ)
  have hq'_eq : q' = g * q := (Nat.mul_div_cancel' hg_dvd_q').symm
  have ha'_eq : a' = (g : ℤ) * a0 := (Int.mul_ediv_cancel' hg_dvd_a').symm
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq'1 hg_dvd_q') hg1
  have hqQ : (q : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (Nat.div_le_self q' g)).trans hq'Q
  have hcop0 : Int.gcd a0 q = 1 := by
    set d : ℕ := Int.gcd a0 q
    have hd_q : d ∣ q := Int.ofNat_dvd.mp (Int.gcd_dvd_right a0 q)
    have hd_a0 : (d : ℤ) ∣ a0 := Int.gcd_dvd_left a0 q
    have hdg_q' : g * d ∣ q' := hq'_eq ▸ mul_dvd_mul_left g hd_q
    have hdg_a' : ((g * d : ℕ) : ℤ) ∣ a' := by
      rw [ha'_eq, Nat.cast_mul]
      exact mul_dvd_mul_left (g : ℤ) hd_a0
    have hdg_a'_nat : g * d ∣ a'.natAbs := Int.ofNat_dvd_left.mp hdg_a'
    have hdg_g : g * d ∣ g := Nat.dvd_gcd hdg_a'_nat hdg_q'
    have hd1 : d ∣ 1 := by
      have hdg_1g : g * d ∣ g * 1 := by simpa only [mul_one] using hdg_g
      exact Nat.dvd_of_mul_dvd_mul_left hg1 hdg_1g
    exact Nat.eq_one_of_dvd_one hd1
  have hfrac0 : (a' : ℝ) / (q' : ℝ) = (a0 : ℝ) / (q : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hq'_eq, ha'_eq]
    push_cast
    field_simp [hg_ne, hq_ne]
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (α - (a' : ℝ) / (q' : ℝ))
  set a : ℤ := a0 + m * (q : ℤ)
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hcop : Int.gcd a q = 1 := by
    set d : ℕ := Int.gcd a q
    have hd_q : d ∣ q := Int.ofNat_dvd.mp (Int.gcd_dvd_right a q)
    have hd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a q
    have hd_mq : (d : ℤ) ∣ m * (q : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd_q) m
    have hd_a0 : (d : ℤ) ∣ a0 := by
      have hsub := dvd_sub hd_a hd_mq
      simpa [a] using hsub
    have hd_d0 : d ∣ Int.gcd a0 q := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hd_a0) hd_q
    rw [hcop0] at hd_d0
    exact Nat.eq_one_of_dvd_one hd_d0
  have hfrac : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) + (m : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfrac0]
    dsimp only [a]
    push_cast
    field_simp [hq_ne]
  have hβ : |β| ≤ Q / (N : ℝ) := by
    have hβ_eq : β = α - (a' : ℝ) / (q' : ℝ) - (m : ℝ) := by
      dsimp only [β]
      rw [hfrac]
      ring
    rw [hβ_eq, ← hm]
    exact hdist
  exact ⟨q, a, β, hq1, hqQ, hcop, by dsimp only [β]; ring, hβ⟩

private lemma two_mul_sum_Icc_nat (N : ℕ) :
    2 * ∑ t ∈ Finset.Icc 1 N, (t : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]
    push_cast
    ring

/-- Real part of the Fejér exponential sum $\sum_{1 \le t \le N} w(t) e(\beta t)$ as a cosine
sum over $1 \le t \le N$. -/
theorem sum_Icc_fejerWeight_stdExp_re_eq (N : ℕ) (β : ℝ) :
    (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))).re =
      ∑ t ∈ Finset.Icc 1 N, (1 - (t : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * β * (t : ℝ)) := by
  rw [Complex.re_sum]
  refine Finset.sum_nbij Int.toNat ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    omega
  · intro t₁ ht₁ t₂ ht₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    omega
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_Icc] at ht
    exact ⟨(t : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_eq : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [fejerWeight_of_mem ht.1 ht.2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, CircleMethod.stdExp_def]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((β * (t : ℝ) : ℝ) : ℂ) =
        (((2 * Real.pi * β * (t.toNat : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← ht_eq]
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re, ht_eq]

/-- Unconditional lower bound $\mathrm{Re}\!\left(\sum_{1 \le t \le N} w(t) e(\beta t)\right)
\ge -\frac{1}{2}$ from `\label{A.4 in Green}`. -/
theorem sum_Icc_fejerWeight_stdExp_re_ge_neg_half (N : ℕ) (β : ℝ) :
    -(1 / 2 : ℝ) ≤
      (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))).re := by
  rw [sum_Icc_fejerWeight_stdExp_re_eq]
  exact fejer_cos_sum_ge_neg_half N β

/-- Small-angle Fejér lower bound near the origin: for $N \ge 2$ and $|\alpha| \le \frac{1}{8N}$,
$\mathrm{Re}\!\left(\sum_{1 \le t \le N} w(t) e(\alpha t)\right) \ge \frac{N}{8}$. -/
theorem sum_Icc_fejerWeight_stdExp_re_ge_of_abs_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα : |α| ≤ (1 / 8 : ℝ) / (N : ℝ)) :
    (1 / 8 : ℝ) * (N : ℝ) ≤
      (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (fejerWeight N t : ℂ) * CircleMethod.stdExp (α * (t : ℝ))).re := by
  rw [sum_Icc_fejerWeight_stdExp_re_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ t ∈ Finset.Icc 1 N,
      (1 / 2 : ℝ) * (1 - (t : ℝ) / (N : ℝ)) ≤
        (1 - (t : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * α * (t : ℝ)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have ht_le : (t : ℝ) ≤ N := Nat.cast_le.mpr ht.2
    have hw_nn : 0 ≤ 1 - (t : ℝ) / (N : ℝ) := sub_nonneg.mpr ((div_le_one hN_pos).mpr ht_le)
    have habs : |2 * Real.pi * α * (t : ℝ)| ≤ Real.pi / 3 := by
      have h1 : |2 * Real.pi * α * (t : ℝ)| = 2 * Real.pi * |α| * (t : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg ht_nn]
      have h2 : 2 * Real.pi * |α| * (t : ℝ) ≤ 2 * Real.pi * ((1 / 8 : ℝ) / (N : ℝ)) * (N : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hα Real.two_pi_pos.le) ht_le ht_nn (by positivity)
      have h3 : 2 * Real.pi * ((1 / 8 : ℝ) / (N : ℝ)) * (N : ℝ) = Real.pi / 4 := by
        field_simp [hN_pos.ne']
        ring
      linarith [Real.pi_pos]
    have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * α * (t : ℝ)) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) habs
    nlinarith
  have hsum_w : ∑ t ∈ Finset.Icc 1 N, (1 - (t : ℝ) / (N : ℝ)) = ((N : ℝ) - 1) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one, ← Finset.sum_div]
    have h2 := two_mul_sum_Icc_nat N
    field_simp [hN_pos.ne']
    linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  calc (1 / 8 : ℝ) * (N : ℝ)
      ≤ (1 / 2 : ℝ) * (((N : ℝ) - 1) / 2) := by linarith
    _ = ∑ t ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (1 - (t : ℝ) / (N : ℝ)) := by
        rw [← Finset.mul_sum, hsum_w]
    _ ≤ ∑ t ∈ Finset.Icc 1 N,
          (1 - (t : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * α * (t : ℝ)) :=
        Finset.sum_le_sum hterm

/-! ### Unified error estimate and Proposition 2.4 -/

/-- Shared major-arc approximation error bound combining `\label{gw hat as short interval sum
plus error}`, `ShortIntervalError`, and `ShortIntervalDecomp`:
around $a/q$ with $\gcd(a, q) = 1$, $1 \le q \le Q$, $|\beta| \le Q/N$, and $Q \le C_0 R$,
$\bigl\|\widehat{gw}(a/q + \beta) - H_0(q, a)\sum_{1 \le t \le N} w(t) e(\beta t)\bigr\|
\le C N^\varepsilon (N Q^{-\theta} + N T^{-\theta} + q R Q^3 T^3)$. -/
theorem norm_fourierHat_proofG_fejerWeight_sub_mainHZero_fejer_le {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ Q → Q ^ 2 ≤ (N : ℝ) → 1 ≤ R → R ≤ (N : ℝ) → Q ≤ C₀ * R → 1 ≤ T →
      (1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Q → ∀ (a : ℤ), Int.gcd a q = 1 →
      ∀ (β : ℝ), |β| ≤ Q / (N : ℝ) →
      ‖CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N
          ((a : ℝ) / (q : ℝ) + β) -
        (shortIntervalMainHZero q a : ℂ) *
          ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))‖ ≤
        C * (N : ℝ) ^ ε *
          ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ) + (q : ℝ) * R * Q ^ 3 * T ^ 3) := by
  obtain ⟨C₁, hC₁, hred⟩ := norm_fourierHat_proofG_fejerWeight_sub_shortIntervalH_le hε
  obtain ⟨C₂, hC₂, herr⟩ := norm_sum_shortIntervalE_fejerWeight_le hε
  obtain ⟨C₃, hC₃, hdecomp⟩ := norm_shortIntervalMainH_sub_mainHZero_le_of_le hθ0 hθ1 hε hC₀
  refine ⟨C₁ + C₂ + C₃, by positivity,
    fun N hN R Q T hQ hQ2N hR hRN hQR hT hTR q hq hqQ a hcop β hβ ↦ ?_⟩
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hQN : Q ≤ (N : ℝ) := ((le_mul_of_one_le_right hQ_pos.le hQ).trans_eq (sq Q).symm).trans hQ2N
  have hqN : (q : ℝ) ≤ (N : ℝ) := hqQ.trans hQN
  have hQ_rpow : Q ^ (-2 : ℝ) ≤ Q ^ (-θ) :=
    Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN_eps_nn : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg hN_nn ε
  have hQ_negθ_nn : 0 ≤ Q ^ (-θ) := Real.rpow_nonneg hQ_pos.le (-θ)
  have hT_negθ_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (zero_lt_one.trans_le hT).le (-θ)
  let Ghat : ℂ :=
    CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N
      ((a : ℝ) / (q : ℝ) + β)
  let SH : ℂ := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    shortIntervalH N R Q T q a t * (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))
  let Wsum : ℂ := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))
  have hWsum_norm : ‖Wsum‖ ≤ (N : ℝ) := by
    have hcard : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by
      rw [Int.card_Icc, show ((N : ℤ) + 1 - 1).toNat = N by omega]
    have hterm : ∀ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖(fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))‖ ≤ (1 : ℝ) := by
      intro t _
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fejerWeight_nonneg N t)]
      exact fejerWeight_le_one N t
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard])
  have h1 : ‖Ghat - SH‖ ≤ C₁ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ)) := by
    have hr := hred N hN R Q T hQ hQN hR hRN hTR q hq a β hβ
    have hpow : (N : ℝ) ^ (1 + ε) = (N : ℝ) ^ ε * (N : ℝ) := by
      rw [Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one, mul_comm]
    rw [hpow] at hr
    simp_rw [Complex.ofReal_mul] at hr
    calc ‖Ghat - SH‖
        ≤ C₁ * ((N : ℝ) ^ ε * (N : ℝ)) * Q ^ (-2 : ℝ) := hr
      _ = C₁ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-2 : ℝ)) := by ring
      _ ≤ C₁ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ)) := by gcongr
  have h2 : ‖SH - shortIntervalMainH R Q T q a * Wsum‖ ≤
      C₂ * (N : ℝ) ^ ε * ((q : ℝ) * R * Q ^ 3 * T ^ 3 + (N : ℝ) * Q ^ (-θ)) := by
    have hsub : SH - shortIntervalMainH R Q T q a * Wsum =
        ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a) *
            (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ)) := by
      dsimp only [SH, Wsum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hsub]
    refine (herr N hN R Q T hQ hQ2N hR hRN hT hTR q hq a hcop β).trans ?_
    calc C₂ * ((q : ℝ) * R * Q ^ 3 * T ^ 3 + (N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε
        = C₂ * (N : ℝ) ^ ε * ((q : ℝ) * R * Q ^ 3 * T ^ 3 + (N : ℝ) * Q ^ (-2 : ℝ)) := by ring
      _ ≤ C₂ * (N : ℝ) ^ ε * ((q : ℝ) * R * Q ^ 3 * T ^ 3 + (N : ℝ) * Q ^ (-θ)) := by gcongr
  have h3 : ‖(shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)) * Wsum‖ ≤
      C₃ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ)) := by
    rw [norm_mul]
    have hd := hdecomp hN hR hRN hQ hQN hQR hT hq hqN a
    calc ‖shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)‖ * ‖Wsum‖
        ≤ (C₃ * (N : ℝ) ^ ε * (Q ^ (-θ) + T ^ (-θ))) * (N : ℝ) :=
          mul_le_mul hd hWsum_norm (norm_nonneg _) (by positivity)
      _ = C₃ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ)) := by ring
  have hsplit : Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum =
      (Ghat - SH) + (SH - shortIntervalMainH R Q T q a * Wsum) +
        (shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)) * Wsum := by
    ring
  have htri : ‖Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum‖ ≤
      ‖Ghat - SH‖ + ‖SH - shortIntervalMainH R Q T q a * Wsum‖ +
        ‖(shortIntervalMainH R Q T q a - (shortIntervalMainHZero q a : ℂ)) * Wsum‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans ?_
  have hqR_nn : 0 ≤ (q : ℝ) * R * Q ^ 3 * T ^ 3 := by positivity
  have h1_nn : 0 ≤ C₁ * (N : ℝ) ^ ε * ((N : ℝ) * T ^ (-θ) + (q : ℝ) * R * Q ^ 3 * T ^ 3) := by
    positivity
  have h2_nn : 0 ≤ C₂ * (N : ℝ) ^ ε * ((N : ℝ) * T ^ (-θ)) := by positivity
  have h3_nn : 0 ≤ C₃ * (N : ℝ) ^ ε * ((q : ℝ) * R * Q ^ 3 * T ^ 3) := by positivity
  have hsum_bd :
      C₁ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ)) +
        C₂ * (N : ℝ) ^ ε * ((q : ℝ) * R * Q ^ 3 * T ^ 3 + (N : ℝ) * Q ^ (-θ)) +
        C₃ * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ)) ≤
      (C₁ + C₂ + C₃) * (N : ℝ) ^ ε *
        ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ) + (q : ℝ) * R * Q ^ 3 * T ^ 3) := by
    linarith
  linarith

/-- Major-arc lower bound on $\mathrm{Re}(\widehat{gw})$:
for every $0 < \theta < 1$, $\varepsilon > 0$, and $C_0 > 0$, there exists $C > 0$ such that
whenever $N \ge 1$, $1 \le Q$ with $Q^2 \le N$, $1 \le R \le N$, $Q \le C_0 R$, $1 \le T$ with
$(1 < T \lor R Q^2 \le N)$, and $\alpha \in \mathfrak{M}(Q)$,
$\mathrm{Re}(\widehat{gw}(\alpha)) \ge
-C N^\varepsilon (N Q^{-\theta} + N T^{-\theta} + R Q^4 T^3)$. -/
theorem re_fourierHat_proofG_fejerWeight_ge_of_mem_majorArc {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ Q → Q ^ 2 ≤ (N : ℝ) → 1 ≤ R → R ≤ (N : ℝ) → Q ≤ C₀ * R → 1 ≤ T →
      (1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) → ∀ α ∈ majorArc N Q,
      -(C * (N : ℝ) ^ ε *
          ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ) + R * Q ^ 4 * T ^ 3)) ≤
        (CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α).re := by
  obtain ⟨C_err, hCerr, herr⟩ :=
    norm_fourierHat_proofG_fejerWeight_sub_mainHZero_fejer_le hθ0 hθ1 hε hC₀
  let η₁ : ℝ := min (ε / 2) (1 / 2)
  have hη₁ : 0 < η₁ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨C_H0, hCH0, hH0_le⟩ := shortIntervalMainHZero_le_rpow hη₁
  refine ⟨C_err + C_H0 / 2, by positivity,
    fun N hN R Q T hQ hQ2N hR hRN hQR hT hTR α hα ↦ ?_⟩
  obtain ⟨q, a, β, hq, hqQ, hcop, rfl, hβ⟩ := exists_reduced_majorArc_params hα
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmain_pos : 0 < shortIntervalMainHZero q a := shortIntervalMainHZero_pos hq a
  let Ghat : ℂ :=
    CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N
      ((a : ℝ) / (q : ℝ) + β)
  let Wsum : ℂ := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))
  have hW_re : -(1 / 2 : ℝ) ≤ Wsum.re := sum_Icc_fejerWeight_stdExp_re_ge_neg_half N β
  have hmain_re : -(1 / 2 : ℝ) * shortIntervalMainHZero q a ≤
      ((shortIntervalMainHZero q a : ℂ) * Wsum).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hH0_bound : (1 / 2 : ℝ) * shortIntervalMainHZero q a ≤
      (C_H0 / 2) * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ)) := by
    have hq_exp : -1 + η₁ ≤ 0 := by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
    have hq_rpow : (q : ℝ) ^ (-1 + η₁) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq) hq_exp
    have hH0_le1 : shortIntervalMainHZero q a ≤ C_H0 :=
      (hH0_le hq a).trans (mul_le_of_le_one_right hCH0.le hq_rpow)
    have hN_eps1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    have hQθ_le_N : Q ^ θ ≤ (N : ℝ) := by
      calc Q ^ θ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ hθ1.le
        _ = Q := Real.rpow_one Q
        _ ≤ Q ^ 2 := (le_mul_of_one_le_right hQ_pos.le hQ).trans_eq (sq Q).symm
        _ ≤ (N : ℝ) := hQ2N
    have h1_le_NQθ : 1 ≤ (N : ℝ) * Q ^ (-θ) := by
      have hQθ_pos : 0 < Q ^ θ := Real.rpow_pos_of_pos hQ_pos θ
      rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, one_le_div hQθ_pos]
      exact hQθ_le_N
    have hprod_ge1 : 1 ≤ (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ)) :=
      one_le_mul_of_one_le_of_one_le hN_eps1 h1_le_NQθ
    calc (1 / 2 : ℝ) * shortIntervalMainHZero q a
        ≤ (C_H0 / 2) * 1 := by linarith
      _ ≤ (C_H0 / 2) * ((N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ))) :=
          mul_le_mul_of_nonneg_left hprod_ge1 (by positivity)
      _ = (C_H0 / 2) * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ)) := by ring
  have herr_norm := herr N hN R Q T hQ hQ2N hR hRN hQR hT hTR q hq hqQ a hcop β hβ
  have herr_re : -‖Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum‖ ≤
      (Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum).re := by
    have h := (Complex.abs_re_le_norm (Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum))
    linarith [(abs_le.mp h).1]
  have hqR_le : (q : ℝ) * R * Q ^ 3 * T ^ 3 ≤ R * Q ^ 4 * T ^ 3 := by
    have hpow : (q : ℝ) * R * Q ^ 3 * T ^ 3 ≤ Q * R * Q ^ 3 * T ^ 3 := by gcongr
    exact hpow.trans_eq (by ring)
  have hN_eps_nn : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg hN_pos.le ε
  have herr_norm' : ‖Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum‖ ≤
      C_err * (N : ℝ) ^ ε * ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ) + R * Q ^ 4 * T ^ 3) :=
    herr_norm.trans (by gcongr)
  have hGhat_re : Ghat.re =
      ((shortIntervalMainHZero q a : ℂ) * Wsum).re +
        (Ghat - (shortIntervalMainHZero q a : ℂ) * Wsum).re := by
    rw [← Complex.add_re]
    congr 1
    ring
  have hT_nn : 0 ≤ T ^ (-θ) := Real.rpow_nonneg (zero_lt_one.trans_le hT).le (-θ)
  have hRQT_nn : 0 ≤ R * Q ^ 4 * T ^ 3 := by positivity
  have hrem_nn : 0 ≤ (C_H0 / 2) * (N : ℝ) ^ ε * ((N : ℝ) * T ^ (-θ) + R * Q ^ 4 * T ^ 3) := by
    positivity
  dsimp only [Ghat] at hGhat_re
  linarith

/-! ### Proposition 2.5: positive lower bound near the origin -/

/-- Quantitative lower bound for $\mathrm{Re}(\widehat{gw}(\alpha))$ near $\alpha = 0$:
with absolute constants $\eta = 1/8$ and $c_0 > 0$, for every $0 < \theta < 1$, $\varepsilon > 0$,
and $C_0 > 0$, there exists $C > 0$ such that for $N \ge 2$, $1 \le Q$, $Q^2 \le N$,
$1 \le R \le N$, $Q \le C_0 R$, $1 \le T$, $(1 < T \lor R Q^2 \le N)$, and $|\alpha| \le \eta / N$,
$\mathrm{Re}(\widehat{gw}(\alpha)) \ge
c_0 N - C N^\varepsilon (N Q^{-\theta} + N T^{-\theta} + R Q^4 T^3)$. -/
theorem re_fourierHat_proofG_fejerWeight_ge_sub_error_near_zero {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ Q → Q ^ 2 ≤ (N : ℝ) → 1 ≤ R → R ≤ (N : ℝ) → Q ≤ C₀ * R → 1 ≤ T →
      (1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) → ∀ α : ℝ, |α| ≤ (1 / 8 : ℝ) / (N : ℝ) →
      ((15 / 128 : ℝ) * (Real.log 2) ^ 3) * (N : ℝ) -
          C * (N : ℝ) ^ ε *
            ((N : ℝ) * Q ^ (-θ) + (N : ℝ) * T ^ (-θ) + R * Q ^ 4 * T ^ 3) ≤
        (CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α).re := by
  obtain ⟨C, hC, herr⟩ :=
    norm_fourierHat_proofG_fejerWeight_sub_mainHZero_fejer_le hθ0 hθ1 hε hC₀
  refine ⟨C, hC, fun N hN R Q T hQ hQ2N hR hRN hQR hT hTR α hα ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hα_bd : |α| ≤ Q / (N : ℝ) := hα.trans (by
    exact div_le_div_of_nonneg_right (by linarith) hN_pos.le)
  have hH0_lo : (15 / 16 : ℝ) * (Real.log 2) ^ 3 ≤ shortIntervalMainHZero 1 0 := by
    simpa only [Nat.cast_one, div_one] using shortIntervalMainHZero_lower_bound (le_refl 1) 0
  have hH0_nn : 0 ≤ shortIntervalMainHZero 1 0 :=
    (shortIntervalMainHZero_pos (le_refl 1) 0).le
  let Wsum : ℂ := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    (fejerWeight N t : ℂ) * CircleMethod.stdExp (α * (t : ℝ))
  have hW_lo : (1 / 8 : ℝ) * (N : ℝ) ≤ Wsum.re :=
    sum_Icc_fejerWeight_stdExp_re_ge_of_abs_le hN hα
  have hmain_re : ((15 / 128 : ℝ) * (Real.log 2) ^ 3) * (N : ℝ) ≤
      ((shortIntervalMainHZero 1 0 : ℂ) * Wsum).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : ((15 / 16 : ℝ) * (Real.log 2) ^ 3) * ((1 / 8 : ℝ) * (N : ℝ)) ≤
        shortIntervalMainHZero 1 0 * Wsum.re :=
      mul_le_mul hH0_lo hW_lo (by positivity) hH0_nn
    linarith
  have harg : ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) + α = α := by simp
  have herr1 := herr N hN1 R Q T hQ hQ2N hR hRN hQR hT hTR 1 (le_refl 1)
    (by exact_mod_cast hQ : ((1 : ℕ) : ℝ) ≤ Q) 0 (by decide) α hα_bd
  rw [harg] at herr1
  let Ghat : ℂ :=
    CircleMethod.trigPoly (fun n ↦ (proofG N R Q T n * fejerWeight N n : ℂ)) 0 N α
  have herr_re : -‖Ghat - (shortIntervalMainHZero 1 0 : ℂ) * Wsum‖ ≤
      (Ghat - (shortIntervalMainHZero 1 0 : ℂ) * Wsum).re := by
    have h := Complex.abs_re_le_norm (Ghat - (shortIntervalMainHZero 1 0 : ℂ) * Wsum)
    linarith [(abs_le.mp h).1]
  have hQ3_le : ((1 : ℕ) : ℝ) * R * Q ^ 3 * T ^ 3 ≤ R * Q ^ 4 * T ^ 3 := by
    have hq34 : Q ^ 3 ≤ Q ^ 4 := by
      have : Q ^ 3 * 1 ≤ Q ^ 3 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
      linarith [show Q ^ 3 * Q = Q ^ 4 by ring]
    calc ((1 : ℕ) : ℝ) * R * Q ^ 3 * T ^ 3 = R * Q ^ 3 * T ^ 3 := by norm_num
      _ ≤ R * Q ^ 4 * T ^ 3 := by gcongr
  have hGhat_re : Ghat.re =
      ((shortIntervalMainHZero 1 0 : ℂ) * Wsum).re +
        (Ghat - (shortIntervalMainHZero 1 0 : ℂ) * Wsum).re := by
    rw [← Complex.add_re]
    congr 1
    ring
  have hN_eps_nn : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg hN_pos.le ε
  nlinarith [mul_nonneg hC.le hN_eps_nn]

/-- Origin-neighborhood lower bound on $\mathrm{Re}(\widehat{gw})$
(`\label{prop: f hat at 0}`, part 1):
for any scale choices $R(N), Q(N), T(N)$ satisfying $Q(N) \ll R(N)$ and sub-polynomial smallness
$N^\varepsilon (Q(N)^{-\theta} + T(N)^{-\theta} + R(N) Q(N)^4 T(N)^3 / N) \to 0$, there exist
absolute constants $0 < \eta < 1/4$ and $c > 0$ such that $\mathrm{Re}(\widehat{gw}(\alpha)) \ge
c N$ eventually for all $|\alpha| \le \eta / N$. -/
theorem re_fourierHat_proofG_fejerWeight_ge_near_zero {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) (R Q T : ℕ → ℝ)
    (hQ : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ Q N ∧ Q N ^ 2 ≤ (N : ℝ) ∧ Q N ≤ C₀ * R N)
    (hR : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ R N ∧ R N ≤ (N : ℝ))
    (hT : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ T N)
    (hTR : ∀ᶠ (N : ℕ) in Filter.atTop, 1 < T N ∨ R N * Q N ^ 2 ≤ (N : ℝ))
    (hsmall : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ ε *
        (Q N ^ (-θ) + T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3 / (N : ℝ)))
      Filter.atTop (nhds 0)) :
    ∃ (η c : ℝ), 0 < η ∧ η < 1 / 4 ∧ 0 < c ∧
      ∀ᶠ (N : ℕ) in Filter.atTop, ∀ α : ℝ, |α| ≤ η / (N : ℝ) →
        c * (N : ℝ) ≤
          (CircleMethod.trigPoly (fun n ↦ (proofG N (R N) (Q N) (T N) n * fejerWeight N n : ℂ))
            0 N α).re := by
  obtain ⟨C, hC, hsub⟩ :=
    re_fourierHat_proofG_fejerWeight_ge_sub_error_near_zero hθ0 hθ1 hε hC₀
  let c₀ : ℝ := (15 / 128 : ℝ) * (Real.log 2) ^ 3
  have hc₀ : 0 < c₀ := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  refine ⟨1 / 8, c₀ / 2, by norm_num, by norm_num, by positivity, ?_⟩
  have hsmall_ev : ∀ᶠ (N : ℕ) in Filter.atTop,
      (N : ℝ) ^ ε * (Q N ^ (-θ) + T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3 / (N : ℝ)) ≤
        c₀ / (2 * C) := by
    have hmem : Set.Iic (c₀ / (2 * C)) ∈ nhds (0 : ℝ) :=
      Iic_mem_nhds (by positivity)
    exact hsmall.eventually hmem
  filter_upwards [Filter.eventually_ge_atTop 2, hQ, hR, hT, hTR, hsmall_ev] with
    N hN2 hQN hRN hTN hTRN hsm
  intro α hα
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have herr_le : C * (N : ℝ) ^ ε *
      ((N : ℝ) * Q N ^ (-θ) + (N : ℝ) * T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3) ≤
      (c₀ / 2) * (N : ℝ) := by
    have hmul : C * (N : ℝ) *
        ((N : ℝ) ^ ε * (Q N ^ (-θ) + T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3 / (N : ℝ))) ≤
        C * (N : ℝ) * (c₀ / (2 * C)) :=
      mul_le_mul_of_nonneg_left hsm (by positivity)
    have hid1 : C * (N : ℝ) *
        ((N : ℝ) ^ ε * (Q N ^ (-θ) + T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3 / (N : ℝ))) =
        C * (N : ℝ) ^ ε *
          ((N : ℝ) * Q N ^ (-θ) + (N : ℝ) * T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3) := by
      field_simp [hN_ne]
    have hid2 : C * (N : ℝ) * (c₀ / (2 * C)) = (c₀ / 2) * (N : ℝ) := by
      field_simp [hC.ne']
    linarith
  have hbase := hsub N hN2 (R N) (Q N) (T N) hQN.1 hQN.2.1 hRN.1 hRN.2 hQN.2.2 hTN hTRN α hα
  dsimp only [c₀] at hbase herr_le ⊢
  linarith

/-- Conditional origin-neighborhood lower bound on $\mathrm{Re}(\widehat{f})$
(`\label{prop: f hat at 0}`, part 2, standard Lean axioms assuming `GeneralizedRiemannHypothesis`):
under the origin-neighborhood hypotheses together with the Fourier-closeness conditions
$R(N) \ge 2$, $R(N)^5 \le N$, and $(R(N)^{-1/2} + R(N)^4 / \sqrt{N}) Q(N) T(N)^3
(1 + \log(2N))^{10} \to 0$, there exist absolute constants $0 < \eta < 1/4$ and $c > 0$ such
that $\mathrm{Re}(\widehat{f}(\alpha)) \ge c N$ eventually for all $|\alpha| \le \eta / N$. -/
theorem re_fourierHat_proofF_ge_near_zero_of_grh (hGRH : GeneralizedRiemannHypothesis) {θ ε C₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hC₀ : 0 < C₀) (R Q T : ℕ → ℝ)
    (hQ : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ Q N ∧ Q N ^ 2 ≤ (N : ℝ) ∧ Q N ≤ C₀ * R N)
    (hR : ∀ᶠ (N : ℕ) in Filter.atTop, 2 ≤ R N ∧ R N ^ 5 ≤ (N : ℝ))
    (hT : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ T N)
    (hTR : ∀ᶠ (N : ℕ) in Filter.atTop, 1 < T N ∨ R N * Q N ^ 2 ≤ (N : ℝ))
    (hsmall : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ ε *
        (Q N ^ (-θ) + T N ^ (-θ) + R N * Q N ^ 4 * T N ^ 3 / (N : ℝ)))
      Filter.atTop (nhds 0))
    (hclose : Filter.Tendsto
      (fun N : ℕ ↦ (R N ^ (-(1 / 2 : ℝ)) + R N ^ 4 / Real.sqrt N) *
        Q N * T N ^ 3 * (1 + Real.log (2 * (N : ℝ))) ^ 10)
      Filter.atTop (nhds 0)) :
    ∃ (η c : ℝ), 0 < η ∧ η < 1 / 4 ∧ 0 < c ∧
      ∀ᶠ (N : ℕ) in Filter.atTop, ∀ α : ℝ, |α| ≤ η / (N : ℝ) →
        c * (N : ℝ) ≤
          (CircleMethod.trigPoly (fun n ↦ (proofF N (Q N) (T N) n : ℂ)) 0 N α).re := by
  have hR_le : ∀ᶠ (N : ℕ) in Filter.atTop, 1 ≤ R N ∧ R N ≤ (N : ℝ) := by
    filter_upwards [hR] with N ⟨hR2, hR5⟩
    have hR1 : 1 ≤ R N := by linarith
    have hR_le_5 : R N ≤ R N ^ 5 :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR1 : 1 ≤ R N ^ 4)).trans_eq
        (by ring)
    exact ⟨hR1, hR_le_5.trans hR5⟩
  obtain ⟨η, c, hη0, hη4, hc, hgw⟩ :=
    re_fourierHat_proofG_fejerWeight_ge_near_zero hθ0 hθ1 hε hC₀ R Q T hQ hR_le hT hTR hsmall
  obtain ⟨C_fc, hCfc, hfc⟩ := norm_trigPoly_proofF_sub_proofG_fejerWeight_le_of_le_of_grh
  have hclose_ev : ∀ᶠ (N : ℕ) in Filter.atTop,
      (R N ^ (-(1 / 2 : ℝ)) + R N ^ 4 / Real.sqrt N) *
        Q N * T N ^ 3 * (1 + Real.log (2 * (N : ℝ))) ^ 10 ≤ c / (2 * C_fc) :=
    hclose.eventually (Iic_mem_nhds (by positivity))
  refine ⟨η, c / 2, hη0, hη4, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hQ, hR, hT, hgw, hclose_ev] with
    N hN2 hQN hRN hTN hgwN hcl
  intro α hα
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hQ_le_N : Q N ≤ (N : ℝ) :=
    ((le_mul_of_one_le_right (by linarith [hQN.1]) hQN.1).trans_eq (sq (Q N)).symm).trans hQN.2.1
  have hdiff := hfc hGRH N hN2 (R N) (Q N) (T N) hRN.1 hRN.2 hQN.1 hQ_le_N hTN α
  have hdiff_bd :
      ‖CircleMethod.trigPoly (fun n ↦ (proofF N (Q N) (T N) n : ℂ)) 0 N α -
          CircleMethod.trigPoly
            (fun n ↦ (proofG N (R N) (Q N) (T N) n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        (c / 2) * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcl (mul_nonneg hCfc.le hN_nn)
    calc ‖_‖
        ≤ C_fc * (N : ℝ) *
            ((R N ^ (-(1 / 2 : ℝ)) + R N ^ 4 / Real.sqrt N) * Q N * T N ^ 3 *
              (1 + Real.log (2 * (N : ℝ))) ^ 10) := hdiff.trans_eq (by ring)
      _ ≤ C_fc * (N : ℝ) * (c / (2 * C_fc)) := hmul
      _ = (c / 2) * (N : ℝ) := by field_simp [hCfc.ne']
  have hre_diff :
      (CircleMethod.trigPoly
        (fun n ↦ (proofG N (R N) (Q N) (T N) n * fejerWeight N n : ℂ)) 0 N α).re -
          ‖CircleMethod.trigPoly (fun n ↦ (proofF N (Q N) (T N) n : ℂ)) 0 N α -
            CircleMethod.trigPoly
              (fun n ↦ (proofG N (R N) (Q N) (T N) n * fejerWeight N n : ℂ)) 0 N α‖ ≤
        (CircleMethod.trigPoly (fun n ↦ (proofF N (Q N) (T N) n : ℂ)) 0 N α).re := by
    have h := Complex.abs_re_le_norm
      (CircleMethod.trigPoly (fun n ↦ (proofF N (Q N) (T N) n : ℂ)) 0 N α -
        CircleMethod.trigPoly
          (fun n ↦ (proofG N (R N) (Q N) (T N) n * fejerWeight N n : ℂ)) 0 N α)
    rw [Complex.sub_re] at h
    linarith [(abs_le.mp h).1]
  linarith [hgwN α hα]

end Papers.arxiv_2609_14471

end

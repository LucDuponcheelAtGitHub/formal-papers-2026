module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Von Mangoldt Coefficients in Nyman--Beurling Approximants (§8)

This module formalizes Section 8 (`\label{sec:NB}`) of SeungJu Lee, *The Hardy--Littlewood
asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture*
(`arXiv:2610.32672`):

1. **Nyman--Beurling approximant identities (`Proposition \ref{prop:NB}`)**: expresses the
   logarithmically weighted Bettin--Conrey--Farmer residual `q_N(u) = r_N(1/u)` on `(0, N]` in
   terms of the Chebyshev function `ψ(u) = ∑_{n ≤ u} Λ(n)` (`q_N(u) = (β_N u - ψ(u)) / log N`),
   and recovers `Λ(n) = β_N - log N · (q_N(n + 1/2) - q_N(n - 1/2))` for `1 ≤ n ≤ N - 1/2`.
2. **Second finite differences of Chebyshev increment energies (`Proposition \ref{prop:energy}`)**:
   proves the exact second-difference identity
   `F_x(j + 1) - 2 F_x(j) + F_x(j - 1) = 2 ∑_{n + j ≤ x} Λ(n) Λ(n + j)` for every positive
   integer `j`, together with the conditional asymptotic `2 𝔖(h) x + o(x)` and eventual linear
   lower bound `c x` (`0 < c < 2 𝔖(h)`).
3. **Integral relation with `B_h(x)` (`Proposition \ref{prop:energy-series}`)**: proves
   unconditionally that
   `0 ≤ (1/2) ∫_2^x (F_t(h + 1) - 2 F_t(h) + F_t(h - 1)) / t^2 dt - B_h(x) ≤ C_h` for all `x ≥ 2`.

## Main declarations

- `Papers.«arxiv-2610.32672».bcfCoeff`, `bcfPoly`, `bcfBeta`, `nymanBeurlingResidual`,
  `nymanBeurlingInvResidual`: Bettin--Conrey--Farmer Nyman--Beurling approximant (`(8.1)`--`(8.2)`).
- `Papers.«arxiv-2610.32672».chebyshevPsi`, `truncatedChebyshev`, `chebyshevIncrementEnergy`:
  Chebyshev function `ψ(u)`, truncated sum `Ψ_x(u)`, and increment energy `F_x(H)` (`(8.6)`).
- `Papers.«arxiv-2610.32672».nymanBeurlingInvResidual_eq_sub_chebyshev`,
  `Papers.«arxiv-2610.32672».vonMangoldt_eq_bcfBeta_sub_jump`: `Proposition \ref{prop:NB}`
  (`(8.4)`--`(8.5)`).
- `Papers.«arxiv-2610.32672».chebyshevIncrementEnergy_second_diff`,
  `Papers.«arxiv-2610.32672».chebyshevIncrementEnergy_second_diff_asymptotic`,
  `Papers.«arxiv-2610.32672».chebyshevIncrementEnergy_second_diff_eventually_ge`:
  `Proposition \ref{prop:energy}` (`(8.7)`--`(8.8)`).
- `Papers.«arxiv-2610.32672».chebyshevIncrementEnergy_integral_sub_primePairWeightedSeries_bounds`:
  `Proposition \ref{prop:energy-series}` (`(8.9)`).

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 8
  (`\label{sec:NB}`, `Proposition \ref{prop:NB}`, `Proposition \ref{prop:energy}`,
  `Proposition \ref{prop:energy-series}`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius BigOperators Interval

namespace Papers.arxiv_2610_32672

/-! ### Nyman--Beurling Approximant Definitions (`(8.1)`--`(8.2)`) -/

/-- Bettin--Conrey--Farmer Dirichlet polynomial coefficient `a_N(d) = μ(d) (1 - log d / log N)`. -/
noncomputable def bcfCoeff (N d : ℕ) : ℝ :=
  (μ d : ℝ) * (1 - Real.log d / Real.log N)

/-- Definitional unfolding of `bcfCoeff`. -/
theorem bcfCoeff_def (N d : ℕ) :
    bcfCoeff N d = (μ d : ℝ) * (1 - Real.log d / Real.log N) := rfl

/-- Bettin--Conrey--Farmer Dirichlet polynomial `V_N(s) = ∑_{1 ≤ d ≤ N} a_N(d) d^{-s}`. -/
noncomputable def bcfPoly (N : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, (bcfCoeff N d : ℂ) * (d : ℂ) ^ (-s)

/-- Definitional unfolding of `bcfPoly`. -/
theorem bcfPoly_def (N : ℕ) (s : ℂ) :
    bcfPoly N s = ∑ d ∈ Finset.Icc 1 N, (bcfCoeff N d : ℂ) * (d : ℂ) ^ (-s) := rfl

/-- The normalization constant `β_N = log N · V_N(1) = log N · ∑_{1 ≤ d ≤ N} a_N(d) / d`. -/
noncomputable def bcfBeta (N : ℕ) : ℝ :=
  Real.log N * ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d / (d : ℝ)

/-- Definitional unfolding of `bcfBeta`. -/
theorem bcfBeta_def (N : ℕ) :
    bcfBeta N = Real.log N * ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d / (d : ℝ) := rfl

/-- Agreement of `bcfBeta N` with `Real.log N * (bcfPoly N 1).re`. -/
theorem bcfBeta_eq_log_mul_bcfPoly_one (N : ℕ) :
    bcfBeta N = Real.log N * (bcfPoly N 1).re := by
  rw [bcfBeta_def, bcfPoly_def]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
  rw [Complex.cpow_neg_one, ← div_eq_mul_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- The Nyman--Beurling residual `r_N(t) = 1_{(0, 1]}(t) + ∑_{1 ≤ d ≤ N} a_N(d) {1 / (d t)}`. -/
noncomputable def nymanBeurlingResidual (N : ℕ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℝ)) t +
    ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d * Int.fract (1 / ((d : ℝ) * t))

/-- Definitional unfolding of `nymanBeurlingResidual`. -/
theorem nymanBeurlingResidual_def (N : ℕ) (t : ℝ) :
    nymanBeurlingResidual N t =
      Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℝ)) t +
        ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d * Int.fract (1 / ((d : ℝ) * t)) := rfl

/-- The inverted Nyman--Beurling residual `q_N(u) = r_N(1 / u)` for `u > 0`. -/
noncomputable def nymanBeurlingInvResidual (N : ℕ) (u : ℝ) : ℝ :=
  nymanBeurlingResidual N (1 / u)

/-- Definitional unfolding of `nymanBeurlingInvResidual`. -/
theorem nymanBeurlingInvResidual_def (N : ℕ) (u : ℝ) :
    nymanBeurlingInvResidual N u = nymanBeurlingResidual N (1 / u) := rfl

/-- Chebyshev's summatory von Mangoldt function `ψ(u) = ∑_{1 ≤ n ≤ u} Λ(n)`. -/
noncomputable def chebyshevPsi (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor u), Λ n

/-- Definitional unfolding of `chebyshevPsi`. -/
theorem chebyshevPsi_def (u : ℝ) :
    chebyshevPsi u = ∑ n ∈ Finset.Icc 1 (Nat.floor u), Λ n := rfl

/-! ### Divisor Identities and `Proposition \ref{prop:NB}` (`(8.4)`--`(8.5)`) -/

private lemma sum_divisors_moebius_mul_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (μ d : ℝ) * Real.log d = -Λ m := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n ↦ (Λ n : ℝ))
    (g := fun n ↦ if n = 0 then (0 : ℝ) else Real.log n)).mp
  have hfg : ∀ n : ℕ, 0 < n → ∑ i ∈ n.divisors, (Λ i : ℝ) = if n = 0 then 0 else Real.log n := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp [hn0, ArithmeticFunction.vonMangoldt_sum]
  have hm0 : m ≠ 0 := by omega
  have h1 := hinv hfg m (by omega)
  rw [Nat.sum_divisorsAntidiagonal (f := fun d e ↦
    (μ d : ℝ) * (if e = 0 then (0 : ℝ) else Real.log e))] at h1
  have h1' : ∑ d ∈ m.divisors, (μ d : ℝ) * (Real.log m - Real.log d) = Λ m := by
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd_pos_nat : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
    have hmd0 : m / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) hd_pos_nat).ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos_nat.ne'
    simp only [hmd0, ↓reduceIte]
    rw [Nat.cast_div hdm hd0, Real.log_div (Nat.cast_ne_zero.mpr hm0) hd0]
  have hmu_zero : ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
    have hmz := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hmz' : ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
      rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ (μ d : ℤ))]
      convert hmz using 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 ≠ 0 := fun h0 ↦ hm0 (by
        have := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [h0, mul_zero] at this
        exact this.symm)
      simp [hp2]
    exact_mod_cast hmz'
  have hsplit : ∑ d ∈ m.divisors, (μ d : ℝ) * (Real.log m - Real.log d) =
      Real.log m * ∑ d ∈ m.divisors, (μ d : ℝ) - ∑ d ∈ m.divisors, (μ d : ℝ) * Real.log d := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hsplit, hmu_zero] at h1'
  split_ifs at h1' with hm1
  · subst hm1; simp at h1' ⊢
  · simp at h1' ⊢; linarith

private lemma sum_divisors_bcfCoeff {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) :
    ∑ d ∈ m.divisors, bcfCoeff N d = if m = 1 then 1 else Λ m / Real.log N := by
  have hlogN : Real.log N ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hmu_zero : ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
    have hm0 : m ≠ 0 := by omega
    have hmz := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hmz' : ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
      rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ (μ d : ℤ))]
      convert hmz using 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 ≠ 0 := fun h0 ↦ hm0 (by
        have := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [h0, mul_zero] at this
        exact this.symm)
      simp [hp2]
    exact_mod_cast hmz'
  calc ∑ d ∈ m.divisors, bcfCoeff N d
      = ∑ d ∈ m.divisors, ((μ d : ℝ) - (μ d : ℝ) * Real.log d / Real.log N) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [bcfCoeff_def]; ring
    _ = (∑ d ∈ m.divisors, (μ d : ℝ)) -
          (∑ d ∈ m.divisors, (μ d : ℝ) * Real.log d) / Real.log N := by
          rw [Finset.sum_sub_distrib, Finset.sum_div]
    _ = (if m = 1 then 1 else 0) - (-Λ m) / Real.log N := by
          rw [hmu_zero, sum_divisors_moebius_mul_log hm1]
    _ = if m = 1 then 1 else Λ m / Real.log N := by
          split_ifs with hm_eq
          · subst hm_eq; simp
          · ring

/-- **Proposition 8.1 (`(8.4)`)**: for every integer `N ≥ 2` and every `0 < u ≤ N`,
`q_N(u) = (β_N u - ψ(u)) / log N`. -/
theorem nymanBeurlingInvResidual_eq_sub_chebyshev {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ} (hu0 : 0 < u) (huN : u ≤ N) :
    nymanBeurlingInvResidual N u = (bcfBeta N * u - chebyshevPsi u) / Real.log N := by
  have hL_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL_ne : Real.log N ≠ 0 := hL_pos.ne'
  rw [nymanBeurlingInvResidual_def, nymanBeurlingResidual_def]
  have hind : Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℝ)) (1 / u) =
      if 1 ≤ Nat.floor u then (1 : ℝ) else 0 := by
    by_cases hu1 : 1 ≤ u
    · have hmem : 1 / u ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos one_pos hu0, (div_le_one hu0).mpr hu1⟩
      have hfl : 1 ≤ Nat.floor u := Nat.le_floor (by exact_mod_cast hu1)
      rw [Set.indicator_of_mem hmem]
      simp [hfl]
    · push Not at hu1
      have hnot : 1 / u ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ by
        have := (div_le_one hu0).mp h.2; linarith
      have hfl : ¬ 1 ≤ Nat.floor u := not_le.mpr ((Nat.floor_lt hu0.le).mpr (by exact_mod_cast hu1))
      rw [Set.indicator_of_notMem hnot]
      simp [hfl]
  have hfract_sum : ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d * Int.fract (1 / ((d : ℝ) * (1 / u))) =
      bcfBeta N * u / Real.log N -
        ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d * ((Nat.floor u / d : ℕ) : ℝ) := by
    have hterm : ∀ d ∈ Finset.Icc 1 N,
        bcfCoeff N d * Int.fract (1 / ((d : ℝ) * (1 / u))) =
          (bcfCoeff N d / (d : ℝ)) * u - bcfCoeff N d * ((Nat.floor u / d : ℕ) : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hdiv_eq : 1 / ((d : ℝ) * (1 / u)) = u / (d : ℝ) := by field_simp [hd_pos.ne', hu0.ne']
      rw [hdiv_eq, Int.fract]
      have hfl_nat : Nat.floor (u / (d : ℝ)) = Nat.floor u / d := by
        rw [Nat.floor_eq_iff (div_nonneg hu0.le hd_pos.le)]
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hd_pos]
          have h1 : ((Nat.floor u / d) * d : ℕ) ≤ Nat.floor u := Nat.div_mul_le_self _ _
          have h2 : (((Nat.floor u / d) * d : ℕ) : ℝ) ≤ u :=
            (Nat.cast_le.mpr h1).trans (Nat.floor_le hu0.le)
          push_cast at h2
          exact h2
        · rw [div_lt_iff₀ hd_pos]
          have hd_pos_nat : 0 < d := by omega
          have h1 : Nat.floor u + 1 ≤ (Nat.floor u / d + 1) * d := by
            have := Nat.lt_mul_div_succ (Nat.floor u) hd_pos_nat
            rw [Nat.mul_comm] at this
            omega
          have h2 : u < (((Nat.floor u / d + 1) * d : ℕ) : ℝ) :=
            (Nat.lt_floor_add_one u).trans_le (by exact_mod_cast h1)
          push_cast at h2
          exact h2
      have hfl_eq : (Int.floor (u / (d : ℝ)) : ℝ) = ((Nat.floor u / d : ℕ) : ℝ) := by
        rw [← Int.natCast_floor_eq_floor (div_nonneg hu0.le hd_pos.le), hfl_nat]
        norm_cast
      rw [hfl_eq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, bcfBeta_def]
    congr 1
    field_simp [hL_ne]
  have hfl_le : Nat.floor u ≤ N := Nat.floor_le_of_le huN
  have hfloor_swap : ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d * ((Nat.floor u / d : ℕ) : ℝ) =
      ∑ m ∈ Finset.Icc 1 (Nat.floor u), ∑ d ∈ m.divisors, bcfCoeff N d := by
    have hcnt : ∀ d ∈ Finset.Icc 1 N,
        ((Nat.floor u / d : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc 1 (Nat.floor u), if d ∣ m then (1 : ℝ) else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdiv_le : Nat.floor u / d ≤ Nat.floor u := Nat.div_le_self _ _
      have hcard : ((Finset.Icc 1 (Nat.floor u)).filter (fun m ↦ d ∣ m)).card =
          Nat.floor u / d := by
        have hset : (Finset.Icc 1 (Nat.floor u)).filter (fun m ↦ d ∣ m) =
            (Finset.Icc 1 (Nat.floor u / d)).image (fun k ↦ d * k) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
            refine ⟨k, ⟨?_, ?_⟩, rfl⟩
            · rcases eq_or_ne k 0 with rfl | hk0
              · simp at hm1
              · omega
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
            refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
            have := (Nat.le_div_iff_mul_le (by omega)).mp hkN
            linarith
        have hcard_icc : (Finset.Icc 1 (Nat.floor u / d)).card = Nat.floor u / d := by
          have heq_range : Finset.Icc 1 (Nat.floor u / d) =
              (Finset.range (Nat.floor u / d)).image (fun k ↦ k + 1) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨hm1, hmN⟩; exact ⟨m - 1, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩; omega
          rw [heq_range, Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range]
        rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
          hcard_icc]
      rw [Finset.sum_boole, hcard]
    calc ∑ d ∈ Finset.Icc 1 N, bcfCoeff N d * ((Nat.floor u / d : ℕ) : ℝ)
        = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (Nat.floor u),
            bcfCoeff N d * (if d ∣ m then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [hcnt d hd, Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc 1 (Nat.floor u), ∑ d ∈ Finset.Icc 1 N,
            bcfCoeff N d * (if d ∣ m then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 (Nat.floor u), ∑ d ∈ m.divisors, bcfCoeff N d := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2.trans hfl_le
          have hsub : m.divisors ⊆ Finset.Icc 1 N := fun d hd ↦ by
            rw [Nat.mem_divisors] at hd
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_ne_zero (fun hd0 ↦ hd.2 (zero_dvd_iff.mp (hd0 ▸ hd.1))),
              (Nat.le_of_dvd (by omega) hd.1).trans hmN⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
            simp [hdm]
          · intro d hd hd_not
            have hndm : ¬ d ∣ m := fun hdm ↦
              hd_not (Nat.mem_divisors.mpr ⟨hdm, by omega⟩)
            simp [hndm]
  have hpsi_sum : ∑ m ∈ Finset.Icc 1 (Nat.floor u), ∑ d ∈ m.divisors, bcfCoeff N d =
      (if 1 ≤ Nat.floor u then (1 : ℝ) else 0) + chebyshevPsi u / Real.log N := by
    rw [chebyshevPsi_def, Finset.sum_div]
    rcases eq_or_ne (Nat.floor u) 0 with h0 | hpos
    · simp [h0]
    · have h1_le : 1 ≤ Nat.floor u := Nat.one_le_iff_ne_zero.mpr hpos
      have h1_mem : 1 ∈ Finset.Icc 1 (Nat.floor u) := Finset.mem_Icc.mpr ⟨le_rfl, h1_le⟩
      simp only [h1_le, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
      have h1_lhs : ∑ d ∈ (1 : ℕ).divisors, bcfCoeff N d = 1 := by
        rw [sum_divisors_bcfCoeff hN le_rfl]; simp
      have h1_rhs : Λ 1 / Real.log N = 0 := by simp
      rw [h1_lhs, h1_rhs, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_ne1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2).1
      rw [sum_divisors_bcfCoeff hN hm1]
      simp [hm_ne1]
  rw [hind, hfract_sum, hfloor_swap, hpsi_sum]
  ring

/-- **Proposition 8.1 (`(8.5)`)**: for every integer `N ≥ 2` and integer `n ≥ 1` with
`(n : ℝ) + 1 / 2 ≤ N`, `Λ(n) = β_N - log N · (q_N(n + 1/2) - q_N(n - 1/2))`. -/
theorem vonMangoldt_eq_bcfBeta_sub_jump {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (hnN : (n : ℝ) + 1 / 2 ≤ N) :
    Λ n = bcfBeta N - Real.log N *
      (nymanBeurlingInvResidual N ((n : ℝ) + 1 / 2) -
        nymanBeurlingInvResidual N ((n : ℝ) - 1 / 2)) := by
  have hL_ne : Real.log N ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hu1_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hu2_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hu2_le : (n : ℝ) - 1 / 2 ≤ N := by linarith
  rw [nymanBeurlingInvResidual_eq_sub_chebyshev hN hu1_pos hnN,
    nymanBeurlingInvResidual_eq_sub_chebyshev hN hu2_pos hu2_le]
  have hfl1 : Nat.floor ((n : ℝ) + 1 / 2) = n := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have hfl2 : Nat.floor ((n : ℝ) - 1 / 2) = n - 1 := by
    rw [Nat.floor_eq_iff hu2_pos.le]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast]
    exact ⟨by linarith, by linarith⟩
  have hpsi_diff : chebyshevPsi ((n : ℝ) + 1 / 2) - chebyshevPsi ((n : ℝ) - 1 / 2) = Λ n := by
    rw [chebyshevPsi_def, chebyshevPsi_def, hfl1, hfl2]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    ring
  have hsub : Real.log N *
      ((bcfBeta N * ((n : ℝ) + 1 / 2) - chebyshevPsi ((n : ℝ) + 1 / 2)) / Real.log N -
       (bcfBeta N * ((n : ℝ) - 1 / 2) - chebyshevPsi ((n : ℝ) - 1 / 2)) / Real.log N) =
      bcfBeta N - (chebyshevPsi ((n : ℝ) + 1 / 2) - chebyshevPsi ((n : ℝ) - 1 / 2)) := by
    field_simp [hL_ne]
    ring
  rw [hsub, hpsi_diff]
  ring

/-! ### Truncated Chebyshev Function and Increment Energy (`(8.6)`) -/

/-- The truncated Chebyshev function `Ψ_x(u) = ∑_{1 ≤ n ≤ x} Λ(n) 1_{[n, ∞)}(u)`. -/
noncomputable def truncatedChebyshev (x u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    Λ n * Set.indicator (Set.Ici (n : ℝ)) (fun _ ↦ (1 : ℝ)) u

/-- Definitional unfolding of `truncatedChebyshev`. -/
theorem truncatedChebyshev_def (x u : ℝ) :
    truncatedChebyshev x u =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Set.indicator (Set.Ici (n : ℝ)) (fun _ ↦ (1 : ℝ)) u := rfl

/-- The integral of squared increments `F_x(H) = ∫_ℝ (Ψ_x(u + H) - Ψ_x(u))^2 du`. -/
noncomputable def chebyshevIncrementEnergy (x H : ℝ) : ℝ :=
  ∫ u : ℝ, (truncatedChebyshev x (u + H) - truncatedChebyshev x u) ^ 2

/-- Definitional unfolding of `chebyshevIncrementEnergy`. -/
theorem chebyshevIncrementEnergy_def (x H : ℝ) :
    chebyshevIncrementEnergy x H =
      ∫ u : ℝ, (truncatedChebyshev x (u + H) - truncatedChebyshev x u) ^ 2 := rfl

private lemma indicator_Ici_sub_of_nonneg {n : ℝ} {H : ℝ} (hH : 0 ≤ H) (u : ℝ) :
    Set.indicator (Set.Ici n) (fun _ ↦ (1 : ℝ)) (u + H) -
      Set.indicator (Set.Ici n) (fun _ ↦ (1 : ℝ)) u =
    Set.indicator (Set.Ico (n - H) n) (fun _ ↦ (1 : ℝ)) u := by
  by_cases hu_hi : n ≤ u
  · have huH : n ≤ u + H := by linarith
    have hnot : u ∉ Set.Ico (n - H) n := fun h ↦ not_lt.mpr hu_hi h.2
    simp [hu_hi, huH, hnot]
  · push Not at hu_hi
    by_cases hu_lo : n - H ≤ u
    · have huH : n ≤ u + H := by linarith
      have hmem : u ∈ Set.Ico (n - H) n := ⟨hu_lo, hu_hi⟩
      have hnot : ¬ n ≤ u := not_le.mpr hu_hi
      simp [huH, hnot, hmem]
    · push Not at hu_lo
      have huH : ¬ n ≤ u + H := by linarith
      have hnot_u : ¬ n ≤ u := not_le.mpr hu_hi
      have hnot_ico : u ∉ Set.Ico (n - H) n := fun h ↦ not_lt.mpr h.1 hu_lo
      simp [huH, hnot_u, hnot_ico]

private lemma integrable_indicator_Ico_mul (a b c d : ℝ) :
    Integrable fun u : ℝ ↦
      Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) u *
        Set.indicator (Set.Ico c d) (fun _ ↦ (1 : ℝ)) u := by
  have hprod : (fun u : ℝ ↦
      Set.indicator (Set.Ico a b) (fun _ ↦ (1 : ℝ)) u *
        Set.indicator (Set.Ico c d) (fun _ ↦ (1 : ℝ)) u) =
      Set.indicator (Set.Ico (max a c) (min b d)) (fun _ ↦ (1 : ℝ)) := by
    ext u
    simp only [Set.indicator_apply, Set.mem_Ico, max_le_iff, lt_min_iff]
    split_ifs <;> simp_all
  rw [hprod]
  exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

private lemma integral_indicator_Ico_mul_shift (n m : ℕ) (H : ℝ) :
    (∫ u : ℝ,
      Set.indicator (Set.Ico ((n : ℝ) - H) (n : ℝ)) (fun _ ↦ (1 : ℝ)) u *
        Set.indicator (Set.Ico ((m : ℝ) - H) (m : ℝ)) (fun _ ↦ (1 : ℝ)) u) =
      max 0 (H - |(n : ℝ) - (m : ℝ)|) := by
  have hprod : (fun u : ℝ ↦
      Set.indicator (Set.Ico ((n : ℝ) - H) (n : ℝ)) (fun _ ↦ (1 : ℝ)) u *
        Set.indicator (Set.Ico ((m : ℝ) - H) (m : ℝ)) (fun _ ↦ (1 : ℝ)) u) =
      Set.indicator (Set.Ico (max ((n : ℝ) - H) ((m : ℝ) - H)) (min (n : ℝ) (m : ℝ)))
        (fun _ ↦ (1 : ℝ)) := by
    ext u
    simp only [Set.indicator_apply, Set.mem_Ico, max_le_iff, lt_min_iff]
    split_ifs <;> simp_all
  rw [hprod, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico]
  have hdiff_eq : min (n : ℝ) (m : ℝ) - max ((n : ℝ) - H) ((m : ℝ) - H) =
      H - |(n : ℝ) - (m : ℝ)| := by
    rcases le_total (n : ℝ) (m : ℝ) with hnm | hmn
    · rw [min_eq_left hnm, max_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr hnm)]
      ring
    · rw [min_eq_right hmn, max_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr hmn)]
      ring
  rw [hdiff_eq]
  rcases le_total (H - |(n : ℝ) - (m : ℝ)|) 0 with hle | hge
  · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]
  · rw [ENNReal.toReal_ofReal hge, max_eq_right hge]

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (meas : MeasureTheory.Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) meas) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) meas := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (meas : MeasureTheory.Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) meas) :
    MeasureTheory.integral meas (fun u ↦ ∑ i ∈ s, f i u) =
      ∑ i ∈ s, MeasureTheory.integral meas (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f meas fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma chebyshevIncrementEnergy_eq_double_sum (x : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    chebyshevIncrementEnergy x H =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Λ m * max 0 (H - |(n : ℝ) - (m : ℝ)|) := by
  rw [chebyshevIncrementEnergy_def]
  have hdiff : ∀ u : ℝ, truncatedChebyshev x (u + H) - truncatedChebyshev x u =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Set.indicator (Set.Ico ((n : ℝ) - H) (n : ℝ)) (fun _ ↦ (1 : ℝ)) u := by
    intro u
    rw [truncatedChebyshev_def, truncatedChebyshev_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_sub, indicator_Ici_sub_of_nonneg hH]
  have hsq : ∀ u : ℝ, (truncatedChebyshev x (u + H) - truncatedChebyshev x u) ^ 2 =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        (Λ n * Λ m) *
          (Set.indicator (Set.Ico ((n : ℝ) - H) (n : ℝ)) (fun _ ↦ (1 : ℝ)) u *
            Set.indicator (Set.Ico ((m : ℝ) - H) (m : ℝ)) (fun _ ↦ (1 : ℝ)) u) := by
    intro u
    rw [hdiff u, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hsq]
  rw [integral_sum_finset _ _ volume (fun n _ ↦
    integrable_sum_finset _ _ volume fun m _ ↦
      (integrable_indicator_Ico_mul _ _ _ _).const_mul _)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_sum_finset _ _ volume (fun m _ ↦
    (integrable_indicator_Ico_mul _ _ _ _).const_mul _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_indicator_Ico_mul_shift n m H]

/-- **Proposition 8.2 (`(8.7)`)**: for every real `x` and every positive integer `j ≥ 1`,
`F_x(j + 1) - 2 F_x(j) + F_x(j - 1) = 2 ∑_{n + j ≤ x} Λ(n) Λ(n + j)`. -/
theorem chebyshevIncrementEnergy_second_diff (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    chebyshevIncrementEnergy x ((j : ℝ) + 1) -
      2 * chebyshevIncrementEnergy x (j : ℝ) +
      chebyshevIncrementEnergy x ((j : ℝ) - 1) =
    2 * primePairVonMangoldtSum j (x - (j : ℝ)) := by
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj1_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have hjm1_nn : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj; linarith
  rw [chebyshevIncrementEnergy_eq_double_sum x hj1_nn,
    chebyshevIncrementEnergy_eq_double_sum x hj_nn,
    chebyshevIncrementEnergy_eq_double_sum x hjm1_nn]
  have hcomb :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Λ m * max 0 ((j : ℝ) + 1 - |(n : ℝ) - (m : ℝ)|)) -
      2 * (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Λ m * max 0 ((j : ℝ) - |(n : ℝ) - (m : ℝ)|)) +
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Λ m * max 0 ((j : ℝ) - 1 - |(n : ℝ) - (m : ℝ)|)) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Λ m *
          (max 0 ((j : ℝ) + 1 - |(n : ℝ) - (m : ℝ)|) -
            2 * max 0 ((j : ℝ) - |(n : ℝ) - (m : ℝ)|) +
            max 0 ((j : ℝ) - 1 - |(n : ℝ) - (m : ℝ)|)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcomb]
  have hkernel : ∀ n m : ℕ,
      max 0 ((j : ℝ) + 1 - |(n : ℝ) - (m : ℝ)|) -
        2 * max 0 ((j : ℝ) - |(n : ℝ) - (m : ℝ)|) +
        max 0 ((j : ℝ) - 1 - |(n : ℝ) - (m : ℝ)|) =
      if m = n + j ∨ n = m + j then (1 : ℝ) else 0 := by
    intro n m
    set d : ℕ := Int.natAbs ((n : ℤ) - (m : ℤ))
    have hd_abs : |(n : ℝ) - (m : ℝ)| = (d : ℝ) := by
      have h1 : ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℤ) : ℝ) = |((n : ℤ) - (m : ℤ) : ℝ)| := by
        exact_mod_cast Int.natCast_natAbs ((n : ℤ) - (m : ℤ))
      simp only [d]
      exact h1.symm
    have hd_iff : d = j ↔ m = n + j ∨ n = m + j := by
      dsimp only [d]; omega
    rw [hd_abs]
    rcases lt_trichotomy d j with hlt | heq_dj | hgt
    · have hne : ¬ (m = n + j ∨ n = m + j) := fun h ↦ by omega
      have hd1 : (d : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      simp only [hne, ↓reduceIte]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have heq : m = n + j ∨ n = m + j := hd_iff.mp heq_dj
      simp only [heq_dj, heq, ↓reduceIte]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · have hne : ¬ (m = n + j ∨ n = m + j) := fun h ↦ by omega
      have hd1 : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hgt
      simp only [hne, ↓reduceIte]
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  have hsum_split :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        Λ n * Λ m * (if m = n + j ∨ n = m + j then (1 : ℝ) else 0)) =
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        if m = n + j then Λ n * Λ m else 0) +
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        if n = m + j then Λ n * Λ m else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h1 : m = n + j <;> by_cases h2 : n = m + j
    · omega
    · simp [h1]; omega
    · simp [h2]; omega
    · simp [h1, h2]
  simp_rw [hkernel]
  rw [hsum_split]
  have hfl_sub : Nat.floor (x - (j : ℝ)) = Nat.floor x - j :=
    Nat.floor_sub_natCast x j
  have hhalf1 :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        if m = n + j then Λ n * Λ m else 0) =
      primePairVonMangoldtSum j (x - (j : ℝ)) := by
    rw [primePairVonMangoldtSum_def, hfl_sub]
    have hinner : ∀ n ∈ Finset.Icc 1 (Nat.floor x),
        (∑ m ∈ Finset.Icc 1 (Nat.floor x), if m = n + j then Λ n * Λ m else 0) =
          if n ≤ Nat.floor x - j then Λ n * Λ (n + j) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hle : n ≤ Nat.floor x - j
      · have hmem : n + j ∈ Finset.Icc 1 (Nat.floor x) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [hle, ↓reduceIte, Finset.sum_ite_eq', hmem]
      · have hnot : n + j ∉ Finset.Icc 1 (Nat.floor x) := by
          simp only [Finset.mem_Icc]; omega
        simp only [hle, ↓reduceIte, Finset.sum_ite_eq', hnot]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hhalf2 :
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), ∑ m ∈ Finset.Icc 1 (Nat.floor x),
        if n = m + j then Λ n * Λ m else 0) =
      primePairVonMangoldtSum j (x - (j : ℝ)) := by
    rw [Finset.sum_comm]
    have hswap : ∀ m ∈ Finset.Icc 1 (Nat.floor x),
        (∑ n ∈ Finset.Icc 1 (Nat.floor x), if n = m + j then Λ n * Λ m else 0) =
          (∑ n ∈ Finset.Icc 1 (Nat.floor x), if n = m + j then Λ m * Λ n else 0) := by
      intro m _
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hswap, hhalf1]
  rw [hhalf1, hhalf2]
  ring

/-- **Proposition 8.2 (`(8.8)`)**: conditional asymptotic for the second difference of
`chebyshevIncrementEnergy` from `∑_{n ≤ y} Λ(n) Λ(n + h) = 𝔖(h) y + o(y)`. -/
theorem chebyshevIncrementEnergy_second_diff_asymptotic {h : ℕ} (hh : 1 ≤ h)
    (hmain : Tendsto (fun y : ℝ ↦
        (primePairVonMangoldtSum h y - singularSeries h * y) / y) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
        ((chebyshevIncrementEnergy x ((h : ℝ) + 1) -
          2 * chebyshevIncrementEnergy x (h : ℝ) +
          chebyshevIncrementEnergy x ((h : ℝ) - 1)) -
          2 * singularSeries h * x) / x) atTop (𝓝 0) := by
  have hshift : Tendsto (fun x : ℝ ↦
      (primePairVonMangoldtSum h (x - (h : ℝ)) - singularSeries h * (x - (h : ℝ))) /
        (x - (h : ℝ))) atTop (𝓝 0) :=
    hmain.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun x : ℝ ↦ (x - (h : ℝ)) / x) atTop (𝓝 1) := by
    have h1 : ∀ᶠ x : ℝ in atTop, (x - (h : ℝ)) / x = 1 - (h : ℝ) / x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    rw [tendsto_congr' h1]
    have hlim : Tendsto (fun x : ℝ ↦ (1 : ℝ) - (h : ℝ) / x) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    simpa only [sub_zero] using hlim
  have hconst : Tendsto (fun x : ℝ ↦ (-2 * singularSeries h * (h : ℝ)) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hprod := ((hshift.mul hratio).const_mul 2).add hconst
  simp only [mul_zero, zero_mul, add_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop ((h : ℝ) + 1)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hxh0 : x - (h : ℝ) ≠ 0 := by linarith
  rw [chebyshevIncrementEnergy_second_diff x hh]
  field_simp [hx0, hxh0]
  ring

/-- **Proposition 8.2 (eventual linear lower bound)**: when
`∑_{n ≤ y} Λ(n) Λ(n + h) = 𝔖(h) y + o(y)`, for every `c < 2 𝔖(h)` the second difference is
eventually at least `c * x`. -/
theorem chebyshevIncrementEnergy_second_diff_eventually_ge {h : ℕ} (hh : 1 ≤ h)
    (hmain : Tendsto (fun y : ℝ ↦
        (primePairVonMangoldtSum h y - singularSeries h * y) / y) atTop (𝓝 0))
    {c : ℝ} (hc_hi : c < 2 * singularSeries h) :
    ∀ᶠ x : ℝ in atTop,
      c * x ≤ chebyshevIncrementEnergy x ((h : ℝ) + 1) -
        2 * chebyshevIncrementEnergy x (h : ℝ) +
        chebyshevIncrementEnergy x ((h : ℝ) - 1) := by
  have hasymp := chebyshevIncrementEnergy_second_diff_asymptotic hh hmain
  have hδ : 0 < 2 * singularSeries h - c := sub_pos.mpr hc_hi
  have hev := (Metric.tendsto_nhds.mp hasymp) (2 * singularSeries h - c) hδ
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [Real.dist_eq, sub_zero, abs_lt] at hx
  have h1 := (lt_div_iff₀ hx0).mp hx.1
  linarith

/-! ### Integral Relation with `B_h(x)` (`Proposition \ref{prop:energy-series}`, `(8.9)`) -/

private lemma proper_prime_power_sum_le {h : ℕ} (hh : 1 ≤ h) {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ primePairVonMangoldtSum h (t - (h : ℝ)) - primePairLogSum h (t - (h : ℝ)) ∧
    primePairVonMangoldtSum h (t - (h : ℝ)) - primePairLogSum h (t - (h : ℝ)) ≤
      8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 := by
  set M : ℕ := Nat.floor (t - (h : ℝ))
  have hM_le : (M : ℝ) ≤ t := by
    rcases le_or_gt (h : ℝ) t with hht | hth
    · exact (Nat.floor_le (by linarith)).trans (by linarith [Nat.cast_nonneg (α := ℝ) h])
    · have h0 : M = 0 := Nat.floor_of_nonpos (by linarith)
      simp [h0]; linarith
  set P : Finset ℕ := (Finset.Icc 1 M).filter (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h))
  have hP_sub : P ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  have hP_eq : primePairLogSum h (t - (h : ℝ)) = ∑ n ∈ P, Λ n * Λ (n + h) := by
    rw [primePairLogSum_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hn
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp1,
      ArithmeticFunction.vonMangoldt_apply_prime hp2]
    push_cast; rfl
  rw [primePairVonMangoldtSum_def, hP_eq, ← Finset.sum_sdiff hP_sub]
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 M \ P, Λ n * Λ (n + h) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨by linarith, ?_⟩
  have hdiff_eq : ∑ n ∈ Finset.Icc 1 M \ P, Λ n * Λ (n + h) +
      ∑ n ∈ P, Λ n * Λ (n + h) - ∑ n ∈ P, Λ n * Λ (n + h) =
      ∑ n ∈ Finset.Icc 1 M \ P, Λ n * Λ (n + h) := by ring
  rw [hdiff_eq]
  have hlog_bound : ∀ n ∈ Finset.Icc 1 M \ P,
      Λ n * Λ (n + h) ≤ (Real.log (t + (h : ℝ))) ^ 2 := by
    intro n hn
    have hn_mem := (Finset.mem_sdiff.mp hn).1
    have hn_le : (n : ℝ) ≤ t := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_mem).2).trans hM_le
    have h1 : Λ n ≤ Real.log (t + (h : ℝ)) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn_mem).1)
          (by linarith [Nat.cast_nonneg (α := ℝ) h]))
    have h2 : Λ (n + h) ≤ Real.log (t + (h : ℝ)) := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
      · exact Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn_mem).1; omega)
      · push_cast; linarith
    calc Λ n * Λ (n + h) ≤ Real.log (t + (h : ℝ)) * Real.log (t + (h : ℝ)) :=
          mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg
            (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h]))
      _ = (Real.log (t + (h : ℝ))) ^ 2 := by ring
  set K : ℕ := Nat.floor (Real.log (t + (h : ℝ)) / Real.log 2) + 2
  set B : ℕ := Nat.floor (Real.sqrt (t + (h : ℝ)))
  set S_pow : Finset ℕ :=
    ((Finset.Icc 2 K) ×ˢ (Finset.Icc 2 B)).image (fun p : ℕ × ℕ ↦ p.2 ^ p.1)
  set S_bad : Finset ℕ := S_pow ∪ S_pow.image (fun m ↦ m - h)
  have hsub_bad : ∀ n ∈ Finset.Icc 1 M \ P, Λ n * Λ (n + h) ≠ 0 → n ∈ S_bad := by
    intro n hn hnz
    obtain ⟨hn_icc, hn_notP⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn_icc
    have hΛ1 : Λ n ≠ 0 := left_ne_zero_of_mul hnz
    have hΛ2 : Λ (n + h) ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨p₁, k₁, hp₁, hk₁, hpk₁⟩ :=
      (isPrimePow_def n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ1)
    obtain ⟨p₂, k₂, hp₂, hk₂, hpk₂⟩ :=
      (isPrimePow_def (n + h)).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ2)
    rw [← Nat.prime_iff] at hp₁ hp₂
    have hmem_Spow : ∀ {p k m : ℕ}, Nat.Prime p → 2 ≤ k → p ^ k = m → m ≤ M + h → m ∈ S_pow := by
      intro p k m hp hk hpk hm_le
      rw [Finset.mem_image]
      refine ⟨(k, p), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk, ?_⟩,
        Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩⟩, hpk⟩
      · have h2k : (2 : ℝ) ^ k ≤ t + (h : ℝ) := by
          have h1 : (2 : ℕ) ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          have h2 : (p ^ k : ℝ) ≤ t + (h : ℝ) := by
            have : ((m : ℕ) : ℝ) ≤ (M : ℝ) + (h : ℝ) := by exact_mod_cast hm_le
            rw [← hpk] at this
            push_cast at this
            linarith
          exact_mod_cast (by exact_mod_cast h1 : ((2 : ℕ) ^ k : ℝ) ≤ (p ^ k : ℝ)).trans h2
        have hk_le : (k : ℝ) ≤ Real.log (t + (h : ℝ)) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
          exact Real.log_le_log (by positivity) h2k
        have hfl := Nat.le_floor hk_le
        omega
      · have hp2 : (p : ℝ) ^ 2 ≤ t + (h : ℝ) := by
          have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
          have h2 : (p ^ k : ℝ) ≤ t + (h : ℝ) := by
            have : ((m : ℕ) : ℝ) ≤ (M : ℝ) + (h : ℝ) := by exact_mod_cast hm_le
            rw [← hpk] at this
            push_cast at this
            linarith
          exact_mod_cast (by exact_mod_cast h1 : ((p : ℕ) ^ 2 : ℝ) ≤ (p ^ k : ℝ)).trans h2
        have hp_sqrt : (p : ℝ) ≤ Real.sqrt (t + (h : ℝ)) := by
          rw [Real.le_sqrt (Nat.cast_nonneg p) (by positivity)]
          linarith
        exact Nat.le_floor hp_sqrt
    by_cases hk₁_ge2 : 2 ≤ k₁
    · exact Finset.mem_union_left _ (hmem_Spow hp₁ hk₁_ge2 hpk₁ (by omega))
    · have hk₁_eq1 : k₁ = 1 := by omega
      have hnp₁ : Nat.Prime n := by rw [← hpk₁, hk₁_eq1, pow_one]; exact hp₁
      have hk₂_ge2 : 2 ≤ k₂ := by
        by_contra hlt2
        have hk₂_eq1 : k₂ = 1 := by omega
        have hnp₂ : Nat.Prime (n + h) := by rw [← hpk₂, hk₂_eq1, pow_one]; exact hp₂
        exact hn_notP (Finset.mem_filter.mpr ⟨hn_icc, hnp₁, hnp₂⟩)
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n + h, ?_, by omega⟩)
      exact hmem_Spow hp₂ hk₂_ge2 hpk₂ (by omega)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le zero_lt_two).mpr this.le
  have hlog_ge1 : 1 ≤ Real.log (t + (h : ℝ)) := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
    have h3 : Real.exp 1 ≤ t + (h : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h3
  have hK_le : (K : ℝ) ≤ 4 * Real.log (t + (h : ℝ)) := by
    dsimp only [K]
    push_cast
    have hfl : (Nat.floor (Real.log (t + (h : ℝ)) / Real.log 2) : ℝ) ≤
        Real.log (t + (h : ℝ)) / Real.log 2 :=
      Nat.floor_le (div_nonneg (by linarith) (by linarith))
    have hdiv : Real.log (t + (h : ℝ)) / Real.log 2 ≤ 2 * Real.log (t + (h : ℝ)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hB_le : (B : ℝ) ≤ ((h : ℝ) + 2) * Real.sqrt t := by
    dsimp only [B]
    have hfl : (Nat.floor (Real.sqrt (t + (h : ℝ))) : ℝ) ≤ Real.sqrt (t + (h : ℝ)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hth : t + (h : ℝ) ≤ ((h : ℝ) + 2) ^ 2 * t := by
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have hht : (h : ℝ) ≤ (h : ℝ) * t := by nlinarith
      nlinarith
    have hsq : Real.sqrt (t + (h : ℝ)) ≤ ((h : ℝ) + 2) * Real.sqrt t := by
      calc Real.sqrt (t + (h : ℝ))
          ≤ Real.sqrt (((h : ℝ) + 2) ^ 2 * t) := Real.sqrt_le_sqrt hth
        _ = ((h : ℝ) + 2) * Real.sqrt t := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    linarith
  have hcard_bad : (S_bad.card : ℝ) ≤ 2 * ((K : ℝ) * (B : ℝ)) := by
    have h1 : S_bad.card ≤ S_pow.card + (S_pow.image (fun m ↦ m - h)).card :=
      Finset.card_union_le _ _
    have h2 : (S_pow.image (fun m ↦ m - h)).card ≤ S_pow.card := Finset.card_image_le
    have h3 : S_pow.card ≤ ((Finset.Icc 2 K) ×ˢ (Finset.Icc 2 B)).card :=
      Finset.card_image_le
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at h3
    have h4 : (K + 1 - 2) * (B + 1 - 2) ≤ K * B := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast (by omega : S_bad.card ≤ 2 * (K * B))
  calc ∑ n ∈ Finset.Icc 1 M \ P, Λ n * Λ (n + h)
      ≤ ∑ n ∈ (Finset.Icc 1 M \ P).filter (fun n ↦ Λ n * Λ (n + h) ≠ 0),
          (Real.log (t + (h : ℝ))) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          split_ifs with hnz
          · exact hlog_bound n hn
          · push Not at hnz; rw [hnz]
    _ = (((Finset.Icc 1 M \ P).filter (fun n ↦ Λ n * Λ (n + h) ≠ 0)).card : ℝ) *
          (Real.log (t + (h : ℝ))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S_bad.card : ℝ) * (Real.log (t + (h : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦
            hsub_bad n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)) (sq_nonneg _)
    _ ≤ (2 * ((K : ℝ) * (B : ℝ))) * (Real.log (t + (h : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_bad (sq_nonneg _)
    _ ≤ 8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 := by
          have hKB : (K : ℝ) * (B : ℝ) ≤
              4 * Real.log (t + (h : ℝ)) * (((h : ℝ) + 2) * Real.sqrt t) :=
            mul_le_mul hK_le hB_le (Nat.cast_nonneg _) (by positivity)
          have hsq_nn : 0 ≤ (Real.log (t + (h : ℝ))) ^ 2 := sq_nonneg _
          have hcub : (Real.log (t + (h : ℝ))) ^ 3 =
              Real.log (t + (h : ℝ)) * (Real.log (t + (h : ℝ))) ^ 2 := by ring
          nlinarith

/-- **Proposition 8.3 (`(8.9)`)**: for every positive integer `h ≥ 1`, there exists `C > 0`
(depending only on `h`) such that for every real `x ≥ 2`,
`0 ≤ (1/2) ∫_2^x (F_t(h + 1) - 2 F_t(h) + F_t(h - 1)) / t^2 dt - B_h(x) ≤ C`. -/
theorem chebyshevIncrementEnergy_integral_sub_primePairWeightedSeries_bounds
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      0 ≤ ((1 / 2 : ℝ) * ∫ t in (2 : ℝ)..x,
        (chebyshevIncrementEnergy t ((h : ℝ) + 1) -
          2 * chebyshevIncrementEnergy t (h : ℝ) +
          chebyshevIncrementEnergy t ((h : ℝ) - 1)) / t ^ 2) -
        primePairWeightedSeries h x ∧
      ((1 / 2 : ℝ) * ∫ t in (2 : ℝ)..x,
        (chebyshevIncrementEnergy t ((h : ℝ) + 1) -
          2 * chebyshevIncrementEnergy t (h : ℝ) +
          chebyshevIncrementEnergy t ((h : ℝ) - 1)) / t ^ 2) -
        primePairWeightedSeries h x ≤ C := by
  have hint_maj : IntegrableOn (fun t : ℝ ↦
      8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 / t ^ 2)
      (Set.Ioi (2 : ℝ)) := by
    have hbase : IntegrableOn (fun t : ℝ ↦
        8 * ((h : ℝ) + 2) * (12 * ((h : ℝ) + 2)) ^ 3 * t ^ (-(5 / 4 : ℝ))) (Set.Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) zero_lt_two).const_mul _
    refine hbase.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div ?_ (by fun_prop) (fun t ht ↦ by have : (2 : ℝ) < t := ht; positivity)
      refine ((continuousOn_const.mul (Real.continuous_sqrt.continuousOn)).mul ?_)
      exact (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const)
        (fun t ht ↦ by
          have : (2 : ℝ) < t := ht
          exact (by positivity : (0 : ℝ) < t + (h : ℝ)).ne')).pow 3
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht2 : (2 : ℝ) < t := ht
      have ht_pos : 0 < t := by linarith
      have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      have hth_pos : 0 < t + (h : ℝ) := by linarith
      have hlog_le : Real.log (t + (h : ℝ)) ≤ 12 * ((h : ℝ) + 2) * t ^ (1 / 12 : ℝ) := by
        have h1 : Real.log ((t + (h : ℝ)) ^ (1 / 12 : ℝ)) ≤ (t + (h : ℝ)) ^ (1 / 12 : ℝ) :=
          by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hth_pos (1 / 12 : ℝ))]
        rw [Real.log_rpow hth_pos] at h1
        have h2 : t + (h : ℝ) ≤ ((h : ℝ) + 2) * t := by nlinarith
        have h3 : (t + (h : ℝ)) ^ (1 / 12 : ℝ) ≤
            ((h : ℝ) + 2) ^ (1 / 12 : ℝ) * t ^ (1 / 12 : ℝ) := by
          rw [← Real.mul_rpow (by linarith) ht_pos.le]
          exact Real.rpow_le_rpow hth_pos.le h2 (by norm_num)
        have h4 : ((h : ℝ) + 2) ^ (1 / 12 : ℝ) ≤ (h : ℝ) + 2 := by
          calc ((h : ℝ) + 2) ^ (1 / 12 : ℝ) ≤ ((h : ℝ) + 2) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (h : ℝ) + 2 := Real.rpow_one _
        nlinarith [Real.rpow_pos_of_pos ht_pos (1 / 12 : ℝ)]
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (Real.log_nonneg (by linarith)) 3)) (sq_nonneg t))]
      have hlog3 : (Real.log (t + (h : ℝ))) ^ 3 ≤
          (12 * ((h : ℝ) + 2)) ^ 3 * t ^ (1 / 4 : ℝ) := by
        calc (Real.log (t + (h : ℝ))) ^ 3
            ≤ (12 * ((h : ℝ) + 2) * t ^ (1 / 12 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 3
          _ = (12 * ((h : ℝ) + 2)) ^ 3 * (t ^ (1 / 12 : ℝ)) ^ (3 : ℕ) := by ring
          _ = (12 * ((h : ℝ) + 2)) ^ 3 * t ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (t ^ (1 / 12 : ℝ)) 3, ← Real.rpow_mul ht_pos.le]; norm_num
      have hsqrt_div : Real.sqrt t * t ^ (1 / 4 : ℝ) / t ^ 2 = t ^ (-(5 / 4 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos,
          ← Real.rpow_sub ht_pos]
        norm_num
      calc 8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 / t ^ 2
          ≤ 8 * ((h : ℝ) + 2) * Real.sqrt t *
              ((12 * ((h : ℝ) + 2)) ^ 3 * t ^ (1 / 4 : ℝ)) / t ^ 2 := by gcongr
        _ = 8 * ((h : ℝ) + 2) * (12 * ((h : ℝ) + 2)) ^ 3 *
              (Real.sqrt t * t ^ (1 / 4 : ℝ) / t ^ 2) := by ring
        _ = 8 * ((h : ℝ) + 2) * (12 * ((h : ℝ) + 2)) ^ 3 * t ^ (-(5 / 4 : ℝ)) := by
              rw [hsqrt_div]
  set C_int : ℝ := ∫ t in Set.Ioi (2 : ℝ),
    8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 / t ^ 2
  refine ⟨C_int + 1, by
    have : 0 ≤ C_int := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have : (2 : ℝ) < t := ht
      have : 0 ≤ Real.log (t + (h : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
      positivity
    linarith, fun x hx ↦ ?_⟩
  have hrew_int : (1 / 2 : ℝ) * ∫ t in (2 : ℝ)..x,
      (chebyshevIncrementEnergy t ((h : ℝ) + 1) -
        2 * chebyshevIncrementEnergy t (h : ℝ) +
        chebyshevIncrementEnergy t ((h : ℝ) - 1)) / t ^ 2 =
      ∫ t in (2 : ℝ)..x, primePairVonMangoldtSum h (t - (h : ℝ)) / t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [chebyshevIncrementEnergy_second_diff t hh]
    ring
  have hBh_int : primePairWeightedSeries h x =
      ∫ t in (2 : ℝ)..x, primePairLogSum h (t - (h : ℝ)) / t ^ 2 := by
    set S_x : Finset ℕ := (Finset.Icc 1 (Nat.floor x)).filter
      (fun n ↦ n + h ≤ Nat.floor x ∧ Nat.Prime n ∧ Nat.Prime (n + h))
    have hsum_eq : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        primePairLogSum h (t - (h : ℝ)) / t ^ 2 =
          ∑ n ∈ S_x, if (n : ℝ) + (h : ℝ) ≤ t then
            Real.log n * Real.log (n + h) / t ^ 2 else 0 := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      rw [primePairLogSum_def, Finset.sum_div]
      have hfilt_eq :
          (Finset.Icc 1 (Nat.floor (t - (h : ℝ)))).filter
              (fun n ↦ Nat.Prime n ∧ Nat.Prime (n + h)) =
            S_x.filter (fun n : ℕ ↦ (n : ℝ) + (h : ℝ) ≤ t) := by
        ext n
        simp only [S_x, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hn1, hn_fl⟩, hp1, hp2⟩
          have hth_nn : 0 ≤ t - (h : ℝ) := by
            by_contra hlt
            have h0 : Nat.floor (t - (h : ℝ)) = 0 := Nat.floor_of_nonpos (by linarith)
            omega
          have hnh_le : (n : ℝ) + (h : ℝ) ≤ t := by
            have := (Nat.cast_le.mpr hn_fl).trans (Nat.floor_le hth_nn)
            linarith
          have hnh_x : n + h ≤ Nat.floor x :=
            Nat.le_floor (by push_cast; exact hnh_le.trans ht.2)
          exact ⟨⟨⟨hn1, by omega⟩, hnh_x, hp1, hp2⟩, hnh_le⟩
        · rintro ⟨⟨⟨hn1, _⟩, _, hp1, hp2⟩, hnh_le⟩
          refine ⟨⟨hn1, Nat.le_floor (by linarith)⟩, hp1, hp2⟩
      rw [hfilt_eq, Finset.sum_filter]
    rw [intervalIntegral.integral_congr hsum_eq]
    have hint_term : ∀ n ∈ S_x,
        IntervalIntegrable (fun t : ℝ ↦ if (n : ℝ) + (h : ℝ) ≤ t then
          Real.log n * Real.log (n + h) / t ^ 2 else 0) volume 2 x := by
      intro n _
      have hcont : ContinuousOn (fun t : ℝ ↦ Real.log n * Real.log (n + h) / t ^ 2)
          (Set.Icc 2 x) := by
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
        have : (2 : ℝ) ≤ t := ht.1; positivity
      have hmeas : MeasurableSet (Set.Ici ((n : ℝ) + (h : ℝ))) := measurableSet_Ici
      have hind_eq : (fun t : ℝ ↦ if (n : ℝ) + (h : ℝ) ≤ t then
          Real.log n * Real.log (n + h) / t ^ 2 else 0) =
          Set.indicator (Set.Ici ((n : ℝ) + (h : ℝ)))
            (fun t : ℝ ↦ Real.log n * Real.log (n + h) / t ^ 2) := by
        ext t; simp [Set.indicator_apply]
      have hio : IntegrableOn (fun t : ℝ ↦ if (n : ℝ) + (h : ℝ) ≤ t then
          Real.log n * Real.log (n + h) / t ^ 2 else 0) (Set.Ioc 2 x) := by
        rw [hind_eq]
        exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hmeas
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hio
    rw [intervalIntegral.integral_of_le hx,
      integral_sum_finset S_x _ (volume.restrict (Set.Ioc 2 x)) (fun n hn ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (hint_term n hn)),
      primePairWeightedSeries_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨_, hnh_x, hp1, _⟩ := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := hp1.two_le
    have hnh_ge2 : (2 : ℝ) ≤ (n : ℝ) + (h : ℝ) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith [Nat.cast_nonneg (α := ℝ) h]
    have hnh_le_x : (n : ℝ) + (h : ℝ) ≤ x := by
      have : ((n + h : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := Nat.cast_le.mpr hnh_x
      push_cast at this
      exact this.trans (Nat.floor_le (by linarith))
    rw [← intervalIntegral.integral_of_le hx]
    have hcont_t2 : ContinuousOn (fun t : ℝ ↦ Real.log n * Real.log (n + h) / t ^ 2)
        (Set.Icc ((n : ℝ) + (h : ℝ)) x) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
      have : (2 : ℝ) ≤ t := hnh_ge2.trans ht.1; positivity
    have hsplit_int : (∫ t in (2 : ℝ)..x, if (n : ℝ) + (h : ℝ) ≤ t then
        Real.log n * Real.log (n + h) / t ^ 2 else 0) =
        ∫ t in ((n : ℝ) + (h : ℝ))..x, Real.log n * Real.log (n + h) / t ^ 2 := by
      have hmem_uicc : (n : ℝ) + (h : ℝ) ∈ Set.uIcc (2 : ℝ) x := by
        rw [Set.uIcc_of_le hx]; exact ⟨hnh_ge2, hnh_le_x⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (n : ℝ) + (h : ℝ))
        ((hint_term n hn).mono_set (Set.uIcc_subset_uIcc_left hmem_uicc))
        ((hint_term n hn).mono_set (Set.uIcc_subset_uIcc_right hmem_uicc))]
      have hleft : (∫ t in (2 : ℝ)..((n : ℝ) + (h : ℝ)), if (n : ℝ) + (h : ℝ) ≤ t then
          Real.log n * Real.log (n + h) / t ^ 2 else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hnh_ge2, MeasureTheory.integral_eq_zero_of_ae]
        have hne : {((n : ℝ) + (h : ℝ))}ᶜ ∈ ae volume :=
          compl_mem_ae_iff.mpr (measure_singleton _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht ht_ne
        have hlt : t < (n : ℝ) + (h : ℝ) := lt_of_le_of_ne ht.2 ht_ne
        simp [not_le.mpr hlt]
      have hright : (∫ t in ((n : ℝ) + (h : ℝ))..x, if (n : ℝ) + (h : ℝ) ≤ t then
          Real.log n * Real.log (n + h) / t ^ 2 else 0) =
          ∫ t in ((n : ℝ) + (h : ℝ))..x, Real.log n * Real.log (n + h) / t ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hnh_le_x] at ht
        simp [ht.1]
      rw [hleft, zero_add, hright]
    rw [hsplit_int]
    have hftc : ∀ t ∈ Set.uIcc ((n : ℝ) + (h : ℝ)) x,
        HasDerivAt (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) / s)
          (Real.log n * Real.log (n + h) / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hnh_le_x] at ht
      have ht0 : t ≠ 0 := by have := ht.1; linarith
      have hinv_t : HasDerivAt (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) * s⁻¹)
          (-(Real.log n * Real.log (n + h)) * -(t ^ 2)⁻¹) t :=
        (hasDerivAt_inv ht0).const_mul (-(Real.log n * Real.log (n + h)))
      have hfun_eq : (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) / s) =
          (fun s : ℝ ↦ -(Real.log n * Real.log (n + h)) * s⁻¹) := by
        ext s; exact div_eq_mul_inv _ s
      rw [hfun_eq]
      convert hinv_t using 1
      field_simp [ht0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (hcont_t2.intervalIntegrable_of_Icc hnh_le_x)]
    ring
  rw [hrew_int, hBh_int]
  have hint_E : IntervalIntegrable (fun t : ℝ ↦
      (primePairVonMangoldtSum h (t - (h : ℝ)) - primePairLogSum h (t - (h : ℝ))) / t ^ 2)
      volume 2 x := by
    have hmaj_Ioc : IntegrableOn (fun t : ℝ ↦
        8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 / t ^ 2) (Set.Ioc 2 x) :=
      hint_maj.mono_set Set.Ioc_subset_Ioi_self
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr ?_
    refine hmaj_Ioc.mono' ?_ ?_
    · have hm1 : Measurable fun t : ℝ ↦ primePairVonMangoldtSum h (t - (h : ℝ)) :=
        Monotone.measurable fun a b hab ↦ by
          rw [primePairVonMangoldtSum_def, primePairVonMangoldtSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
            fun _ _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              ArithmeticFunction.vonMangoldt_nonneg
      have hm2 : Measurable fun t : ℝ ↦ primePairLogSum h (t - (h : ℝ)) :=
        Monotone.measurable fun a b hab ↦ by
          rw [primePairLogSum_def, primePairLogSum_def]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun n hn _ ↦ ?_)
          · rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono (by linarith))⟩, hn.2⟩
          · obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hn
            exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp1.pos))
              (Real.log_nonneg (by exact_mod_cast hp2.pos))
      exact ((hm1.sub hm2).div (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hbd := proper_prime_power_sum_le hh ht.1.le
      rw [Real.norm_of_nonneg (div_nonneg hbd.1 (sq_nonneg t))]
      exact div_le_div_of_nonneg_right hbd.2 (sq_nonneg t)
  have hint_1 : IntervalIntegrable (fun t : ℝ ↦
      primePairVonMangoldtSum h (t - (h : ℝ)) / t ^ 2) volume 2 x := by
    have hm1 : Measurable fun t : ℝ ↦ primePairVonMangoldtSum h (t - (h : ℝ)) :=
      Monotone.measurable fun a b hab ↦ by
        rw [primePairVonMangoldtSum_def, primePairVonMangoldtSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
          fun _ _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            ArithmeticFunction.vonMangoldt_nonneg
    have hbd_top : ∀ t ∈ Set.Ioc 2 x,
        ‖primePairVonMangoldtSum h (t - (h : ℝ)) / t ^ 2‖ ≤
          primePairVonMangoldtSum h (x - (h : ℝ)) / 4 := by
      intro t ht
      have hnn : 0 ≤ primePairVonMangoldtSum h (t - (h : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
      rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg t))]
      have hmono : primePairVonMangoldtSum h (t - (h : ℝ)) ≤
          primePairVonMangoldtSum h (x - (h : ℝ)) := by
        rw [primePairVonMangoldtSum_def, primePairVonMangoldtSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith [ht.2])))
          fun _ _ _ ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            ArithmeticFunction.vonMangoldt_nonneg
      have ht2_ge4 : (4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
      exact div_le_div₀ (hnn.trans hmono) hmono (by norm_num) ht2_ge4
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      ((integrableOn_const (C := primePairVonMangoldtSum h (x - (h : ℝ)) / 4)
        (hs := measure_Ioc_lt_top.ne)).mono'
        ((hm1.div (by fun_prop)).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hbd_top t ht))
  have hint_2 : IntervalIntegrable (fun t : ℝ ↦
      primePairLogSum h (t - (h : ℝ)) / t ^ 2) volume 2 x := by
    simpa [sub_div] using hint_1.sub hint_E
  rw [← intervalIntegral.integral_sub hint_1 hint_2]
  simp_rw [← sub_div]
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    exact div_nonneg (proper_prime_power_sum_le hh ht.1).1 (sq_nonneg t)
  · rw [intervalIntegral.integral_of_le hx]
    calc ∫ t in Set.Ioc 2 x,
          (primePairVonMangoldtSum h (t - (h : ℝ)) - primePairLogSum h (t - (h : ℝ))) / t ^ 2
        ≤ ∫ t in Set.Ioc 2 x,
            8 * ((h : ℝ) + 2) * Real.sqrt t * (Real.log (t + (h : ℝ))) ^ 3 / t ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hint_E)
            (hint_maj.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
          exact div_le_div_of_nonneg_right (proper_prime_power_sum_le hh ht.1.le).2 (sq_nonneg t)
      _ ≤ C_int := MeasureTheory.setIntegral_mono_set hint_maj
            (Eventually.of_forall fun t ↦ by
              by_cases ht0 : 0 ≤ t
              · have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
                have hlog_nn : 0 ≤ Real.log (t + (h : ℝ)) := Real.log_nonneg (by linarith)
                positivity
              · push Not at ht0; simp [Real.sqrt_eq_zero_of_nonpos ht0.le])
            (Eventually.of_forall fun _ ht ↦ ht.1)
      _ ≤ C_int + 1 := by linarith

end Papers.arxiv_2610_32672

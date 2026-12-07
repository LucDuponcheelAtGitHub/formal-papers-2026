module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kakatelis, "An upper bound on the
   proper hat guessing number of graphs", arXiv:2610.04124v2, https://arxiv.org/abs/2610.04124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2610_04124.MainBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper Hat Guessing Number of the Binomial Random Graph `G(n, 1/2)`

Formalizes the binomial random graph upper bound of Ioannis Kakatelis,
*An upper bound on the proper hat guessing number of graphs* (`arXiv:2610.04124v2`, 2026-10-06),
`main.tex` (Corollary 1.2, `main.tex:133–136`):

- `Papers.arxiv_2610_04124.tendsto_binomialRandom_half_properHatGuessingNumber_le`: for every
  `ε > 0`, as `n → ∞`, `G(Fin n, 1/2)` satisfies
  `HG_P(G) ≤ (1 + ε) * ((1 + √3) / 2) * n` with probability tending to `1`.
- `Papers.arxiv_2610_04124.one_add_sqrt_three_div_two_approx`: numerical verification
  `1.366 < (1 + √3) / 2 < 1.3661`.
-/

public section

open Filter ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2610_04124

section BinomialRandomGraph

/-- **Asymptotic upper bound for `G(n, 1/2)`**: for every `ε > 0`,
with high probability as `n → ∞`, a binomial random graph `G ~ G(Fin n, 1/2)` satisfies
`HG_P(G) ≤ (1 + ε) * ((1 + √3) / 2) * n`. -/
theorem tendsto_binomialRandom_half_properHatGuessingNumber_le {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
          {G : SimpleGraph (Fin n) |
            (G.properHatGuessingNumber : ℝ) ≤ (1 + ε) * ((1 + Real.sqrt 3) / 2) * (n : ℝ)})
      atTop (nhds 1) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : ℕ → unitInterval := fun _ ↦ half
  let Good : (n : ℕ) → Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      (G.properHatGuessingNumber : ℝ) ≤ (1 + ε) * ((1 + Real.sqrt 3) / 2) * (n : ℝ)}
  let Bad : (n : ℕ) → Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      (G.minDegree : ℝ) < (1 - ε / 2) * (((n : ℝ) - 1) * (p n : ℝ)) ∨
      (1 + ε / 2) * (((n : ℝ) - 1) * (p n : ℝ)) < (G.maxDegree : ℝ)}
  have hp_superlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((4 * max M 1) ^ 2) + 2, fun n hn ↦ ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hls : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 :=
        Real.log_sqrt hn_pos.le
      have hsub : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hceil_le : (4 * max M 1) ^ 2 ≤ (n : ℝ) := by
      have h1 : (4 * max M 1) ^ 2 ≤ (Nat.ceil ((4 * max M 1) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((4 * max M 1) ^ 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((4 * max M 1) ^ 2) ≤ n)
      linarith
    have hsqrt_ge : 4 * max M 1 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hceil_le
    have hp_val : (p n : ℝ) = 1 / 2 := rfl
    rw [le_div_iff₀ hlog_pos, hp_val]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have hM_le : M ≤ max M 1 := le_max_left _ _
    have h1_le : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    calc M * Real.log (n : ℝ)
        ≤ max M 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hM_le hlog_pos.le
      _ ≤ max M 1 * (2 * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ = (4 * max M 1) * Real.sqrt (n : ℝ) / 2 := by ring
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) / 2 := by
          gcongr
      _ = (n : ℝ) * (1 / 2) := by rw [hsq]; ring
  have hbad_zero : Tendsto (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) half).real (Bad n))
      atTop (nhds 0) := by
    have ht := SimpleGraph.tendsto_pow_mul_binomialRandom_real_extremal_bad_zero
      hp_superlog (by linarith : 0 < ε / 2) 0
    simpa [p, Bad] using ht
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_pert : Real.sqrt (3 + ε / 2) ≤ Real.sqrt 3 + ε / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : (Real.sqrt 3 + ε / 4) ^ 2 = 3 + (ε / 2) * Real.sqrt 3 + ε ^ 2 / 16 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hterm : ε / 2 ≤ (ε / 2) * Real.sqrt 3 :=
      le_mul_of_one_le_right (by positivity) hsqrt3_gt1.le
    nlinarith [sq_nonneg ε]
  have hsub_bad : ∀ᶠ n : ℕ in atTop, (Good n)ᶜ ⊆ Bad n := by
    refine Filter.eventually_atTop.mpr ⟨max (Nat.ceil (3 / ε) + 1) 4, fun n hn G hG_not_good ↦ ?_⟩
    by_contra hG_not_bad
    have hΔ_le : (G.maxDegree : ℝ) ≤ (1 + ε / 2) * (((n : ℝ) - 1) * (1 / 2 : ℝ)) := by
      have hnot : ¬ (1 + ε / 2) * (((n : ℝ) - 1) * (p n : ℝ)) < (G.maxDegree : ℝ) :=
        fun h ↦ hG_not_bad (Or.inr h)
      exact not_lt.mp hnot
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hΔ_le' : (G.maxDegree : ℝ) ≤ (1 + ε / 2) * (n : ℝ) / 2 := by nlinarith
    have hΔ0 : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
    have hrad : 0 ≤ 2 * (Fintype.card (Fin n) : ℝ) ^ 2 +
        2 * (Fintype.card (Fin n) : ℝ) * (G.maxDegree : ℝ) -
        10 * (Fintype.card (Fin n) : ℝ) + 9 := by
      rw [Fintype.card_fin]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (n : ℝ) by linarith) hΔ0]
    have hmain := properHatGuessingNumber_le G hrad
    rw [Fintype.card_fin] at hmain
    have hrad_le :
        2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (G.maxDegree : ℝ) - 10 * (n : ℝ) + 9 ≤
          (3 + ε / 2) * (n : ℝ) ^ 2 := by
      have h2nΔ : 2 * (n : ℝ) * (G.maxDegree : ℝ) ≤ (1 + ε / 2) * (n : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hΔ_le' (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ))
        linarith
      linarith
    have hsqrt_rad :
        Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (G.maxDegree : ℝ) - 10 * (n : ℝ) + 9) ≤
          Real.sqrt (3 + ε / 2) * (n : ℝ) := by
      calc Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (G.maxDegree : ℝ) - 10 * (n : ℝ) + 9)
          ≤ Real.sqrt ((3 + ε / 2) * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hrad_le
        _ = Real.sqrt (3 + ε / 2) * Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_mul (by positivity) ((n : ℝ) ^ 2)
        _ = Real.sqrt (3 + ε / 2) * (n : ℝ) := by
            rw [Real.sqrt_sq (by linarith)]
    have hsqrt_rad' :
        Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (G.maxDegree : ℝ) - 10 * (n : ℝ) + 9) ≤
          (Real.sqrt 3 + ε / 4) * (n : ℝ) :=
      hsqrt_rad.trans (mul_le_mul_of_nonneg_right hsqrt_pert (by linarith))
    have hceil_n : 3 / ε ≤ (n : ℝ) := by
      have h1 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (3 / ε) : ℝ) ≤ (n : ℝ) := by
        have hle : Nat.ceil (3 / ε) + 1 ≤ n := le_trans (le_max_left _ _) hn
        exact_mod_cast (by omega : Nat.ceil (3 / ε) ≤ n)
      linarith
    have h3_le : 3 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp hceil_n
    have hmid : (G.properHatGuessingNumber : ℝ) ≤
        ((1 + Real.sqrt 3) / 2) * (n : ℝ) + (3 / 8 : ℝ) * ε * (n : ℝ) + 3 / 2 := by
      linarith
    have hgap : (3 / 8 : ℝ) * ε * (n : ℝ) + 3 / 2 ≤ ε * ((1 + Real.sqrt 3) / 2) * (n : ℝ) := by
      have hcoef : (1 : ℝ) ≤ (1 + Real.sqrt 3) / 2 := by linarith
      have hmul : ε * (n : ℝ) ≤ ε * ((1 + Real.sqrt 3) / 2) * (n : ℝ) := by nlinarith
      linarith
    have hgood : (G.properHatGuessingNumber : ℝ) ≤
        (1 + ε) * ((1 + Real.sqrt 3) / 2) * (n : ℝ) := by linarith
    exact hG_not_good hgood
  have hdiff_zero :
      Tendsto (fun n : ℕ ↦ 1 - (SimpleGraph.binomialRandom (Fin n) half).real (Good n))
        atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hbad_zero
    · have hcompl :
          1 - (SimpleGraph.binomialRandom (Fin n) half).real (Good n) =
            (SimpleGraph.binomialRandom (Fin n) half).real (Good n)ᶜ :=
        (MeasureTheory.probReal_compl_eq_one_sub (Set.toFinite (Good n)).measurableSet).symm
      rw [hcompl]
      exact MeasureTheory.measureReal_nonneg
    · filter_upwards [hsub_bad] with n hsub
      have hcompl :
          1 - (SimpleGraph.binomialRandom (Fin n) half).real (Good n) =
            (SimpleGraph.binomialRandom (Fin n) half).real (Good n)ᶜ :=
        (MeasureTheory.probReal_compl_eq_one_sub (Set.toFinite (Good n)).measurableSet).symm
      rw [hcompl]
      exact MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
  have hgoal :
      Tendsto (fun n : ℕ ↦ 1 - (1 - (SimpleGraph.binomialRandom (Fin n) half).real (Good n)))
        atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hdiff_zero
  rw [sub_zero] at hgoal
  exact hgoal.congr fun n ↦ by ring

/-- **Numerical approximation for the random-graph constant**:
`1.366 < (1 + √3) / 2 < 1.3661`. -/
theorem one_add_sqrt_three_div_two_approx :
    (1.366 : ℝ) < (1 + Real.sqrt 3) / 2 ∧ (1 + Real.sqrt 3) / 2 < 1.3661 := by
  have hlo : (1.732 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3 < 1.7322 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  constructor <;> linarith

end BinomialRandomGraph

end Papers.arxiv_2610_04124

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.CentreUpperBase
public import Papers.arxiv_2609_25457.GrowingDimensionAux
public import Papers.arxiv_2609_25457.PatternCovering
public import Papers.arxiv_2609_25457.Shell

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_25457.Capacity
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Uniform Asymptotics in Growing Dimension

Formalizes Section 7.1 of Francesco Cellarosi, *Density of large holes among power-free lattice
points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), establishing the
dimension-uniform two-term asymptotic
$-\log \xi_{d,r,q}(R) = \Phi_{dr}(N_{d,q}(R)/\zeta(dr)) + O_r(dr N_{d,q}(R))$ for
$\xi \in \{\lambda, \kappa, \eta\}$ uniformly over $1 \le q \le \infty$ and
$d \le c_8(r)(\log R)^r$ with $dr > 1$, under standard Lean axioms.

## Main declarations

- `modelProb_patternEvent_le_mul_repDensity`: confinement and stationarity transfer
  $\mathbb{P}(\mathcal{E}(P_{d,q}(R), \Sigma)) \le (2L - 1)^d \lambda_{d,r,q}(R)$
  (`eq:representative-event-count`–`eq:representative-transfer`).
- `exists_dimension_uniform_asymptotic`: Theorem 7.1 (`thm:dimension`, `eq:uniform-asymptotic`)
  for real radii $R \ge R_5(r)$.
- `exists_dimension_uniform_asymptotic_nat`: integer-radius statement of Theorem 7.1.
- `dimension_uniform_asymptotic_along_seq`: sequence-form consequence for $R_n \to \infty$ with
  $d_n = o((\log R_n)^r)$ and $d_n r > 1$.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:representative-event-count}`–`\label{eq:representative-transfer}`
  (lines 2989–3010): `modelProb_patternEvent_le_mul_repDensity`.
- `\label{thm:dimension}` (`\label{eq:uniform-asymptotic}`, lines 3620–4019):
  `exists_dimension_uniform_asymptotic`, `exists_dimension_uniform_asymptotic_nat`,
  `dimension_uniform_asymptotic_along_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

/-! ### Dimension-uniform shell cost and confinement transfer -/

section ShellAndConfinement

private lemma neg_log_one_sub_le_eight_sevenths {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 8) :
    -Real.log (1 - u) ≤ (8 / 7 : ℝ) * u := by
  have hpos : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    _ = u / (1 - u) := by field_simp [hpos.ne']; ring
    _ ≤ u / (7 / 8 : ℝ) := div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
    _ = (8 / 7 : ℝ) * u := by ring

private lemma exists_dimension_shell_cost_bound :
    ∃ C_sh > 0, ∀ {d r : ℕ}, 1 ≤ d → 1 ≤ r → 1 < d * r →
      ∀ {R : ℝ}, shellR2 r ≤ R → (d : ℝ) ≤ c8Const r * (Real.log R) ^ r →
      ∀ {L : ℕ} {S : Finset (Fin d → ℤ)},
        R < (L : ℝ) → (L : ℝ) ≤ 2 * R →
        (∀ p : Nat.Primes, patternModCount d r S p ≤
          min (2 * d * (p : ℕ) ^ (r * (d - 1))) ((2 * L + 1) ^ d - (2 * L - 1) ^ d)) →
        (∀ p : Nat.Primes, shellY r R < (p : ℝ) →
          (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) ≤ 1 / 8) ∧
        -(∑' p : Nat.Primes,
          if shellY r R < (p : ℝ) then
            Real.log (1 - (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r))
          else 0) ≤ C_sh * ((d : ℝ) * Real.log (Real.log R) + (d : ℝ)) := by
  obtain ⟨c₂, hc₂_pos, hmertens⟩ := exists_mertensSecondSum_le_log_log_add
  refine ⟨(8 / 7 : ℝ) * (2 * (2 + c₂) + 6), by positivity, ?_⟩
  intro d r hd hr hdr R hR2 hdR L S hRL hL2R hc
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_ge2 : 2 ≤ d * r := by omega
  have hs_gt1 : (1 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hdr
  have hR16 : 16 < R := by
    have h16 : (16 : ℝ) ≤ 16 * (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hexp : 16 < Real.exp 16 := by linarith [Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)]
    exact hexp.trans_le ((Real.exp_le_exp.mpr h16).trans (by simpa [shellR2_def] using hR2))
  have hR_pos : 0 < R := by linarith
  have hT_ge16 : 16 ≤ Real.log R := by
    have h16 : (16 : ℝ) ≤ 16 * (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos 16)
      ((Real.exp_le_exp.mpr h16).trans (by simpa [shellR2_def] using hR2))
  have hy2 : 2 ≤ shellY r R := by
    rw [shellY_def, le_div_iff₀ (by positivity)]
    have : 16 * (r : ℝ) ≤ Real.log R := by
      rw [← Real.log_exp (16 * (r : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (by simpa [shellR2_def] using hR2)
    linarith
  let u (p : Nat.Primes) : ℝ := (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)
  have hu_nn : ∀ p : Nat.Primes, 0 ≤ u p := fun _ ↦ by positivity
  have hu_le_face : ∀ p : Nat.Primes, u p ≤ 2 * (d : ℝ) / ((p : ℕ) : ℝ) ^ r := by
    intro p
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    have hsplit : ((p : ℕ) : ℝ) ^ (d * r) =
        ((p : ℕ) : ℝ) ^ (r * (d - 1)) * ((p : ℕ) : ℝ) ^ r := by
      rw [← pow_add]; congr 1; zify [hd]; ring
    have hc1 : (patternModCount d r S p : ℝ) ≤
        2 * (d : ℝ) * ((p : ℕ) : ℝ) ^ (r * (d - 1)) := by
      exact_mod_cast (hc p).trans (min_le_left _ _)
    rw [show u p = (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) from rfl,
      hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpr_pos : 0 < ((p : ℕ) : ℝ) ^ r := pow_pos hp_pos r
    nlinarith only [hc1, hpr_pos]
  have hu_le_eighth : ∀ p : Nat.Primes, shellY r R < (p : ℝ) → u p ≤ 1 / 8 := by
    intro p hp
    have hy_pow : (shellY r R) ^ r ≤ ((p : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (by linarith) hp.le r
    have h16d : 16 * (d : ℝ) ≤ ((p : ℕ) : ℝ) ^ r :=
      (sixteen_mul_dim_le_shellY_pow hr hdR).trans hy_pow
    calc u p ≤ 2 * (d : ℝ) / ((p : ℕ) : ℝ) ^ r := hu_le_face p
      _ ≤ 2 * (d : ℝ) / (16 * (d : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h16d
      _ = 1 / 8 := by field_simp [hd_pos.ne']; ring
  refine ⟨hu_le_eighth, ?_⟩
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) := (by linarith : (1 : ℝ) < R).trans hRL
    exact_mod_cast this.le
  let B : ℕ := 2 * L + 1
  have hB_ge3 : (3 : ℝ) ≤ (B : ℝ) := by
    have : 3 ≤ B := by omega
    exact_mod_cast this
  let X : ℝ := (B : ℝ) ^ (1 / (r : ℝ))
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by positivity)
  have hX_le_Rsq : X ≤ R ^ 2 := by
    have hB_le : (B : ℝ) ≤ 5 * R := by
      have : (B : ℝ) = 2 * (L : ℝ) + 1 := by simp [B]
      linarith
    calc X ≤ (B : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le)
      _ = (B : ℝ) := Real.rpow_one _
      _ ≤ 5 * R := hB_le
      _ ≤ R ^ 2 := by nlinarith only [hR16]
  have hsum_log : -(∑' p : Nat.Primes, if shellY r R < (p : ℝ) then Real.log (1 - u p) else 0) =
      ∑' p : Nat.Primes, if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0 := by
    rw [← tsum_neg]
    refine tsum_congr fun p ↦ by split_ifs <;> ring
  rw [hsum_log]
  have hsum_u : Summable (fun p : Nat.Primes ↦ if shellY r R < (p : ℝ) then u p else 0) := by
    refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
      ((summable_prime_gt_rpow_inv (shellY r R) hs_gt1).mul_left (S.card : ℝ))
    split_ifs with hp
    · have h1 : (patternModCount d r S p : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast patternModCount_le_card d r S p
      rw [show u p = (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) from rfl,
        div_eq_mul_inv, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · rw [mul_zero]
  have hsum_neglog : Summable (fun p : Nat.Primes ↦
      if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) := by
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (hsum_u.mul_left (8 / 7 : ℝ))
    · split_ifs with hp
      · exact neg_nonneg.mpr (Real.log_nonpos (by linarith [hu_le_eighth p hp])
          (by linarith [hu_nn p]))
      · rfl
    · split_ifs with hp
      · exact neg_log_one_sub_le_eight_sevenths (hu_nn p) (hu_le_eighth p hp)
      · simp
  have hstep1 : (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0) ≤
      (8 / 7 : ℝ) * ∑' p : Nat.Primes, if shellY r R < (p : ℝ) then u p else 0 := by
    rw [← tsum_mul_left]
    refine hsum_neglog.tsum_le_tsum (fun p ↦ ?_) (hsum_u.mul_left (8 / 7 : ℝ))
    split_ifs with hp
    · exact neg_log_one_sub_le_eight_sevenths (hu_nn p) (hu_le_eighth p hp)
    · simp
  have hsum_hi : Summable (fun p : Nat.Primes ↦ if X < (p : ℝ) then u p else 0) :=
    Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ by
      split_ifs with hp
      · have h1 : (patternModCount d r S p : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast patternModCount_le_card d r S p
        rw [show u p = (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) from rfl,
          div_eq_mul_inv, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      · rw [mul_zero]) ((summable_prime_gt_rpow_inv X hs_gt1).mul_left (S.card : ℝ))
  have hsplit_u : (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then u p else 0) ≤
      (∑ p ∈ primesUpTo ⌊X⌋₊, u p) +
      (∑' p : Nat.Primes, if X < (p : ℝ) then u p else 0) := by
    have hsum_lo : Summable (fun p : Nat.Primes ↦
        if p ∈ primesUpTo ⌊X⌋₊ then u p else 0) :=
      summable_of_ne_finset_zero (s := primesUpTo ⌊X⌋₊) fun p hp ↦ by simp [hp]
    have hle : (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then u p else 0) ≤
        ∑' p : Nat.Primes, ((if p ∈ primesUpTo ⌊X⌋₊ then u p else 0) +
          (if X < (p : ℝ) then u p else 0)) := by
      refine hsum_u.tsum_le_tsum (fun p ↦ ?_) (hsum_lo.add hsum_hi)
      by_cases hpX : (p : ℝ) ≤ X
      · have hp_mem : p ∈ primesUpTo ⌊X⌋₊ := (mem_primesUpTo_floor_iff p X).mpr hpX
        simp only [hp_mem, ↓reduceIte, not_lt.mpr hpX, add_zero]
        split_ifs <;> [exact le_rfl; exact hu_nn p]
      · push Not at hpX
        simp only [hpX, ↓reduceIte]
        have hnn : 0 ≤ if p ∈ primesUpTo ⌊X⌋₊ then u p else 0 := by
          split_ifs <;> [exact hu_nn p; rfl]
        split_ifs <;> linarith [hu_nn p]
    have htsum_eq : (∑' p : Nat.Primes, if p ∈ primesUpTo ⌊X⌋₊ then u p else 0) =
        ∑ p ∈ primesUpTo ⌊X⌋₊, u p := by
      rw [tsum_eq_sum (s := primesUpTo ⌊X⌋₊) (fun p hp ↦ by simp [hp])]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
    rw [hsum_lo.tsum_add hsum_hi, htsum_eq] at hle
    exact hle
  have hsmall_u : ∑ p ∈ primesUpTo ⌊X⌋₊, u p ≤
      2 * (d : ℝ) * (Real.log (Real.log R) + (2 + c₂)) := by
    have hX_ge2_or : ∑ p ∈ primesUpTo ⌊X⌋₊, ((p : ℕ) : ℝ)⁻¹ ≤
        Real.log (Real.log R) + (2 + c₂) := by
      have hsub : (primesUpTo ⌊X⌋₊).image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆
          Nat.primesLE ⌊max 2 X⌋₊ := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
        rw [Nat.mem_primesLE]
        exact ⟨(mem_primesUpTo_iff.mp hp).trans (Nat.floor_mono (le_max_right 2 X)), p.2⟩
      have hsum_le : ∑ p ∈ primesUpTo ⌊X⌋₊, ((p : ℕ) : ℝ)⁻¹ ≤
          ∑ m ∈ Nat.primesLE ⌊max 2 X⌋₊, (m : ℝ)⁻¹ := by
        have himg : ∑ m ∈ (primesUpTo ⌊X⌋₊).image (fun p : Nat.Primes ↦ (p : ℕ)), (m : ℝ)⁻¹ =
            ∑ p ∈ primesUpTo ⌊X⌋₊, ((p : ℕ) : ℝ)⁻¹ :=
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.Primes.coe_nat_injective h)
        exact himg.symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
      have hm := hmertens (max 2 X) (le_max_left 2 X)
      have hmax_le : max 2 X ≤ R ^ 2 := max_le (by nlinarith only [hR16]) hX_le_Rsq
      have hloglog : Real.log (Real.log (max 2 X)) ≤ Real.log (Real.log R) + 2 := by
        have hlog_le : Real.log (max 2 X) ≤ 2 * Real.log R := by
          calc Real.log (max 2 X) ≤ Real.log (R ^ 2) :=
                Real.log_le_log (by positivity) hmax_le
            _ = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
        have hlog2_pos : 0 < Real.log (max 2 X) :=
          Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left 2 X))
        calc Real.log (Real.log (max 2 X))
            ≤ Real.log (2 * Real.log R) := Real.log_le_log hlog2_pos hlog_le
          _ = Real.log 2 + Real.log (Real.log R) :=
              Real.log_mul two_ne_zero (by linarith)
          _ ≤ Real.log (Real.log R) + 2 := by linarith [Real.log_two_lt_d9]
      linarith
    calc ∑ p ∈ primesUpTo ⌊X⌋₊, u p
        ≤ ∑ p ∈ primesUpTo ⌊X⌋₊, 2 * (d : ℝ) * ((p : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_le
          have hpr_ge : ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) ^ r := by
            calc ((p : ℕ) : ℝ) = ((p : ℕ) : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ ((p : ℕ) : ℝ) ^ r := pow_le_pow_right₀ hp1 hr
          calc u p ≤ 2 * (d : ℝ) / ((p : ℕ) : ℝ) ^ r := hu_le_face p
            _ ≤ 2 * (d : ℝ) / ((p : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpr_ge
            _ = 2 * (d : ℝ) * ((p : ℕ) : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ = 2 * (d : ℝ) * ∑ p ∈ primesUpTo ⌊X⌋₊, ((p : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ 2 * (d : ℝ) * (Real.log (Real.log R) + (2 + c₂)) :=
          mul_le_mul_of_nonneg_left hX_ge2_or (by positivity)
  have htail_u : (∑' p : Nat.Primes, if X < (p : ℝ) then u p else 0) ≤ 6 * (d : ℝ) := by
    have hcard_bd : ∀ p : Nat.Primes, (patternModCount d r S p : ℝ) ≤
        2 * (d : ℝ) * (B : ℝ) ^ (d - 1) := by
      intro p
      have h1 : (patternModCount d r S p : ℝ) ≤
          (((2 * L + 1) ^ d - (2 * L - 1) ^ d : ℕ) : ℝ) := by
        exact_mod_cast (hc p).trans (min_le_right _ _)
      have hle : (2 * L - 1) ^ d ≤ (2 * L + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ 2 * L)] at h1
      have h2 := pow_sub_pow_le (a := (B : ℝ) - 2) (b := (B : ℝ)) (by linarith) (by linarith) d hd
      have hB_eq : (2 * (L : ℝ) + 1) = (B : ℝ) := by simp [B]
      have hBm2 : (2 * (L : ℝ) - 1) = (B : ℝ) - 2 := by simp [B]; ring
      push_cast at h1
      rw [hB_eq, hBm2] at h1
      linarith [show ((B : ℝ) - ((B : ℝ) - 2)) * (d : ℝ) * (B : ℝ) ^ (d - 1) =
        2 * (d : ℝ) * (B : ℝ) ^ (d - 1) by ring]
    have hle1 : (∑' p : Nat.Primes, if X < (p : ℝ) then u p else 0) ≤
        2 * (d : ℝ) * (B : ℝ) ^ (d - 1) *
          ∑' p : Nat.Primes, if X < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0 := by
      rw [← tsum_mul_left]
      refine hsum_hi.tsum_le_tsum (fun p ↦ ?_)
        ((summable_prime_gt_rpow_inv X hs_gt1).mul_left _)
      split_ifs with hp
      · rw [show u p = (patternModCount d r S p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r) from rfl,
          div_eq_mul_inv, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (hcard_bd p) (by positivity)
      · simp
    have htail_X := tsum_prime_gt_rpow_inv_le hX_ge1 hs_gt1
    have hX_s : X ^ (-((d * r : ℕ) : ℝ)) = (B : ℝ) ^ (-(d : ℝ)) := by
      rw [show X = (B : ℝ) ^ (1 / (r : ℝ)) from rfl, ← Real.rpow_mul (by linarith)]
      congr 1; rw [Nat.cast_mul]; field_simp [hr_pos.ne']
    have hX_1s : X ^ (1 - ((d * r : ℕ) : ℝ)) = (B : ℝ) ^ (1 / (r : ℝ) - (d : ℝ)) := by
      rw [show X = (B : ℝ) ^ (1 / (r : ℝ)) from rfl, ← Real.rpow_mul (by linarith)]
      congr 1; rw [Nat.cast_mul]; field_simp [hr_pos.ne']
    have hB_pow1 : (B : ℝ) ^ (d - 1) * (B : ℝ) ^ (-(d : ℝ)) = ((B : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith),
        Nat.cast_sub hd, Nat.cast_one]
      have : (d : ℝ) - 1 + -(d : ℝ) = -1 := by ring
      rw [this, Real.rpow_neg_one]
    have hB_pow2 : (B : ℝ) ^ (d - 1) * (B : ℝ) ^ (1 / (r : ℝ) - (d : ℝ)) =
        (B : ℝ) ^ (1 / (r : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith),
        Nat.cast_sub hd, Nat.cast_one]
      congr 1; ring
    have hBr_le1 : (B : ℝ) ^ (1 / (r : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
        (sub_nonpos.mpr (div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le))
    have hBinv_le1 : ((B : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hs_inv : 1 / (((d * r : ℕ) : ℝ) - 1) ≤ 2 := by
      have hs2_r : (2 : ℝ) ≤ ((d * r : ℕ) : ℝ) := by exact_mod_cast hs_ge2
      rw [div_le_iff₀ (by linarith)]; linarith
    calc (∑' p : Nat.Primes, if X < (p : ℝ) then u p else 0)
        ≤ 2 * (d : ℝ) * (B : ℝ) ^ (d - 1) *
            (X ^ (-((d * r : ℕ) : ℝ)) +
              X ^ (1 - ((d * r : ℕ) : ℝ)) / (((d * r : ℕ) : ℝ) - 1)) :=
          hle1.trans (mul_le_mul_of_nonneg_left htail_X (by positivity))
      _ = 2 * (d : ℝ) * ((B : ℝ) ^ (d - 1) * (B : ℝ) ^ (-(d : ℝ))) +
          2 * (d : ℝ) * ((B : ℝ) ^ (d - 1) * (B : ℝ) ^ (1 / (r : ℝ) - (d : ℝ))) *
            (1 / (((d * r : ℕ) : ℝ) - 1)) := by
          rw [hX_s, hX_1s]; ring
      _ = 2 * (d : ℝ) * ((B : ℝ))⁻¹ +
          2 * (d : ℝ) * (B : ℝ) ^ (1 / (r : ℝ) - 1) * (1 / (((d * r : ℕ) : ℝ) - 1)) := by
          rw [hB_pow1, hB_pow2]
      _ ≤ 2 * (d : ℝ) * 1 + 2 * (d : ℝ) * 1 * 2 := by gcongr
      _ = 6 * (d : ℝ) := by ring
  have hloglog_nn : 0 ≤ Real.log (Real.log R) := Real.log_nonneg (by linarith)
  have hdeg3 : 0 ≤ (2 * c₂ + 8) * ((d : ℝ) * Real.log (Real.log R)) := by positivity
  calc (∑' p : Nat.Primes, if shellY r R < (p : ℝ) then -Real.log (1 - u p) else 0)
      ≤ (8 / 7 : ℝ) * ((2 * (d : ℝ) * (Real.log (Real.log R) + (2 + c₂))) + 6 * (d : ℝ)) := by
        linarith [hstep1, hsplit_u, hsmall_u, htail_u]
    _ ≤ (8 / 7 : ℝ) * (2 * (2 + c₂) + 6) * ((d : ℝ) * Real.log (Real.log R) + (d : ℝ)) := by
        nlinarith only [hc₂_pos, hd_pos, hloglog_nn, hdeg3]

/-- Confinement and stationarity transfer (`eq:representative-event-count`–
`eq:representative-transfer`): if $P_{d,q}(R)$ lies inside the shell interior
$I = \{m : \|m - z\|_\infty < L\}$ with $L \ge 1$, then
$\mathbb{P}(\mathcal{E}(P_{d,q}(R), \Sigma)) \le (2L - 1)^d \lambda_{d,r,q}(R)$. -/
theorem modelProb_patternEvent_le_mul_repDensity {d r : ℕ} (hdr : 1 < d * r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {z : Fin d → ℤ} {L : ℕ} (hL : 1 ≤ L)
    (hsub : windowFinset d q R ⊆ shellInteriorFinset d z L) :
    (modelProb d r).real (patternEvent d r (shellFinset d z L) (windowFinset d q R)) ≤
      (((2 * L - 1) ^ d : ℕ) : ℝ) * repDensity d r q R := by
  let I := shellInteriorFinset d z L
  let E := patternEvent d r (shellFinset d z L) (windowFinset d q R)
  have hE_sub : E ⊆ ⋃ t ∈ I, {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} := by
    intro ω hω
    rw [mem_patternEvent_iff] at hω
    let W := randomNonRFree d r ω
    have h0P : (0 : Fin d → ℤ) ∈ windowFinset d q R := zero_mem_windowFinset hR
    have h0W : (0 : Fin d → ℤ) ∈ W := hω.2 0 h0P
    have h0I : (0 : Fin d → ℤ) ∈ shellInterior d z L := by
      rw [shellInterior_def, Finset.mem_coe]; exact hsub h0P
    have hdisj : Disjoint W (shellSet d z L) := by
      rw [Set.disjoint_left]
      intro m hmW hmS
      have hmS' : m ∈ shellFinset d z L := by rwa [shellSet_def, Finset.mem_coe] at hmS
      rcases mem_randomNonRFree_iff.mp hmW with ⟨p, hp⟩
      obtain ⟨i, hi⟩ := (mem_randomRFree_iff.mp (hω.1 m hmS')) p
      exact hi (hp i)
    let H := (inducedLatticeGraph W).connectedComponentMk ⟨0, h0W⟩
    have h0H : (0 : Fin d → ℤ) ∈ Subtype.val '' H.supp :=
      ⟨⟨0, h0W⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    obtain ⟨hH_sub, hH_fin⟩ := connectedComponent_subset_shellInterior hL hdisj h0H h0I
    have h0_core : (0 : Fin d → ℤ) ∈ coreSetFor d q R W H := by
      rw [mem_coreSetFor_iff_window_subset hq hR h0H]
      rintro _ ⟨n, hn, rfl⟩
      dsimp only
      rw [zero_add]
      exact hω.2 n (by rwa [window_def, Finset.mem_coe] at hn)
    have hcore_ne : (coreSetFor d q R W H).Nonempty := ⟨0, h0_core⟩
    let hcore_fin : (coreSetFor d q R W H).Finite :=
      (hH_fin.image Subtype.val).subset (coreSetFor_subset_verts d q R W H)
    let t := lexMin (coreSetFor d q R W H) hcore_fin hcore_ne
    have htI : t ∈ I := by
      have ht_core : t ∈ coreSetFor d q R W H := lexMin_mem hcore_fin hcore_ne
      have ht_int : t ∈ shellInterior d z L := hH_sub (coreSetFor_subset_verts d q R W H ht_core)
      rwa [shellInterior_def, Finset.mem_coe] at ht_int
    have ht_rep : t ∈ randomRepSet d r q R ω := by
      rw [randomRepSet_def, mem_repSetFor_iff]
      exact ⟨H, hH_fin, lexMin_mem hcore_fin hcore_ne, fun y hy ↦ lexMin_le hcore_fin hcore_ne hy⟩
    exact Set.mem_iUnion₂.mpr ⟨t, htI, ht_rep⟩
  have hmeas_le : modelProb d r E ≤
      ∑ t ∈ I, modelProb d r {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} :=
    (measure_mono hE_sub).trans (measure_biUnion_finset_le I _)
  have hreal_le : (modelProb d r).real E ≤
      ∑ t ∈ I, (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} := by
    rw [measureReal_def]
    have hfin : ∑ t ∈ I, modelProb d r {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    calc (modelProb d r E).toReal
        ≤ (∑ t ∈ I, modelProb d r {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω}).toReal :=
          ENNReal.toReal_mono hfin hmeas_le
      _ = ∑ t ∈ I, (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} := by
          rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hsum_eq : ∑ t ∈ I, (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} =
      (((2 * L - 1) ^ d : ℕ) : ℝ) * repDensity d r q R := by
    have hstat : ∀ t ∈ I,
        (modelProb d r).real {ω : ModelSpace d r | t ∈ randomRepSet d r q R ω} =
          repDensity d r q R := fun t _ ↦ by
      rw [measureReal_modelProb_mem_randomRepSet, ← repDensity_eq_modelProb hdr]
    rw [Finset.sum_congr rfl hstat, Finset.sum_const, nsmul_eq_mul,
      card_shellInteriorFinset d z hL]
  exact hreal_le.trans_eq hsum_eq

end ShellAndConfinement

/-! ### Theorem 7.1: Dimension-uniform two-term asymptotic -/

section MainDimensionTheorem

private lemma exists_dimension_threshold (r K₁ : ℕ) (hr : 1 ≤ r) :
    ∃ R₅ : ℝ, 2 ≤ R₅ ∧ ∀ R : ℝ, R₅ ≤ R →
      max (max (shellR2 r) ((2 : ℝ) ^ r))
        (max (3 * (max K₁ 3 : ℝ)) (Real.exp 2000)) ≤ R ∧
      (Real.log R) ^ (3 * r + 1) ≤ R ^ (1 / 4 : ℝ) ∧
      8 * (r : ℝ) * Real.log (Real.log R) + 16 + 8 * Real.log (max K₁ 3 : ℝ) ≤ Real.log R := by
  have hev1 : ∀ᶠ R : ℝ in atTop,
      max 2 (max (max (shellR2 r) ((2 : ℝ) ^ r))
        (max (3 * (max K₁ 3 : ℝ)) (Real.exp 2000))) ≤ R :=
    eventually_ge_atTop _
  have hev2 : ∀ᶠ R : ℝ in atTop, (Real.log R) ^ (3 * r + 1) ≤ R ^ (1 / 4 : ℝ) := by
    have ho := (isLittleO_log_rpow_rpow_atTop ((3 * r + 1 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with R hR hR1
    have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.rpow_natCast, one_mul] at hR
    exact hR
  have hev3 : ∀ᶠ R : ℝ in atTop,
      8 * (r : ℝ) * Real.log (Real.log R) + 16 + 8 * Real.log (max K₁ 3 : ℝ) ≤ Real.log R := by
    have hlog_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      Real.tendsto_log_atTop
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hbound := hlog_o.bound (by positivity : (0 : ℝ) < 1 / (16 * (r : ℝ)))
    have hconst : ∀ᶠ R : ℝ in atTop, 16 + 8 * Real.log (max K₁ 3 : ℝ) ≤ Real.log R / 2 :=
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * (16 + 8 * Real.log (max K₁ 3 : ℝ)))
        |>.mono fun R hR ↦ by linarith
    filter_upwards [hbound, hconst, eventually_ge_atTop (Real.exp 1)] with R hR hc hRe
    have hT1 : 1 ≤ Real.log R := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hRe
    simp only [Function.comp_apply, Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hT1),
      Real.norm_of_nonneg (by linarith : 0 ≤ Real.log R)] at hR
    have h1 : 8 * (r : ℝ) * Real.log (Real.log R) ≤ Real.log R / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 8 * (r : ℝ))
      have heq : 8 * (r : ℝ) * (1 / (16 * (r : ℝ)) * Real.log R) = Real.log R / 2 := by
        field_simp [hr_pos.ne']; ring
      linarith
    linarith
  obtain ⟨R₅, hR₅⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨max 2 R₅, le_max_left 2 R₅, fun R hR ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR₅ R ((le_max_right 2 R₅).trans hR)
  exact ⟨(le_max_right _ _).trans h1, h2, h3⟩

private lemma uniform_survivors_and_ranges {d r K₁ : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : 1 < d * r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ}
    (hR2 : shellR2 r ≤ R) (h2r_le_R : (2 : ℝ) ^ r ≤ R)
    (hK1_le_R : 3 * (max K₁ 3 : ℝ) ≤ R) (hexp2000 : Real.exp 2000 ≤ R)
    (hdR : (d : ℝ) ≤ c8Const r * (Real.log R) ^ r)
    (hlog_rpow : (Real.log R) ^ (3 * r + 1) ≤ R ^ (1 / 4 : ℝ))
    (hloglog_bd : 8 * (r : ℝ) * Real.log (Real.log R) + 16 +
      8 * Real.log (max K₁ 3 : ℝ) ≤ Real.log R) :
    let C_u : ℝ := 25 + 24 * Real.exp 2 + 8
    let y := shellY r R
    let K := minUncoveredCount d r q R
    let Ky := uncoveredCount d r q R y 0
    R ≤ (windowCount d q R : ℝ) ∧
    Real.log (windowCount d q R : ℝ) ≤ 2 * (d : ℝ) * Real.log R ∧
    |(K : ℝ) - K0Const d r q R| ≤ C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) ∧
    |(Ky : ℝ) - K0Const d r q R| ≤ C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) ∧
    3 ≤ K ∧ (K : ℝ) ≤ (windowCount d q R : ℝ) ∧ |K0Const d r q R - (K : ℝ)| ≤ (K : ℝ) / 2 ∧
    K₁ ≤ Ky ∧ 3 ≤ Ky ∧ (Ky : ℝ) ≤ (windowCount d q R : ℝ) ∧
    |K0Const d r q R - (Ky : ℝ)| ≤ (Ky : ℝ) / 2 ∧
    (3 * R) ^ (1 / (r : ℝ)) ≤ (Ky : ℝ) ∧
    2 ≤ (2 * R) ^ (1 / (r : ℝ)) ∧
    3 * R ^ (1 / 4 : ℝ) ≤ R := by
  intro C_u y K Ky
  have hT_ge2000 : 2000 ≤ Real.log R := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos _) hexp2000
  have hR_pos : 0 < R := (Real.exp_pos 2000).trans_le hexp2000
  have hRe : Real.exp 1 ≤ R := (Real.exp_le_exp.mpr (by norm_num)).trans hexp2000
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_ge2 : 2 ≤ d * r := by omega
  have hT_pos : 0 < Real.log R := by linarith
  have hR_qtr_ge10 : 10 ≤ R ^ (1 / 4 : ℝ) := by
    have h1 : Real.exp 500 ≤ R ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hR_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (10 : ℝ) ≤ Real.exp 500 := by linarith [Real.add_one_le_exp (500 : ℝ)]
    linarith
  have hR_half_eq : R ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) = R ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hR_pos]; norm_num
  have hR_half_sq : R ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R := by
    rw [← Real.rpow_add hR_pos]; norm_num
  have hR_half_ge100 : 100 ≤ R ^ (1 / 2 : ℝ) := by nlinarith only [hR_qtr_ge10, hR_half_eq]
  have hd_le_Tr : (d : ℝ) ≤ (Real.log R) ^ r :=
    hdR.trans (mul_le_of_le_one_left (pow_nonneg hT_pos.le r) (c8Const_le_one hr))
  have hd3T_le : (d : ℝ) ^ 3 * Real.log R ≤ R ^ (1 / 4 : ℝ) := by
    have hpow : (d : ℝ) ^ 3 * Real.log R ≤ (Real.log R) ^ (3 * r + 1) := by
      calc (d : ℝ) ^ 3 * Real.log R
          ≤ ((Real.log R) ^ r) ^ 3 * Real.log R :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_pos.le hd_le_Tr 3) hT_pos.le
        _ = (Real.log R) ^ (3 * r + 1) := by rw [← pow_mul, mul_comm r 3, pow_succ]
    exact hpow.trans hlog_rpow
  have hd2_le_Rqtr : (d : ℝ) ^ 2 ≤ R ^ (1 / 4 : ℝ) := by
    have h1 : (d : ℝ) ^ 2 * 1 ≤ (d : ℝ) ^ 2 * ((d : ℝ) * Real.log R) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hd_ge1, hT_ge2000]) (sq_nonneg _)
    linarith [show (d : ℝ) ^ 2 * ((d : ℝ) * Real.log R) = (d : ℝ) ^ 3 * Real.log R by ring]
  have hRd : (d : ℝ) < R := by
    have hd_le : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_ge1]
    nlinarith only [hd_le, hd2_le_Rqtr, hR_qtr_ge10, hR_half_eq, hR_half_sq, hR_half_ge100]
  have hd2_le_R : (d : ℝ) ^ 2 ≤ R := by
    nlinarith only [hd2_le_Rqtr, hR_qtr_ge10, hR_half_eq, hR_half_sq, hR_half_ge100]
  have hN_bds := windowCount_bounds hd hq hR_pos.le
  have hN_ge_R : R ≤ (windowCount d q R : ℝ) := by
    by_cases hd1 : d = 1
    · simpa [hd1] using hN_bds.1
    · have hd2 : 2 ≤ d := by omega
      have hRd_ge1 : 1 ≤ R / (d : ℝ) := (one_le_div hd_pos).mpr hRd.le
      have hpow2 : (R / (d : ℝ)) ^ 2 ≤ (R / (d : ℝ)) ^ d := pow_le_pow_right₀ hRd_ge1 hd2
      have hsq_ge : R ≤ (R / (d : ℝ)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (pow_pos hd_pos 2)]
        exact mul_le_mul_of_nonneg_left hd2_le_R hR_pos.le |>.trans_eq (by ring)
      exact hsq_ge.trans (hpow2.trans hN_bds.1)
  have hN_pos : (0 : ℝ) < (windowCount d q R : ℝ) := hR_pos.trans_le hN_ge_R
  have hlogN_err := abs_log_windowCount_sub_le hd hr hq hRe hdR
  have hlogK1_nn : 0 ≤ Real.log (max K₁ 3 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_max_right K₁ 3 : 3 ≤ max K₁ 3) |>.trans' (by norm_num))
  have hlogN_hi : Real.log (windowCount d q R : ℝ) ≤ 2 * (d : ℝ) * Real.log R := by
    have h2 := (abs_le.mp hlogN_err).2
    have h3 : (r : ℝ) * Real.log (Real.log R) + 2 ≤ Real.log R := by linarith
    nlinarith only [h2, h3, hd_pos]
  let Sy := primesUpTo ⌊y⌋₊
  let M : ℕ := ∏ p ∈ Sy, (p : ℕ) ^ r
  have hM_le : (M : ℝ) ≤ R ^ (1 / 4 : ℝ) := prod_primesUpTo_shellY_le hr hR2
  have hδ_le : deltaConst d q ≤ (d : ℝ) / 2 := deltaConst_le_half_dim hd hq
  have hδ_nn : 0 ≤ deltaConst d q := deltaConst_nonneg d q
  let h : ℝ := (d : ℝ) * (M : ℝ)
  have hsmall_hδ : (d : ℝ) * (h + deltaConst d q) / R ≤ 1 / 4 := by
    rw [div_le_iff₀ hR_pos]
    have hhd : h + deltaConst d q ≤ (d : ℝ) * (R ^ (1 / 4 : ℝ) + 1) := by
      have : h ≤ (d : ℝ) * R ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hM_le hd_pos.le
      linarith
    have h1 : (d : ℝ) * (h + deltaConst d q) ≤ (d : ℝ) ^ 2 * (R ^ (1 / 4 : ℝ) + 1) := by
      calc (d : ℝ) * (h + deltaConst d q)
          ≤ (d : ℝ) * ((d : ℝ) * (R ^ (1 / 4 : ℝ) + 1)) := mul_le_mul_of_nonneg_left hhd hd_pos.le
        _ = (d : ℝ) ^ 2 * (R ^ (1 / 4 : ℝ) + 1) := by ring
    have h2 : (d : ℝ) ^ 2 * (R ^ (1 / 4 : ℝ) + 1) ≤ 2 * R ^ (1 / 2 : ℝ) := by
      have : R ^ (1 / 4 : ℝ) + 1 ≤ 2 * R ^ (1 / 4 : ℝ) := by linarith
      calc (d : ℝ) ^ 2 * (R ^ (1 / 4 : ℝ) + 1)
          ≤ R ^ (1 / 4 : ℝ) * (2 * R ^ (1 / 4 : ℝ)) :=
            mul_le_mul hd2_le_Rqtr this (by positivity) (by positivity)
        _ = 2 * R ^ (1 / 2 : ℝ) := by rw [← hR_half_eq]; ring
    nlinarith only [h1, h2, hR_half_ge100, hR_half_sq]
  have hRhδ_nn : 0 ≤ R - h - deltaConst d q := by
    have h1 : (d : ℝ) * (h + deltaConst d q) ≤ R / 4 :=
      (div_le_iff₀ hR_pos).mp hsmall_hδ |>.trans_eq (by ring)
    have h2 : h + deltaConst d q ≤ (d : ℝ) * (h + deltaConst d q) :=
      le_mul_of_one_le_left (by positivity) hd_ge1
    linarith
  have hbdry_le : ((windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ)) ≤
      (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
    have hrat := boundary_ratio_le hd hq hR_pos (by positivity) hRhδ_nn hsmall_hδ
    have h3_le : 3 * (d : ℝ) * (h + 2 * deltaConst d q) / R ≤ 1 / ((d : ℝ) * Real.log R) := by
      rw [div_le_div_iff₀ hR_pos (mul_pos hd_pos hT_pos), one_mul]
      have hhd : h + 2 * deltaConst d q ≤ (d : ℝ) * (R ^ (1 / 4 : ℝ) + 1) := by
        have : h ≤ (d : ℝ) * R ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hM_le hd_pos.le
        linarith
      have h1 : 3 * (d : ℝ) * (h + 2 * deltaConst d q) * ((d : ℝ) * Real.log R) ≤
          3 * ((d : ℝ) ^ 3 * Real.log R) * (R ^ (1 / 4 : ℝ) + 1) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhd (by positivity : (0 : ℝ) ≤ 3 * (d : ℝ)))
          (mul_nonneg hd_pos.le hT_pos.le)
        linarith [show 3 * (d : ℝ) * ((d : ℝ) * (R ^ (1 / 4 : ℝ) + 1)) * ((d : ℝ) * Real.log R) =
          3 * ((d : ℝ) ^ 3 * Real.log R) * (R ^ (1 / 4 : ℝ) + 1) by ring]
      have h2 : 3 * ((d : ℝ) ^ 3 * Real.log R) * (R ^ (1 / 4 : ℝ) + 1) ≤
          6 * R ^ (1 / 2 : ℝ) := by
        have : R ^ (1 / 4 : ℝ) + 1 ≤ 2 * R ^ (1 / 4 : ℝ) := by linarith
        calc 3 * ((d : ℝ) ^ 3 * Real.log R) * (R ^ (1 / 4 : ℝ) + 1)
            ≤ 3 * R ^ (1 / 4 : ℝ) * (2 * R ^ (1 / 4 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hd3T_le (by norm_num)) this
                (by positivity) (by positivity)
          _ = 6 * R ^ (1 / 2 : ℝ) := by rw [← hR_half_eq]; ring
      nlinarith only [h1, h2, hR_half_ge100, hR_half_sq]
    have hle := hrat.trans h3_le
    rw [div_le_iff₀ hN_pos] at hle
    simpa [div_eq_mul_inv, mul_comm] using hle
  have hy2 : 2 ≤ y := by
    rw [show y = shellY r R from rfl, shellY_def, le_div_iff₀ (by positivity)]
    have : 16 * (r : ℝ) ≤ Real.log R := by
      rw [← Real.log_exp (16 * (r : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (by simpa [shellR2_def] using hR2)
    linarith
  have heuler_err : |(∏ p ∈ Sy, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))) -
      (zetaReal ((d * r : ℕ) : ℝ))⁻¹| ≤ 24 / ((d : ℝ) * Real.log R) := by
    have h1 := abs_prod_primesUpTo_sub_inv_zetaReal_le hs_ge2 hy2
    have heq : 3 / (((d * r : ℕ) : ℝ) * y) = 24 / ((d : ℝ) * Real.log R) := by
      rw [show y = shellY r R from rfl, shellY_def, Nat.cast_mul]
      field_simp [hd_pos.ne', hr_pos.ne', hT_pos.ne']; ring
    rwa [heq] at h1
  have hKy_err_all : ∀ v : ModelSpace d r,
      |(uncoveredCount d r q R y v : ℝ) - K0Const d r q R| ≤
        25 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
    intro v
    have hblk := abs_uncoveredCount_sub_euler_le (d := d) (r := r) hq (R := R) (y := y) v
    have hK0_eq : K0Const d r q R = (windowCount d q R : ℝ) * (zetaReal ((d * r : ℕ) : ℝ))⁻¹ := by
      rw [K0Const_def, div_eq_mul_inv]
    rw [hK0_eq]
    have htri : |(uncoveredCount d r q R y v : ℝ) -
        (windowCount d q R : ℝ) * (zetaReal ((d * r : ℕ) : ℝ))⁻¹| ≤
        |(uncoveredCount d r q R y v : ℝ) -
          (windowCount d q R : ℝ) * ∏ p ∈ Sy, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))| +
        (windowCount d q R : ℝ) *
          |(∏ p ∈ Sy, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))) -
            (zetaReal ((d * r : ℕ) : ℝ))⁻¹| := by
      have h1 := abs_sub_le (uncoveredCount d r q R y v : ℝ)
        ((windowCount d q R : ℝ) * ∏ p ∈ Sy, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))))
        ((windowCount d q R : ℝ) * (zetaReal ((d * r : ℕ) : ℝ))⁻¹)
      rw [← mul_sub, abs_mul, abs_of_pos hN_pos] at h1
      exact h1
    have h2 : (windowCount d q R : ℝ) *
        |(∏ p ∈ Sy, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))) -
          (zetaReal ((d * r : ℕ) : ℝ))⁻¹| ≤
        24 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
      calc (windowCount d q R : ℝ) * _
          ≤ (windowCount d q R : ℝ) * (24 / ((d : ℝ) * Real.log R)) :=
            mul_le_mul_of_nonneg_left heuler_err hN_pos.le
        _ = 24 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by ring
    dsimp only at hblk
    have h25 : (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) +
        24 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) =
        25 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by ring
    linarith [hblk, hbdry_le, htri, h2, h25]
  have hdδR : (d : ℝ) * deltaConst d q / R ≤ 1 / 2 := by
    have hh_nn : 0 ≤ h := by positivity
    have : (d : ℝ) * deltaConst d q ≤ (d : ℝ) * (h + deltaConst d q) :=
      mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    exact ((div_le_div_of_nonneg_right this hR_pos.le).trans hsmall_hδ).trans (by norm_num)
  have hlog_cond : Real.log 2 + 2 * (r : ℝ) * Real.log (Real.log R) ≤ Real.log R / 4 := by
    linarith [Real.log_two_lt_d9]
  obtain ⟨v_min, hv_min⟩ := exists_uncoveredCount_eq_minUncoveredCount d r q R
  have hK_err : |(K : ℝ) - K0Const d r q R| ≤
      C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
    have h1 := hKy_err_all v_min
    have h2 := intermediate_primes_cover_bound hd hr hdr hq hR2 hdR hdδR hlog_cond v_min
    dsimp only at h2
    have hy_le_z : y ≤ (2 * R) ^ (1 / (r : ℝ)) := by
      have harg : y < Real.log R / (r : ℝ) := by
        rw [show y = shellY r R from rfl, shellY_def]
        have : 0 < Real.log R / (r : ℝ) := div_pos hT_pos hr_pos
        linarith [show Real.log R / (8 * (r : ℝ)) = (Real.log R / (r : ℝ)) / 8 by ring]
      have hexp : y < R ^ (1 / (r : ℝ)) := by
        rw [Real.rpow_def_of_pos hR_pos,
          show Real.log R * (1 / (r : ℝ)) = Real.log R / (r : ℝ) by ring]
        exact harg.trans (by linarith [Real.add_one_le_exp (Real.log R / (r : ℝ))])
      exact hexp.le.trans (Real.rpow_le_rpow hR_pos.le (by linarith) (by positivity))
    have hnn : 0 ≤ (uncoveredCount d r q R y v_min : ℝ) - (K : ℝ) := by
      have := uncoveredCount_anti_cutoff (d := d) (r := r) (q := q) (R := R) hy_le_z v_min
      rw [hv_min] at this
      have : (K : ℝ) ≤ (uncoveredCount d r q R y v_min : ℝ) := by exact_mod_cast this
      linarith
    rw [hv_min] at h2
    rw [abs_le] at h1 ⊢
    have hCu_eq : 25 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) +
        (24 * Real.exp 2 + 8) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) =
        C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
      dsimp only [C_u]; ring
    have hterm_nn : 0 ≤ (24 * Real.exp 2 + 8) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) :=
      div_nonneg (mul_nonneg (by positivity) hN_pos.le) (mul_pos hd_pos hT_pos).le
    constructor
    · linarith
    · linarith
  have hKy_err : |(Ky : ℝ) - K0Const d r q R| ≤
      C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
    refine (hKy_err_all 0).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 25 ≤ C_u := by dsimp only [C_u]; linarith [Real.exp_pos 2]
    exact mul_le_mul_of_nonneg_right this hN_pos.le
  have hzeta_gt1 : 1 < zetaReal ((d * r : ℕ) : ℝ) := one_lt_zetaReal (by exact_mod_cast hdr)
  have hzeta_lt2 : zetaReal ((d * r : ℕ) : ℝ) < 2 := zetaReal_lt_two (by exact_mod_cast hs_ge2)
  have hK0_lo : (windowCount d q R : ℝ) / 2 < K0Const d r q R := by
    rw [K0Const_def]
    exact div_lt_div_of_pos_left hN_pos (zero_lt_one.trans hzeta_gt1) hzeta_lt2
  have hCu_small : C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) ≤
      (windowCount d q R : ℝ) / 6 := by
    have he2 : Real.exp 2 < 8 := by
      have he := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith only [he, Real.exp_pos 1]
    have hCu_lt : C_u < 230 := by dsimp only [C_u]; linarith
    have hdT_ge : 2000 ≤ (d : ℝ) * Real.log R := by nlinarith only [hd_ge1, hT_ge2000]
    rw [div_le_div_iff₀ (mul_pos hd_pos hT_pos) (by norm_num)]
    nlinarith only [hCu_lt, hdT_ge, hN_pos]
  have hK_lo : (windowCount d q R : ℝ) / 3 ≤ (K : ℝ) := by linarith [(abs_le.mp hK_err).1]
  have hKy_lo : (windowCount d q R : ℝ) / 3 ≤ (Ky : ℝ) := by linarith [(abs_le.mp hKy_err).1]
  have hK_le_N : (K : ℝ) ≤ (windowCount d q R : ℝ) := by
    have : K ≤ windowCount d q R := by
      rw [show K = minUncoveredCount d r q R from rfl, ← hv_min, uncoveredCount_def,
        uncoveredFinset_def, windowCount_def]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast this
  have hKy_le_N : (Ky : ℝ) ≤ (windowCount d q R : ℝ) := by
    have : Ky ≤ windowCount d q R := by
      rw [show Ky = uncoveredCount d r q R y 0 from rfl, uncoveredCount_def, uncoveredFinset_def,
        windowCount_def]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast this
  have ht_le_N3 : (3 * R) ^ (1 / (r : ℝ)) ≤ (windowCount d q R : ℝ) / 3 := by
    by_cases hd1 : d = 1
    · have hr2 : 2 ≤ r := by rw [hd1] at hdr; omega
      have h1 : (3 * R) ^ (1 / (r : ℝ)) ≤ (3 * R) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2))
      have h2 : (3 * R) ^ (1 / 2 : ℝ) ≤ R / 3 := by
        have hsq : ((3 * R) ^ (1 / 2 : ℝ)) ^ 2 ≤ (R / 3) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
          have hR27 : 27 ≤ R := by
            linarith [show (27 : ℝ) ≤ Real.exp 2000 by linarith [Real.add_one_le_exp (2000 : ℝ)]]
          nlinarith only [hR27]
        have hnn := Real.rpow_nonneg (by positivity : 0 ≤ 3 * R) (1 / 2 : ℝ)
        nlinarith only [hsq, hnn, hR_pos]
      exact h1.trans (h2.trans (by linarith))
    · have hd2 : 2 ≤ d := by omega
      have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have ht_pos : 0 < (3 * R) ^ (1 / (r : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      rw [← Real.log_le_log_iff ht_pos (by positivity)]
      rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hR_pos.ne',
        Real.log_div hN_pos.ne' (by norm_num)]
      have hinvr : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le
      have hlog3_le : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have he := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [he]
        rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) h3e
      have hlogt : 1 / (r : ℝ) * (Real.log 3 + Real.log R) ≤ Real.log 3 + Real.log R :=
        mul_le_of_le_one_left (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 3)]) hinvr
      have hlogN_d : (d : ℝ) * (Real.log R - (r : ℝ) * Real.log (Real.log R)) ≤
          Real.log (windowCount d q R : ℝ) := by
        have hlo := Real.log_le_log (pow_pos (div_pos hR_pos hd_pos) d) hN_bds.1
        rw [Real.log_pow, Real.log_div hR_pos.ne' hd_pos.ne'] at hlo
        have hlogd : Real.log (d : ℝ) ≤ (r : ℝ) * Real.log (Real.log R) := by
          simpa [Real.log_pow] using Real.log_le_log hd_pos hd_le_Tr
        nlinarith only [hlo, hlogd, hd_pos]
      have h1 : (r : ℝ) * Real.log (Real.log R) ≤ Real.log R / 4 := by linarith
      nlinarith only [hlogt, hlogN_d, h1, hlog3_le, hd2_r, hT_ge2000]
  have hmaxK1_le_N3 : (max K₁ 3 : ℝ) ≤ (windowCount d q R : ℝ) / 3 := by linarith
  have hK_ge3 : 3 ≤ K := by
    have : (3 : ℝ) ≤ (K : ℝ) :=
      (by exact_mod_cast le_max_right K₁ 3 : (3 : ℝ) ≤ (max K₁ 3 : ℝ)).trans
        (hmaxK1_le_N3.trans hK_lo)
    exact_mod_cast this
  have hKy_ge_K1 : K₁ ≤ Ky := by
    have : (K₁ : ℝ) ≤ (Ky : ℝ) :=
      (by exact_mod_cast le_max_left K₁ 3 : (K₁ : ℝ) ≤ (max K₁ 3 : ℝ)).trans
        (hmaxK1_le_N3.trans hKy_lo)
    exact_mod_cast this
  have hKy_ge3 : 3 ≤ Ky := by
    have : (3 : ℝ) ≤ (Ky : ℝ) :=
      (by exact_mod_cast le_max_right K₁ 3 : (3 : ℝ) ≤ (max K₁ 3 : ℝ)).trans
        (hmaxK1_le_N3.trans hKy_lo)
    exact_mod_cast this
  have hz_ge2 : 2 ≤ (2 * R) ^ (1 / (r : ℝ)) := by
    have h2pow : (2 : ℝ) ^ r ≤ 2 * R := by linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ r) ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hr_pos.ne',
            Real.rpow_one]
      _ ≤ (2 * R) ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (by positivity) h2pow (by positivity)
  have h3qtr : 3 * R ^ (1 / 4 : ℝ) ≤ R := by
    nlinarith only [hR_qtr_ge10, hR_half_eq, hR_half_sq, hR_half_ge100]
  exact ⟨hN_ge_R, hlogN_hi, hK_err, hKy_err, hK_ge3, hK_le_N,
    by rw [abs_sub_comm]; exact hK_err.trans (by linarith),
    hKy_ge_K1, hKy_ge3, hKy_le_N,
    by rw [abs_sub_comm]; exact hKy_err.trans (by linarith),
    ht_le_N3.trans hKy_lo, hz_ge2, h3qtr⟩

/-- Theorem 7.1 (`thm:dimension`, `eq:uniform-asymptotic`): for every integer $r \ge 1$, there exist
a threshold $R_5(r) \ge 2$ and a constant $C_5(r) > 0$ such that for all $d \ge 1$ with $dr > 1$,
all real $R \ge R_5(r)$ with $d \le c_8(r)(\log R)^r$, and all $1 \le q \le \infty$, all three
densities $\lambda_{d,r,q}(R), \kappa_{d,r,q}(R), \eta_{d,r,q}(R)$ are positive and satisfy
$|-\log \xi_{d,r,q}(R) - \Phi_{dr}(N_{d,q}(R) / \zeta(dr))| \le C_5(r)\, dr\, N_{d,q}(R)$. -/
theorem exists_dimension_uniform_asymptotic {r : ℕ} (hr : 1 ≤ r) :
    ∃ R₅ : ℝ, 2 ≤ R₅ ∧ ∃ C₅ > 0,
      ∀ {d : ℕ} {R : ℝ} {q : ℝ≥0∞},
        1 ≤ d → 1 < d * r → R₅ ≤ R → (d : ℝ) ≤ c8Const r * (Real.log R) ^ r → 1 ≤ q →
        0 < repDensity d r q R ∧
        0 < deepRepDensity d r q R ∧
        0 < deepDensity d r q R ∧
        |(-Real.log (repDensity d r q R)) - Phi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
          C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) ∧
        |(-Real.log (deepRepDensity d r q R)) - Phi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
          C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) ∧
        |(-Real.log (deepDensity d r q R)) - Phi ((d * r : ℕ) : ℝ) (K0Const d r q R)| ≤
          C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
  obtain ⟨A₀, hA₀_pos, hdeep_up⟩ := exists_neg_log_deepDensity_ge
  obtain ⟨A₁, hA₁_pos, K₁, hK₁_ge, hpat_lo⟩ := exists_pattern_lower
  obtain ⟨C_sh, hCsh_pos, hshell_cost⟩ := exists_dimension_shell_cost_bound
  obtain ⟨R₅, hR₅_ge2, hR₅⟩ := exists_dimension_threshold r K₁ hr
  let C_u : ℝ := 25 + 24 * Real.exp 2 + 8
  let C₅ : ℝ := max (12 * C_u + A₀) (12 * C_u + A₁ + 1 / 4 + 2 * C_sh + 2)
  have hC₅_pos : 0 < C₅ :=
    (show 0 < 12 * C_u + A₀ by positivity).trans_le (le_max_left _ _)
  refine ⟨R₅, hR₅_ge2, C₅, hC₅_pos, fun {d R q} hd hdr hR hdR hq ↦ ?_⟩
  obtain ⟨hR_max, hlog_rpow, hloglog_bd⟩ := hR₅ R hR
  have hR2 : shellR2 r ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR_max)
  have h2r_le_R : (2 : ℝ) ^ r ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR_max)
  have hK1_le_R : 3 * (max K₁ 3 : ℝ) ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR_max)
  have hexp2000 : Real.exp 2000 ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR_max)
  have hR_pos : 0 < R := (Real.exp_pos 2000).trans_le hexp2000
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_ge2 : 2 ≤ d * r := by omega
  have hs_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d * r)
  have hT_pos : 0 < Real.log R := by
    have : 2000 ≤ Real.log R := by
      rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos _) hexp2000
    linarith
  obtain ⟨hN_ge_R, hlogN_hi, hK_err, hKy_err, hK_ge3, hK_le_N, hK_half,
      hKy_ge_K1, hKy_ge3, hKy_le_N, hKy_half, ht_le_Ky, hz_ge2, h3qtr⟩ :=
    uniform_survivors_and_ranges hd hr hdr hq hR2 h2r_le_R hK1_le_R hexp2000 hdR
      hlog_rpow hloglog_bd
  have hN_pos : (0 : ℝ) < (windowCount d q R : ℝ) := hR_pos.trans_le hN_ge_R
  let y := shellY r R
  let t : ℝ := (3 * R) ^ (1 / (r : ℝ))
  let K : ℕ := minUncoveredCount d r q R
  let Ky : ℕ := uncoveredCount d r q R y 0
  -- Upper bound on deepDensity (lower bound on -log deepDensity)
  have hdeep_lower : Phi ((d * r : ℕ) : ℝ) (K0Const d r q R) -
      C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) ≤ -Real.log (deepDensity d r q R) := by
    have h1 := hdeep_up hr hdr hq hR_pos.le hK_ge3 hz_ge2
    have hstab := abs_Phi_add_sub_Phi_le hs_ge2 (K := (K : ℝ)) (E := K0Const d r q R - (K : ℝ))
      (by exact_mod_cast hK_ge3) hK_half
    rw [add_sub_cancel, c2Const_def] at hstab
    have hlogK_le : Real.log (K : ℝ) ≤ 2 * (d : ℝ) * Real.log R :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le_N).trans hlogN_hi
    have hstab_bd : |Phi ((d * r : ℕ) : ℝ) (K0Const d r q R) - Phi ((d * r : ℕ) : ℝ) (K : ℝ)| ≤
        12 * C_u * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
      have hKerr' : |K0Const d r q R - (K : ℝ)| ≤
          C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by rwa [abs_sub_comm]
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      calc |Phi ((d * r : ℕ) : ℝ) (K0Const d r q R) - Phi ((d * r : ℕ) : ℝ) (K : ℝ)|
          ≤ 6 * ((d * r : ℕ) : ℝ) * |K0Const d r q R - (K : ℝ)| * Real.log (K : ℝ) := hstab
        _ ≤ 6 * ((d * r : ℕ) : ℝ) *
              (C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R)) *
              (2 * (d : ℝ) * Real.log R) := by gcongr
        _ = 12 * C_u * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
            field_simp [hd_pos.ne', hT_pos.ne']; ring
    have hA0_bd : A₀ * ((d * r : ℕ) : ℝ) * (K : ℝ) ≤
        A₀ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by gcongr
    have hC5_ge : (12 * C_u + A₀) * (((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ)) ≤
        C₅ * (((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hs_pos hN_pos).le
    have hstab_le := (abs_le.mp hstab_bd).2
    linarith
  -- Lower bound on repDensity via shell + PatternCovering + confinement transfer
  obtain ⟨z_sh, L, hRL, hL_rpow, hL2R, hwin_sub, hsh_avoid, hsh_mod, hsh_sep⟩ :=
    exists_shell (d := d) hr hR2 (fun _ _ ↦ 0)
  have hL_ge1 : 1 ≤ L := by
    have : (1 : ℝ) < (L : ℝ) :=
      (by linarith [Real.add_one_le_exp (2000 : ℝ)] : (1 : ℝ) < R).trans hRL
    exact_mod_cast this.le
  let P := windowFinset d q R
  let shFinset := shellFinset d z_sh L
  have hdisj_PS : Disjoint P shFinset :=
    (disjoint_shellInteriorFinset_shellFinset d z_sh L).mono_left (hwin_sub q hq)
  have hy2 : 2 ≤ y := by
    rw [show y = shellY r R from rfl, shellY_def, le_div_iff₀ (by positivity)]
    have : 16 * (r : ℝ) ≤ Real.log R := by
      rw [← Real.log_exp (16 * (r : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (by simpa [shellR2_def] using hR2)
    linarith
  have hy_le_t : y ≤ t := by
    have harg : y < Real.log R / (r : ℝ) := by
      rw [show y = shellY r R from rfl, shellY_def]
      have : 0 < Real.log R / (r : ℝ) := div_pos hT_pos hr_pos
      linarith [show Real.log R / (8 * (r : ℝ)) = (Real.log R / (r : ℝ)) / 8 by ring]
    have hexp : y < R ^ (1 / (r : ℝ)) := by
      rw [Real.rpow_def_of_pos hR_pos,
        show Real.log R * (1 / (r : ℝ)) = Real.log R / (r : ℝ) by ring]
      exact harg.trans (by linarith [Real.add_one_le_exp (Real.log R / (r : ℝ))])
    exact hexp.le.trans (Real.rpow_le_rpow hR_pos.le (by linarith) (by positivity))
  have hvT : ∀ p ∈ primesUpTo ⌊y⌋₊, ∀ m ∈ shFinset,
      (fun i : Fin d ↦ (m i : ZMod ((p : ℕ) ^ r))) ≠ (0 : ModelSpace d r) p := by
    intro p hp m hm hEq
    have hle : ((p : ℕ) : ℝ) ≤ y := (mem_primesUpTo_floor_iff p y).mp hp
    obtain ⟨i, hi⟩ := hsh_avoid p hle m hm
    exact hi (congrFun hEq i)
  have hKy_card : (patternUncoveredFinset d r P y 0).card = Ky := by
    rw [patternUncoveredFinset_windowFinset, ← uncoveredCount_def]
  have ht_le_Kylog : t ≤ ((patternUncoveredFinset d r P y 0).card : ℝ) *
      Real.log ((patternUncoveredFinset d r P y 0).card : ℝ) := by
    rw [hKy_card]
    have hlogKy_ge1 : 1 ≤ Real.log (Ky : ℝ) := by
      have he3 : Real.exp 1 ≤ (Ky : ℝ) :=
        Real.exp_one_lt_d9.le.trans
          (by linarith [show (3 : ℝ) ≤ (Ky : ℝ) by exact_mod_cast hKy_ge3])
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he3
    exact ht_le_Ky.trans (le_mul_of_one_le_right (by positivity) hlogKy_ge1)
  have hS_inj : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n₁ ∈ patternUncoveredFinset d r P y 0, ∀ n₂ ∈ patternUncoveredFinset d r P y 0,
        (fun i : Fin d ↦ (n₁ i : ZMod ((p : ℕ) ^ r))) =
          (fun i ↦ (n₂ i : ZMod ((p : ℕ) ^ r))) → n₁ = n₂ := by
    intro p hp n₁ hn₁ n₂ hn₂ hEq
    have hpr : 3 * R < ((p : ℕ) : ℝ) ^ r := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hp hr_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at this
      exact this
    exact (hsh_sep p hpr q hq).1 n₁ (patternUncoveredFinset_subset d r P y 0 hn₁)
      n₂ (patternUncoveredFinset_subset d r P y 0 hn₂) (fun i ↦ congrFun hEq i)
  have hST : ∀ p : Nat.Primes, t < (p : ℝ) →
      ∀ n ∈ patternUncoveredFinset d r P y 0, ∀ m ∈ shFinset,
        (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠
          (fun i ↦ (m i : ZMod ((p : ℕ) ^ r))) := by
    intro p hp n hn m hm hEq
    have hpr : 3 * R < ((p : ℕ) : ℝ) ^ r := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hp hr_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at this
      exact this
    obtain ⟨i, hi⟩ := (hsh_sep p hpr q hq).2 n (patternUncoveredFinset_subset d r P y 0 hn) m hm
    exact hi (congrFun hEq i).symm
  obtain ⟨hu_eighth, hshell_sum_bd⟩ := hshell_cost hd hr hdr hR2 hdR hRL hL2R hsh_mod
  have hc_lt : ∀ p : Nat.Primes, y < (p : ℝ) →
      patternModCount d r shFinset p < (p : ℕ) ^ (d * r) := by
    intro p hp
    have h1 := hu_eighth p hp
    have hden : (0 : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := pow_pos (by exact_mod_cast p.2.pos) _
    have hlt : (patternModCount d r shFinset p : ℝ) < ((p : ℕ) : ℝ) ^ (d * r) := by
      have := (div_le_iff₀ hden).mp h1; linarith
    exact_mod_cast hlt
  obtain ⟨hE_pos, hE_bound, _⟩ := hpat_lo hs_ge2 P shFinset hdisj_PS hy2 hy_le_t 0 hvT
    (hKy_card.symm ▸ hKy_ge_K1) ht_le_Kylog hS_inj hST hc_lt
  rw [hKy_card] at hE_bound
  have htransfer :=
    modelProb_patternEvent_le_mul_repDensity hdr hq hR_pos.le hL_ge1 (hwin_sub q hq)
  have h2L1_pos : (0 : ℝ) < (((2 * L - 1) ^ d : ℕ) : ℝ) := by
    have : 0 < (2 * L - 1) ^ d := pow_pos (by omega) d
    exact_mod_cast this
  have hrep_pos : 0 < repDensity d r q R := by
    by_contra hle; push Not at hle
    have : (((2 * L - 1) ^ d : ℕ) : ℝ) * repDensity d r q R ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2L1_pos.le hle
    linarith
  have hdeepRep_pos : 0 < deepRepDensity d r q R :=
    hrep_pos.trans_le (repDensity_le_deepRepDensity_of_lt hdr hq hR_pos.le)
  have hdeep_pos : 0 < deepDensity d r q R := deepDensity_pos hdr
  have hlog_rep_le : -Real.log (repDensity d r q R) ≤
      -Real.log ((modelProb d r).real (patternEvent d r shFinset P)) +
        (d : ℝ) * Real.log (2 * (L : ℝ) - 1) := by
    have hlog := Real.log_le_log hE_pos htransfer
    rw [Real.log_mul h2L1_pos.ne' hrep_pos.ne', Nat.cast_pow, Real.log_pow,
      Nat.cast_sub (by omega : 1 ≤ 2 * L), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hlog
    linarith
  have hd_le_s : (d : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact le_mul_of_one_le_right hd_pos.le (by exact_mod_cast hr)
  have hT_le_N : Real.log R ≤ (windowCount d q R : ℝ) :=
    (Real.log_le_self hR_pos.le).trans hN_ge_R
  have hstab_Ky : |Phi ((d * r : ℕ) : ℝ) (K0Const d r q R) - Phi ((d * r : ℕ) : ℝ) (Ky : ℝ)| ≤
      12 * C_u * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
    have hstab := abs_Phi_add_sub_Phi_le hs_ge2 (K := (Ky : ℝ)) (E := K0Const d r q R - (Ky : ℝ))
      (by exact_mod_cast hKy_ge3) hKy_half
    rw [add_sub_cancel, c2Const_def] at hstab
    have hKy_pos : (0 : ℝ) < (Ky : ℝ) := by
      have : 0 < Ky := lt_of_lt_of_le (by norm_num) hKy_ge3
      exact_mod_cast this
    have hlogKy_le : Real.log (Ky : ℝ) ≤ 2 * (d : ℝ) * Real.log R :=
      (Real.log_le_log hKy_pos hKy_le_N).trans hlogN_hi
    have hKy_err' : |K0Const d r q R - (Ky : ℝ)| ≤
        C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by rwa [abs_sub_comm]
    have hlogKy_nn : 0 ≤ Real.log (Ky : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) hKy_ge3 : 1 ≤ Ky))
    calc |Phi ((d * r : ℕ) : ℝ) (K0Const d r q R) - Phi ((d * r : ℕ) : ℝ) (Ky : ℝ)|
        ≤ 6 * ((d * r : ℕ) : ℝ) * |K0Const d r q R - (Ky : ℝ)| * Real.log (Ky : ℝ) := hstab
      _ ≤ 6 * ((d * r : ℕ) : ℝ) *
            (C_u * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R)) *
            (2 * (d : ℝ) * Real.log R) := by gcongr
      _ = 12 * C_u * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
          field_simp [hd_pos.ne', hT_pos.ne']; ring
  have hA1_bd : A₁ * ((d * r : ℕ) : ℝ) * (Ky : ℝ) ≤
      A₁ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by gcongr
  have htheta_bd : ((d * r : ℕ) : ℝ) * Chebyshev.theta y ≤
      (1 / 4 : ℝ) * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
    have hth := theta_le_two_mul (by linarith : 0 ≤ y)
    have h2y : ((d * r : ℕ) : ℝ) * (2 * y) = (d : ℝ) * Real.log R / 4 := by
      rw [show y = shellY r R from rfl, shellY_def, Nat.cast_mul]
      field_simp [hr_pos.ne']; ring
    calc ((d * r : ℕ) : ℝ) * Chebyshev.theta y
        ≤ ((d * r : ℕ) : ℝ) * (2 * y) := mul_le_mul_of_nonneg_left hth hs_pos.le
      _ = (d : ℝ) * Real.log R / 4 := h2y
      _ ≤ ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) / 4 := by
          have : (d : ℝ) * Real.log R ≤ ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) :=
            mul_le_mul hd_le_s hT_le_N hT_pos.le hs_pos.le
          linarith
      _ = (1 / 4 : ℝ) * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by ring
  have hshell_bd : -(∑' p : Nat.Primes, if y < (p : ℝ) then
      Real.log (1 - (patternModCount d r shFinset p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) else 0) ≤
      2 * C_sh * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
    have hT_ge1 : 1 ≤ Real.log R := by
      have h2000 : 2000 ≤ Real.log R := by
        rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos _) hexp2000
      linarith
    have hll_nn : 0 ≤ Real.log (Real.log R) + 1 := by linarith [Real.log_nonneg hT_ge1]
    have hll_le_N : Real.log (Real.log R) + 1 ≤ 2 * (windowCount d q R : ℝ) := by
      have h1 : Real.log (Real.log R) ≤ Real.log R := Real.log_le_self hT_pos.le
      have h3 : 1 ≤ (windowCount d q R : ℝ) := by
        linarith [Real.add_one_le_exp (2000 : ℝ)]
      linarith
    calc -(∑' p : Nat.Primes, if y < (p : ℝ) then
            Real.log (1 - (patternModCount d r shFinset p : ℝ) / ((p : ℕ) : ℝ) ^ (d * r)) else 0)
        ≤ C_sh * ((d : ℝ) * Real.log (Real.log R) + (d : ℝ)) := hshell_sum_bd
      _ = C_sh * (d : ℝ) * (Real.log (Real.log R) + 1) := by ring
      _ ≤ C_sh * ((d * r : ℕ) : ℝ) * (2 * (windowCount d q R : ℝ)) := by gcongr
      _ = 2 * C_sh * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by ring
  have hI_bd : (d : ℝ) * Real.log (2 * (L : ℝ) - 1) ≤
      2 * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
    have h2L1_le : 2 * (L : ℝ) - 1 ≤ 3 * R := by linarith [hL_rpow]
    have hR3 : 3 ≤ R := by linarith [Real.add_one_le_exp (2000 : ℝ)]
    have h3R_le : 3 * R ≤ R ^ 2 := by nlinarith only [hR3]
    have hlog_le : Real.log (2 * (L : ℝ) - 1) ≤ 2 * Real.log R := by
      calc Real.log (2 * (L : ℝ) - 1) ≤ Real.log (R ^ 2) :=
            Real.log_le_log (by linarith [hR3]) (h2L1_le.trans h3R_le)
        _ = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
    calc (d : ℝ) * Real.log (2 * (L : ℝ) - 1)
        ≤ (d : ℝ) * (2 * Real.log R) := mul_le_mul_of_nonneg_left hlog_le hd_pos.le
      _ = 2 * ((d : ℝ) * Real.log R) := by ring
      _ ≤ 2 * (((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ)) := by gcongr
      _ = 2 * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by ring
  have hrep_upper : -Real.log (repDensity d r q R) ≤
      Phi ((d * r : ℕ) : ℝ) (K0Const d r q R) +
        C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ) := by
    have hC5_ge : (12 * C_u + A₁ + 1 / 4 + 2 * C_sh + 2) *
        (((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ)) ≤
        C₅ * (((d * r : ℕ) : ℝ) * (windowCount d q R : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hs_pos hN_pos).le
    have hstab_le := (abs_le.mp hstab_Ky).1
    linarith
  have hle1 : -Real.log (deepDensity d r q R) ≤ -Real.log (deepRepDensity d r q R) :=
    neg_le_neg (Real.log_le_log hdeepRep_pos (deepRepDensity_le_deepDensity_of_lt hdr))
  have hle2 : -Real.log (deepRepDensity d r q R) ≤ -Real.log (repDensity d r q R) :=
    neg_le_neg (Real.log_le_log hrep_pos (repDensity_le_deepRepDensity_of_lt hdr hq hR_pos.le))
  refine ⟨hrep_pos, hdeepRep_pos, hdeep_pos,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Integer-radius statement of Theorem 7.1 (`thm:dimension`, `eq:uniform-asymptotic`). -/
theorem exists_dimension_uniform_asymptotic_nat {r : ℕ} (hr : 1 ≤ r) :
    ∃ R₅ : ℕ, 2 ≤ R₅ ∧ ∃ C₅ > 0,
      ∀ {d R : ℕ} {q : ℝ≥0∞},
        1 ≤ d → 1 < d * r → R₅ ≤ R → (d : ℝ) ≤ c8Const r * (Real.log (R : ℝ)) ^ r → 1 ≤ q →
        |(-Real.log (repDensity d r q (R : ℝ))) - Phi ((d * r : ℕ) : ℝ) (K0Const d r q (R : ℝ))| ≤
          C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q (R : ℝ) : ℝ) ∧
        |(-Real.log (deepRepDensity d r q (R : ℝ))) -
            Phi ((d * r : ℕ) : ℝ) (K0Const d r q (R : ℝ))| ≤
          C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q (R : ℝ) : ℝ) ∧
        |(-Real.log (deepDensity d r q (R : ℝ))) -
            Phi ((d * r : ℕ) : ℝ) (K0Const d r q (R : ℝ))| ≤
          C₅ * ((d * r : ℕ) : ℝ) * (windowCount d q (R : ℝ) : ℝ) := by
  obtain ⟨R₅, hR₅_ge2, C₅, hC₅_pos, hthm⟩ := exists_dimension_uniform_asymptotic hr
  refine ⟨max 2 ⌈R₅⌉₊, le_max_left _ _, C₅, hC₅_pos, fun {d R q} hd hdr hR hdR hq ↦ ?_⟩
  have hR_real : R₅ ≤ (R : ℝ) :=
    (Nat.le_ceil R₅).trans (Nat.cast_le.mpr ((le_max_right 2 ⌈R₅⌉₊).trans hR))
  obtain ⟨_, _, _, h1, h2, h3⟩ := hthm hd hdr hR_real hdR hq
  exact ⟨h1, h2, h3⟩

/-- Sequence consequence of Theorem 7.1 (`thm:dimension`): along every sequence of integers
$R_n \to \infty$ with $d_n = o((\log R_n)^r)$, $d_n r > 1$, and arbitrary $1 \le q_n \le \infty$,
the uniform asymptotic holds eventually with a constant depending only on $r$. -/
theorem dimension_uniform_asymptotic_along_seq {r : ℕ} (hr : 1 ≤ r)
    {d R : ℕ → ℕ} {q : ℕ → ℝ≥0∞}
    (hR : Tendsto R atTop atTop)
    (hd_o : (fun n ↦ (d n : ℝ)) =o[atTop] (fun n ↦ (Real.log (R n : ℝ)) ^ r))
    (hd_pos : ∀ᶠ n in atTop, 1 ≤ d n)
    (hdr : ∀ᶠ n in atTop, 1 < d n * r)
    (hq : ∀ᶠ n in atTop, 1 ≤ q n) :
    ∃ C₅ > 0, ∀ᶠ n in atTop,
      |(-Real.log (repDensity (d n) r (q n) (R n : ℝ))) -
          Phi (((d n * r : ℕ) : ℝ)) (K0Const (d n) r (q n) (R n : ℝ))| ≤
        C₅ * ((d n * r : ℕ) : ℝ) * (windowCount (d n) (q n) (R n : ℝ) : ℝ) ∧
      |(-Real.log (deepRepDensity (d n) r (q n) (R n : ℝ))) -
          Phi (((d n * r : ℕ) : ℝ)) (K0Const (d n) r (q n) (R n : ℝ))| ≤
        C₅ * ((d n * r : ℕ) : ℝ) * (windowCount (d n) (q n) (R n : ℝ) : ℝ) ∧
      |(-Real.log (deepDensity (d n) r (q n) (R n : ℝ))) -
          Phi (((d n * r : ℕ) : ℝ)) (K0Const (d n) r (q n) (R n : ℝ))| ≤
        C₅ * ((d n * r : ℕ) : ℝ) * (windowCount (d n) (q n) (R n : ℝ) : ℝ) := by
  obtain ⟨R₅, hR₅_ge2, C₅, hC₅_pos, hthm⟩ := exists_dimension_uniform_asymptotic_nat hr
  refine ⟨C₅, hC₅_pos, ?_⟩
  have hev_R : ∀ᶠ n in atTop, R₅ ≤ R n := hR.eventually_ge_atTop R₅
  have hev_d : ∀ᶠ n in atTop, (d n : ℝ) ≤ c8Const r * (Real.log (R n : ℝ)) ^ r := by
    filter_upwards [hd_o.bound (c8Const_pos hr), hev_R] with n hn hRn
    have hR2 : (2 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast (hR₅_ge2.trans hRn)
    have hlog_nn : 0 ≤ Real.log (R n : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hlog_nn r)] at hn
    exact hn
  filter_upwards [hd_pos, hdr, hev_R, hev_d, hq] with n hdn hdrn hRn hdn_le hqn
  exact hthm hdn hdrn hRn hdn_le hqn

end MainDimensionTheorem

end Papers.arxiv_2609_25457

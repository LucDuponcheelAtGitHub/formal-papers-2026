module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02843.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formal Counterexamples to Source Slippages in `arXiv:2606.02843v1`

Formalizes counterexamples to source discrepancies and degenerate boundary cases in `toarxiv.tex`,
with sharp repairs, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_02843.strictMonotoneEnvelope`,
  `Papers.arxiv_2606_02843.problem1_2_strictMonotoneEnvelope_counterexample`: strict envelope
  $\inf_{m > n} k(m)$ and Remark 1.3 (in Problem 1.2) counterexample (repaired by
  `isNoKPlusOneInLine_monotoneEnvelope_iff`).
- `Papers.arxiv_2606_02843.claim2_5_zero_numerator_counterexample`: refutation of Claim 2.5 at
  $p = 0$, showing `1 ≤ p` is necessary for density $1$ (paired with `exists_rational_linear_set`).
- `Papers.arxiv_2606_02843.tendsto_literalRatio_atTop_of_pointSetDensity_eq_one`,
  `Papers.arxiv_2606_02843.liminf_literalRatio_eq_top_of_pointSetDensity_eq_one`: divergence to
  $+\infty$ of the literal ratio in Eq. (2.1) (Claim 2.6) under
  `pointSetDensity S (fun n ↦ c * n) = 1`.
- `Papers.arxiv_2606_02843.base10Truncation`,
  `Papers.arxiv_2606_02843.base10Truncation_stagnation_counterexample`,
  `Papers.arxiv_2606_02843.base10Truncation_zero_counterexample`: refutations of $c_k > c_{k-1}$
  and $c_1 > 0$ for raw base-$10$ truncations (repaired in `IrrationalLinear.lean`).

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Remark 1.3 (in Problem 1.2, lines 219–222): `strictMonotoneEnvelope`,
    `problem1_2_strictMonotoneEnvelope_counterexample`.
  - Claim 2.5 (lines 346–351): `claim2_5_zero_numerator_counterexample`.
  - Claim 2.6, Eq. (2.1) (line 362):
    `tendsto_literalRatio_atTop_of_pointSetDensity_eq_one`,
    `liminf_literalRatio_eq_top_of_pointSetDensity_eq_one`.
  - Claim 2.6 Proof Step (lines 368, 438–448): `base10Truncation`,
    `base10Truncation_stagnation_counterexample`, `base10Truncation_zero_counterexample`.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Set

/-! ### 1. Remark 1.3 (in Problem 1.2): Strict Monotone Envelope $\inf_{m > n} k(m)$ -/

/-- Non-strict `sInf`-over-`Set.Ioi` envelope $k'(n) := \inf_{m > n} k(m)$. -/
@[nolint defsWithUnderscore]
noncomputable def strictMonotoneEnvelope (k : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (k '' Set.Ioi n)

lemma strictMonotoneEnvelope_def (k : ℕ → ℝ) (n : ℕ) :
    strictMonotoneEnvelope k n = sInf (k '' Set.Ioi n) := by
  rfl

/-- Non-monotone counterexample limiter $k(2) = 1$ and $k(n) = 2$ for $n \ne 2$. -/
@[nolint defsWithUnderscore]
def strictEnvelopeCounterexampleLimiter (n : ℕ) : ℝ :=
  if n = 2 then 1 else 2

@[simp, grind =]
lemma strictEnvelopeCounterexampleLimiter_apply (n : ℕ) :
    strictEnvelopeCounterexampleLimiter n = if n = 2 then 1 else 2 := by
  rfl

/-- Two-point diagonal counterexample configuration $S = \{(1, 1), (2, 2)\}$. -/
@[nolint defsWithUnderscore]
def strictEnvelopeCounterexampleSet : Set (ℤ × ℤ) :=
  {(1, 1), (2, 2)}

@[simp, grind =]
lemma mem_strictEnvelopeCounterexampleSet {p : ℤ × ℤ} :
    p ∈ strictEnvelopeCounterexampleSet ↔ p = (1, 1) ∨ p = (2, 2) := by
  rfl

/-- Every value of `strictEnvelopeCounterexampleLimiter` is at least $1$. -/
theorem strictEnvelopeCounterexampleLimiter_ge_one (n : ℕ) :
    (1 : ℝ) ≤ strictEnvelopeCounterexampleLimiter n := by
  rw [strictEnvelopeCounterexampleLimiter_apply]; split_ifs <;> norm_num

/-- `strictEnvelopeCounterexampleLimiter` is not monotonically increasing on $\mathbb{N}^+$,
since $k(1) = 2 > 1 = k(2)$. -/
theorem not_monotoneOnPosNat_strictEnvelopeCounterexampleLimiter :
    ¬ MonotoneOnPosNat strictEnvelopeCounterexampleLimiter := by
  intro hmono
  have hle := (monotoneOnPosNat_iff.mp hmono) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
  simp only [strictEnvelopeCounterexampleLimiter_apply] at hle
  norm_num at hle

/-- Exact values of `strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter`: $1$ for
$n \le 1$ and $2$ for $n \ge 2$. -/
theorem strictMonotoneEnvelope_counterexample_eq (n : ℕ) :
    strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter n =
      if n ≤ 1 then 1 else 2 := by
  rw [strictMonotoneEnvelope_def]
  by_cases hn : n ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hbdd : BddBelow (strictEnvelopeCounterexampleLimiter '' Set.Ioi n) :=
      ⟨1, by rintro _ ⟨m, _, rfl⟩; exact strictEnvelopeCounterexampleLimiter_ge_one m⟩
    have hmem : (1 : ℝ) ∈ strictEnvelopeCounterexampleLimiter '' Set.Ioi n :=
      ⟨2, by simp only [Set.mem_Ioi]; omega, by simp⟩
    exact le_antisymm (csInf_le hbdd hmem)
      (le_csInf ⟨1, hmem⟩ fun _ ⟨m, _, hm⟩ ↦ hm ▸ strictEnvelopeCounterexampleLimiter_ge_one m)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have himg : strictEnvelopeCounterexampleLimiter '' Set.Ioi n = {(2 : ℝ)} := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, _, rfl⟩
        rw [strictEnvelopeCounterexampleLimiter_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
      · rintro rfl
        exact ⟨n + 1, by omega, by
          rw [strictEnvelopeCounterexampleLimiter_apply, ite_eq_right_iff.mpr fun h ↦ by omega]⟩
    rw [himg, csInf_singleton]

/-- For every $n \ge 2$, `strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter n = 2`. -/
theorem strictMonotoneEnvelope_counterexample_ge_two {n : ℕ} (hn : 2 ≤ n) :
    strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter n = 2 := by
  rw [strictMonotoneEnvelope_counterexample_eq, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- The counterexample set $\{(1, 1), (2, 2)\}$ lies in $\mathbb{N}^+ \times \mathbb{N}^+$. -/
theorem isPositiveQuadrant_strictEnvelopeCounterexampleSet :
    IsPositiveQuadrant strictEnvelopeCounterexampleSet := by
  rw [isPositiveQuadrant_iff]
  intro p hp
  rw [mem_strictEnvelopeCounterexampleSet] at hp
  rcases hp with rfl | rfl <;> omega

/-- The configuration $\{(1, 1), (2, 2)\}$ is valid for `strictMonotoneEnvelope k`. -/
theorem isNoKPlusOneInLine_strictEnvelopeCounterexample :
    IsNoKPlusOneInLine strictEnvelopeCounterexampleSet
      (strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter) := by
  rw [isNoKPlusOneInLine_iff]
  intro n hn ℓ _hℓ
  rw [strictMonotoneEnvelope_counterexample_eq]
  by_cases hn1 : n = 1
  · subst hn1; rw [ite_eq_left_iff.mpr fun h ↦ by omega]
    have hle : lineGridCount strictEnvelopeCounterexampleSet ℓ 1 ≤
        gridCount strictEnvelopeCounterexampleSet 1 := by
      rw [lineGridCount_def, gridCount_def]
      exact Set.ncard_le_ncard (fun _ hp ↦ hp.1)
        ((finite_gridSquareSet 1).subset Set.inter_subset_right)
    exact_mod_cast hle.trans (by simpa using gridCount_le_sq strictEnvelopeCounterexampleSet 1)
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    have hfin : strictEnvelopeCounterexampleSet.Finite :=
      Set.Finite.insert (1, 1) (Set.finite_singleton (2, 2))
    have hcard : strictEnvelopeCounterexampleSet.ncard = 2 := by
      rw [strictEnvelopeCounterexampleSet, Set.ncard_pair (by decide)]
    have hle : lineGridCount strictEnvelopeCounterexampleSet ℓ n ≤ 2 := by
      rw [lineGridCount_def, ← hcard]
      exact Set.ncard_le_ncard (fun _ hp ↦ hp.1.1) hfin
    exact_mod_cast hle

/-- $\{(1, 1), (2, 2)\}$ fails `IsNoKPlusOneInLine` for $k$ at $n = 2$ on $y = x$. -/
theorem not_isNoKPlusOneInLine_strictEnvelopeCounterexample :
    ¬ IsNoKPlusOneInLine strictEnvelopeCounterexampleSet
      strictEnvelopeCounterexampleLimiter := by
  intro hvalid
  have hbound := (isNoKPlusOneInLine_iff.mp hvalid) 2 (by omega) (slopeInterceptLine 1 0)
    (isPlaneLine_slopeInterceptLine 1 0)
  have hsub : {(1, 1), (2, 2)} ⊆ {p ∈ strictEnvelopeCounterexampleSet ∩ gridSquareSet 2 |
      toRealPlane p ∈ slopeInterceptLine 1 0} := by
    rintro p (rfl | rfl) <;>
      exact ⟨⟨by simp, by simp [mem_gridSquareSet]⟩, by simp [mem_slopeInterceptLine]⟩
  have hle_ncard : ({(1, 1), (2, 2)} : Set (ℤ × ℤ)).ncard ≤
      lineGridCount strictEnvelopeCounterexampleSet (slopeInterceptLine 1 0) 2 := by
    rw [lineGridCount_def]
    exact Set.ncard_le_ncard hsub ((finite_gridSquareSet 2).subset (fun _ hp ↦ hp.1.2))
  rw [Set.ncard_pair (by decide)] at hle_ncard
  have hk2 : strictEnvelopeCounterexampleLimiter 2 = 1 := by simp
  have hle_real : (2 : ℝ) ≤ (lineGridCount strictEnvelopeCounterexampleSet
      (slopeInterceptLine 1 0) 2 : ℝ) := by exact_mod_cast hle_ncard
  linarith

/-- Non-strict `monotoneEnvelope` ($\inf_{m \ge n} k(m)$) preserves invalidity of the
counterexample, illustrating `isNoKPlusOneInLine_monotoneEnvelope_iff` from `Defs.lean`. -/
theorem not_isNoKPlusOneInLine_monotoneEnvelope_counterexample :
    ¬ IsNoKPlusOneInLine strictEnvelopeCounterexampleSet
      (monotoneEnvelope strictEnvelopeCounterexampleLimiter) := by
  have hbdd : ∀ n : ℕ, BddBelow (strictEnvelopeCounterexampleLimiter '' Set.Ici n) :=
    fun n ↦ ⟨1, by rintro _ ⟨m, _, rfl⟩; exact strictEnvelopeCounterexampleLimiter_ge_one m⟩
  rw [isNoKPlusOneInLine_monotoneEnvelope_iff hbdd]
  exact not_isNoKPlusOneInLine_strictEnvelopeCounterexample

/-- Strict-index envelope counterexample: `k` is non-monotonic on $\mathbb{N}^+$ with
$k(n) \ge 1$, `strictMonotoneEnvelope k n = 2` for $n \ge 2$, $S \subseteq \mathbb{N}^+ \times
\mathbb{N}^+$ satisfies `IsNoKPlusOneInLine S (strictMonotoneEnvelope k)`, yet
`¬ IsNoKPlusOneInLine S k`. -/
theorem problem1_2_strictMonotoneEnvelope_counterexample :
    ¬ MonotoneOnPosNat strictEnvelopeCounterexampleLimiter ∧
      (∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ strictEnvelopeCounterexampleLimiter n) ∧
      (∀ n : ℕ, 2 ≤ n → strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter n = 2) ∧
      IsPositiveQuadrant strictEnvelopeCounterexampleSet ∧
      IsNoKPlusOneInLine strictEnvelopeCounterexampleSet
        (strictMonotoneEnvelope strictEnvelopeCounterexampleLimiter) ∧
      ¬ IsNoKPlusOneInLine strictEnvelopeCounterexampleSet
        strictEnvelopeCounterexampleLimiter :=
  ⟨not_monotoneOnPosNat_strictEnvelopeCounterexampleLimiter,
    fun n _ ↦ strictEnvelopeCounterexampleLimiter_ge_one n,
    fun _ hn ↦ strictMonotoneEnvelope_counterexample_ge_two hn,
    isPositiveQuadrant_strictEnvelopeCounterexampleSet,
    isNoKPlusOneInLine_strictEnvelopeCounterexample,
    not_isNoKPlusOneInLine_strictEnvelopeCounterexample⟩

/-! ### 2. Claim 2.6, Eq. (2.1): Missing $n$ Factor in Denominator -/

/-- Whenever $c > 0$ and `pointSetDensity S (fun n ↦ c * n) = 1`, the ratio
$|S \cap [1, n]^2| / (c \cdot n)$ (omitting a factor of $n$ from the denominator) diverges to
$+\infty$. -/
theorem tendsto_literalRatio_atTop_of_pointSetDensity_eq_one
    {S : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hdens : pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) = 1) :
    Filter.Tendsto (fun n : ℕ ↦ (gridCount S n : ℝ) / (c * (n : ℝ)))
      Filter.atTop Filter.atTop := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤ (gridCount S n : ℝ) / ((c * (n : ℝ)) * (n : ℝ)) :=
    (coe_le_pointSetDensity_iff.mp (by rw [hdens]; rfl)) (1 / 2) (by norm_num)
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B)
  filter_upwards [hev, Filter.eventually_ge_atTop (max N 1)] with n hratio hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
  have hmul : (1 / 2 : ℝ) * (n : ℝ) ≤
      ((gridCount S n : ℝ) / ((c * (n : ℝ)) * (n : ℝ))) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hratio hn_pos.le
  have hrew : ((gridCount S n : ℝ) / ((c * (n : ℝ)) * (n : ℝ))) * (n : ℝ) =
      (gridCount S n : ℝ) / (c * (n : ℝ)) := by field_simp [hc.ne', hn_pos.ne']
  linarith

/-- Consequently, the $\mathrm{EReal}$-valued $\liminf$ of $|S \cap [1, n]^2| / (c \cdot n)$
equals $\top$, hence is not $1$. -/
theorem liminf_literalRatio_eq_top_of_pointSetDensity_eq_one
    {S : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hdens : pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) = 1) :
    Filter.liminf (fun n : ℕ ↦ (((gridCount S n : ℝ) / (c * (n : ℝ)) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
  have htend := tendsto_literalRatio_atTop_of_pointSetDensity_eq_one hc hdens
  refine eq_top_iff.mpr ?_; rw [le_liminf_iff]; intro y hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hy (lt_irrefl _)
  | coe r =>
    filter_upwards [(Filter.tendsto_atTop.mp htend) (r + 1)] with n hn
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- In particular, when `pointSetDensity S (fun n ↦ c * n) = 1` with $c > 0$, the ratio
$|S \cap [1, n]^2| / (c \cdot n)$ cannot have $\liminf$ equal to $1$. -/
theorem liminf_literalRatio_ne_one_of_pointSetDensity_eq_one
    {S : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hdens : pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) = 1) :
    Filter.liminf (fun n : ℕ ↦ (((gridCount S n : ℝ) / (c * (n : ℝ)) : ℝ) : EReal))
      Filter.atTop ≠ (1 : EReal) := by
  rw [liminf_literalRatio_eq_top_of_pointSetDensity_eq_one hc hdens]
  exact EReal.top_ne_coe 1

/-! ### 3. Claim 2.6 Proof Step: Raw Base-10 Truncations -/

/-- Raw truncation of $c \in \mathbb{R}$ after $k$ fractional base-$10$ digits:
$c_k := \lfloor 10^k c \rfloor / 10^k$. -/
@[nolint defsWithUnderscore]
noncomputable def base10Truncation (c : ℝ) (k : ℕ) : ℝ :=
  (⌊(10 : ℝ) ^ k * c⌋₊ : ℝ) / (10 : ℝ) ^ k

lemma base10Truncation_def (c : ℝ) (k : ℕ) :
    base10Truncation c k = (⌊(10 : ℝ) ^ k * c⌋₊ : ℝ) / (10 : ℝ) ^ k := by
  rfl

private lemma sqrt_two_bounds : 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨Real.sqrt_pos.mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Stagnation counterexample for raw base-$10$ truncations: for
$c = 3 / 10 + \sqrt{2} / 10^5 \in (0, 1)$, $c$ is irrational with $c_1 = c_2 = 3 / 10$, refuting
strict monotonicity $c_1 < c_2$. -/
theorem base10Truncation_stagnation_counterexample :
    0 < (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) ∧
      (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) < 1 ∧
      Irrational (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) ∧
      base10Truncation (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) 1 = 3 / 10 ∧
      base10Truncation (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) 2 = 3 / 10 ∧
      ¬ base10Truncation (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) 1 <
        base10Truncation (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) 2 := by
  obtain ⟨hsq_pos, hsq_lt⟩ := sqrt_two_bounds
  have hirr : Irrational (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) := by
    have hdiv : Irrational (Real.sqrt 2 / ((10 ^ 5 : ℚ) : ℝ)) :=
      irrational_sqrt_two.div_ratCast (by norm_num)
    simpa using Irrational.ratCast_add (3 / 10 : ℚ) hdiv
  have h1 : base10Truncation (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) 1 = 3 / 10 := by
    rw [base10Truncation_def]
    have hfl : ⌊(10 : ℝ) ^ 1 * (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by positivity)]; norm_num; constructor <;> linarith
    rw [hfl]; norm_num
  have h2 : base10Truncation (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ) 2 = 3 / 10 := by
    rw [base10Truncation_def]
    have hfl : ⌊(10 : ℝ) ^ 2 * (3 / 10 + Real.sqrt 2 / 10 ^ 5 : ℝ)⌋₊ = 30 := by
      rw [Nat.floor_eq_iff (by positivity)]; norm_num; constructor <;> linarith
    rw [hfl]; norm_num
  refine ⟨by positivity, by linarith, hirr, h1, h2, ?_⟩
  rw [h1, h2]; exact lt_irrefl _

/-- Zero-prefix counterexample for raw base-$10$ truncations: for
$c = \sqrt{2} / 100 \in (0, 1)$, $c$ is irrational with $c_1 = 0$, refuting positivity
$0 < c_1$. -/
theorem base10Truncation_zero_counterexample :
    0 < (Real.sqrt 2 / 100 : ℝ) ∧
      (Real.sqrt 2 / 100 : ℝ) < 1 ∧
      Irrational (Real.sqrt 2 / 100 : ℝ) ∧
      base10Truncation (Real.sqrt 2 / 100 : ℝ) 1 = 0 ∧
      ¬ 0 < base10Truncation (Real.sqrt 2 / 100 : ℝ) 1 := by
  obtain ⟨hsq_pos, hsq_lt⟩ := sqrt_two_bounds
  have hirr : Irrational (Real.sqrt 2 / 100 : ℝ) := by
    simpa using (irrational_sqrt_two.div_ratCast (by norm_num : (100 : ℚ) ≠ 0))
  have h1 : base10Truncation (Real.sqrt 2 / 100 : ℝ) 1 = 0 := by
    rw [base10Truncation_def]
    have hfl : ⌊(10 : ℝ) ^ 1 * (Real.sqrt 2 / 100 : ℝ)⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]; linarith
    rw [hfl]; norm_num
  refine ⟨by positivity, by linarith, hirr, h1, ?_⟩
  rw [h1]; exact lt_irrefl _

/-! ### 4. Claim 2.5: Degenerate $p = 0$ Case in Density Denominator -/

/-- When $p = 0$ (and $q \ge 1$, so $p / q < 1$), the denominator $(p n / q) \cdot n$ in Claim 2.5
vanishes, so under Lean's totalized division `pointSetDensity` equals $0 \ne 1$ for every set
$S \subseteq \mathbb{Z}^2$; thus $1 \le p$ is necessary in `exists_rational_linear_set`. -/
theorem claim2_5_zero_numerator_counterexample (S : Set (ℤ × ℤ)) (q : ℕ) :
    pointSetDensity S (fun n : ℕ ↦ ((0 : ℕ) : ℝ) * (n : ℝ) / (q : ℝ)) = 0 ∧
      pointSetDensity S (fun n : ℕ ↦ ((0 : ℕ) : ℝ) * (n : ℝ) / (q : ℝ)) ≠ 1 := by
  have h0 : pointSetDensity S (fun n : ℕ ↦ ((0 : ℕ) : ℝ) * (n : ℝ) / (q : ℝ)) = 0 := by
    rw [pointSetDensity_def]
    simp
  exact ⟨h0, by rw [h0]; exact zero_ne_one⟩

end Papers.arxiv_2606_02843

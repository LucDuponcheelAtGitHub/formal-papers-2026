module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Root-Test Critical Amplitude and Shanks Acceleration (`app.nth-root-test`)

Formalization of the `n`-th root test and Shanks sequence acceleration (Appendix K, Section 4.2,
and Figures 18, 20, 28, 29) of Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović
(`arXiv:2602.09137v3`), under standard Lean axioms. For second- and fourth-order `(0, 0)` mean-flow
forcing averaging (`app.mean-higher-order`, `\label{eq.o4mean}`), see `SpatialBoxAverage.lean` and
`MeanFlowForcing.lean`.

## Main declarations

* Root-test & Shanks acceleration: `tendsto_nthRoot_abs_mul`, `tendsto_nthRoot_smul`,
  `nthRoot_lt_one_of_abs_lt`, `one_lt_nthRoot_of_lt_abs`, `shanksTransform`,
  `shanksTransform_geometric`, `shanksTransform_eq_aitken`, `shanksTransform_critical_witness`.

## Source correspondence

* Section 4.2 and Appendix K (`\label{app.nth-root-test}`, `\label{eq.nthroot}`) of
  `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Real Topology

/-! ### Section 1: `n`-th Root Test and Shanks Sequence Acceleration -/

section RootTestAndShanks

/-- Root-test limit scaling: if `‖u n‖ ^ (1 / n) → L`, then
`(|ε| ^ n * ‖u n‖) ^ (1 / n) → |ε| * L`. -/
theorem tendsto_nthRoot_abs_mul {E : Type*} [NormedAddCommGroup E] (ε : ℝ)
    {u : ℕ → E} {L : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ ‖u n‖ ^ (1 / (n : ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ))) atTop (𝓝 (|ε| * L)) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      |ε| * ‖u n‖ ^ (1 / (n : ℝ)) = (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.mul_rpow (pow_nonneg (abs_nonneg ε) n) (norm_nonneg (u n)),
      ← Real.rpow_natCast |ε| n, ← Real.rpow_mul (abs_nonneg ε),
      mul_one_div_cancel hn_pos, Real.rpow_one]
  exact (tendsto_const_nhds.mul hu).congr' hev

/-- Normed root-test limit: if `‖u n‖ ^ (1 / n) → L`, then `‖ε ^ n • u n‖ ^ (1 / n) → |ε| * L`.
-/
theorem tendsto_nthRoot_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ)
    {u : ℕ → E} {L : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ ‖u n‖ ^ (1 / (n : ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ‖ε ^ n • u n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (|ε| * L)) := by
  have h := tendsto_nthRoot_abs_mul ε hu
  refine h.congr (fun n ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_pow]

/-- Sub-critical root-test convergence below `ε_cr := 1 / L`: when `|ε| < 1 / L`, the root-test
limit is strictly below `1`, the tail root sequence is strictly below `1`, and `∑ ‖εⁿ uₙ‖`
converges. -/
theorem nthRoot_lt_one_of_abs_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε L : ℝ} (hL : 0 < L) {u : ℕ → E}
    (hu : Tendsto (fun n : ℕ ↦ ‖u n‖ ^ (1 / (n : ℝ))) atTop (𝓝 L))
    (hε : |ε| < 1 / L) :
    Tendsto (fun n : ℕ ↦ (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ))) atTop (𝓝 (|ε| * L)) ∧
      |ε| * L < 1 ∧
      (∀ᶠ n in atTop, (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ)) < 1) ∧
      Summable (fun n : ℕ ↦ ‖ε ^ n • u n‖) := by
  have htend := tendsto_nthRoot_abs_mul ε hu
  have hmul_lt : |ε| * L < 1 := (lt_div_iff₀ hL).mp hε
  have hev_lt : ∀ᶠ n in atTop, (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds hmul_lt)
  refine ⟨htend, hmul_lt, hev_lt, ?_⟩
  let r : ℝ := (|ε| * L + 1) / 2
  have hr_nonneg : 0 ≤ r := by
    have h0 : 0 ≤ |ε| * L := mul_nonneg (abs_nonneg ε) hL.le
    dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hmul_lt_r : |ε| * L < r := by dsimp [r]; linarith
  have hev_r : ∀ᶠ n : ℕ in atTop,
      (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ)) < r ∧ 1 ≤ n :=
    (htend.eventually (gt_mem_nhds hmul_lt_r)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_r
  have hsum_tail : Summable (fun k : ℕ ↦ ‖ε ^ (k + N) • u (k + N)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hr_nonneg hr_lt))
    obtain ⟨hroot, hk1⟩ := hN (k + N) (Nat.le_add_left N k)
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg (pow_nonneg (abs_nonneg ε) _) (norm_nonneg _)) _)
      hroot.le (Nat.cast_nonneg (k + N))
    rw [← Real.rpow_mul (mul_nonneg (pow_nonneg (abs_nonneg ε) _) (norm_nonneg _)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
      Real.rpow_natCast] at hpow
    simpa [norm_smul, Real.norm_eq_abs, abs_pow] using hpow
  exact (summable_nat_add_iff N).mp hsum_tail

/-- Super-critical root-test divergence above `ε_cr := 1 / L`: when `1 / L < |ε|`, the root-test
limit exceeds `1`, the tail root sequence exceeds `1`, and `∑ εⁿ uₙ` diverges. -/
theorem one_lt_nthRoot_of_lt_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε L : ℝ} (hL : 0 < L) {u : ℕ → E}
    (hu : Tendsto (fun n : ℕ ↦ ‖u n‖ ^ (1 / (n : ℝ))) atTop (𝓝 L))
    (hε : 1 / L < |ε|) :
    Tendsto (fun n : ℕ ↦ (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ))) atTop (𝓝 (|ε| * L)) ∧
      1 < |ε| * L ∧
      (∀ᶠ n in atTop, 1 < (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ))) ∧
      ¬ Summable (fun n : ℕ ↦ ε ^ n • u n) := by
  have htend := tendsto_nthRoot_abs_mul ε hu
  have hmul_gt : 1 < |ε| * L := (div_lt_iff₀ hL).mp hε
  have hev_gt : ∀ᶠ n in atTop, 1 < (|ε| ^ n * ‖u n‖) ^ (1 / (n : ℝ)) :=
    htend.eventually (lt_mem_nhds hmul_gt)
  refine ⟨htend, hmul_gt, hev_gt, fun hsum ↦ ?_⟩
  have hzero : Tendsto (fun n : ℕ ↦ ‖ε ^ n • u n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hev_gt1 : ∀ᶠ n : ℕ in atTop, 1 < ‖ε ^ n • u n‖ := by
    filter_upwards [hev_gt, eventually_ge_atTop 1] with n hn _
    have hnorm_eq : ‖ε ^ n • u n‖ = |ε| ^ n * ‖u n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
    rw [hnorm_eq]
    by_contra hle
    push Not at hle
    have hr := Real.rpow_le_rpow (mul_nonneg (pow_nonneg (abs_nonneg ε) n) (norm_nonneg (u n)))
      hle (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [Real.one_rpow] at hr
    linarith
  have hlt1 : ∀ᶠ n : ℕ in atTop, ‖ε ^ n • u n‖ < 1 :=
    hzero.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, hn1, hn2⟩ := (hev_gt1.and hlt1).exists
  linarith

/-- Shanks sequence-acceleration transformation
`e₁(sₙ) = (s_{n+2} sₙ - s_{n+1}²) / (s_{n+2} - 2 s_{n+1} + sₙ)`. -/
def shanksTransform (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (s (n + 2) * s n - s (n + 1) ^ 2) / (s (n + 2) - 2 * s (n + 1) + s n)

/-- Evaluation formula for `shanksTransform`. -/
@[simp]
theorem shanksTransform_apply (s : ℕ → ℝ) (n : ℕ) :
    shanksTransform s n =
      (s (n + 2) * s n - s (n + 1) ^ 2) / (s (n + 2) - 2 * s (n + 1) + s n) := rfl

/-- Second forward difference `s_{n+2} - 2 s_{n+1} + sₙ` of a single-mode geometric sequence
`k ↦ L + A * r ^ k`. -/
theorem geometric_secondDiff_eq (L A r : ℝ) (n : ℕ) :
    let s : ℕ → ℝ := fun k ↦ L + A * r ^ k
    s (n + 2) - 2 * s (n + 1) + s n = A * r ^ n * (r - 1) ^ 2 := by
  dsimp only
  ring

/-- Nonvanishing of the second forward difference on a nontrivial geometric sequence (`A ≠ 0`,
`r ≠ 0`, `r ≠ 1`). -/
theorem geometric_secondDiff_ne_zero (L : ℝ) {A r : ℝ} (hA : A ≠ 0) (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) (n : ℕ) :
    let s : ℕ → ℝ := fun k ↦ L + A * r ^ k
    s (n + 2) - 2 * s (n + 1) + s n ≠ 0 := by
  dsimp only
  rw [geometric_secondDiff_eq L A r n]
  exact mul_ne_zero (mul_ne_zero hA (pow_ne_zero n hr0)) (pow_ne_zero 2 (sub_ne_zero.mpr hr1))

/-- Exactness of the Shanks transformation on every single-mode geometric sequence
`k ↦ L + A * r ^ k` (`A ≠ 0`, `r ≠ 0`, `r ≠ 1`) for all `n : ℕ`. -/
theorem shanksTransform_geometric (L : ℝ) {A r : ℝ} (hA : A ≠ 0) (hr0 : r ≠ 0)
    (hr1 : r ≠ 1) (n : ℕ) :
    shanksTransform (fun k ↦ L + A * r ^ k) n = L := by
  have hden := geometric_secondDiff_ne_zero L hA hr0 hr1 n
  dsimp only at hden
  rw [shanksTransform_apply, div_eq_iff hden]
  ring

/-- Algebraic equivalence between `shanksTransform` and Aitken's `Δ²` acceleration formula
whenever the second difference denominator is nonzero. -/
theorem shanksTransform_eq_aitken (s : ℕ → ℝ) {n : ℕ}
    (hden : s (n + 2) - 2 * s (n + 1) + s n ≠ 0) :
    shanksTransform s n =
      s (n + 2) - (s (n + 2) - s (n + 1)) ^ 2 / (s (n + 2) - 2 * s (n + 1) + s n) := by
  have hnum : s (n + 2) * s n - s (n + 1) ^ 2 =
      s (n + 2) * (s (n + 2) - 2 * s (n + 1) + s n) - (s (n + 2) - s (n + 1)) ^ 2 := by
    ring
  rw [shanksTransform_apply, hnum, sub_div, mul_div_cancel_right₀ _ hden]

/-- Non-vacuous witness evaluating the Shanks transformation on a geometric sequence converging
to the critical amplitude threshold `1.9e-5`. -/
theorem shanksTransform_critical_witness (n : ℕ) :
    shanksTransform (fun k : ℕ ↦ (1.9e-5 : ℝ) + (1 / 2 : ℝ) ^ k) n = 1.9e-5 := by
  have hr0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hr1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  simpa using shanksTransform_geometric (1.9e-5 : ℝ) one_ne_zero hr0 hr1 n

end RootTestAndShanks

end Papers.arxiv_2602_09137

end

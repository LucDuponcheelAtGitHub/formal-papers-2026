module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katelynn Huneycutt, Samantha
   Sandberg-Clark, Liz Vivas, "A Non-Autonomous Model for Parabolic Implosion",
   arXiv:2601.16311, https://arxiv.org/abs/2601.16311. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16311.RandomMartingaleBounds
public import Papers.arxiv_2601_16311.MobiusComposition
import Papers.arxiv_2601_16311.AdditiveChebyshev
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform

/-!
# Random Compositions and Almost-Sure Parabolic Implosion (`δ > 1 / 2`)

This module formalizes the repaired concentration proposition `\label{prop:randombigO}`
(`prop_randombigO_repaired`) and main random implosion theorem `\label{thm:random}`
(`thm_random_repaired`) in Section 7 of `arXiv:2601.16311v1` in the regime `δ > 1 / 2`.
Symmetric Rademacher counterexamples for `0 < δ ≤ 1 / 2` are established in
`Papers.arxiv_2601_16311.RandomCounterexamples`.

## Main declarations

* `iIndepFun_extend_zero`, `tendsto_nat_sq_mul_exp_neg_rpow`, `summable_real_exp_neg_mul_rpow`,
  `summable_exp_neg_mul_rpow`, `realPertQ_congr`, `measurable_realPertQ`,
  `polyQ_one_eq_realPertQ`, `polyR_one_eq_realPertR`: independence extension, stretched-exponential
  summability, measurability, and recurrence congruence helpers.
* `prop_randombigO_repaired`: concentration bound for `q_{N-1}, q_N, q_{N+1}, s_{N-2}, s_{N-1}`
  with error `O(N^(-(δ - 1/2)/2))` and failure probability `≤ exp(-c N^(δ - 1/2))` for `δ > 1/2`.
* `thm_random_repaired`: almost-sure convergence `q_N → 0`, `q_{N+1} → -1`, `r_N → -1`,
  `r_{N+1} → -1`, and compact uniform convergence `F_N → Id` on `ℂ` for `δ > 1/2`.

## Source correspondence

* `\label{prop:randombigO}`: repaired for `δ > 1 / 2` by `prop_randombigO_repaired`.
* `\label{thm:random}`: repaired for `δ > 1 / 2` by `thm_random_repaired`.

## Formalization Notes

* In `\label{prop:randombigO}`, choosing `λ_n = √(2n) N^(-(3/2 + δ/2))` yields a bound
  `O(N^(-δ/2))` rather than `O(N^(-(1+δ)/2))` and Azuma exponent `~ N^(δ - 1)` which does not
  decay when `0 < δ < 1`. In `\label{thm:random}` (`δ > 0`), the uncentered second-order term
  `-η_k^2 / N^(2+2δ)` drives `E[q_N] ~ -c N^(1 - 2δ)` on symmetric Rademacher perturbations with
  `0 < δ ≤ 1 / 2`, preventing both `q_N → 0` and `F_N → Id` a.s. Restricting to `δ > 1 / 2`
  with `λ_N = N^(-(3/4 + δ/2))` repairs both results with error `O(N^(-(δ - 1/2)/2))` and failure
  probability `≤ exp(-c N^(δ - 1/2))`.
-/

public section

namespace Papers.arxiv_2601_16311

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### Section 1: Helpers -/

/-- Extend an independent family indexed by `Set.Icc 1 M` to `ℕ` by `0` outside `Set.Icc 1 M`. -/
theorem iIndepFun_extend_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ) (η : ℕ → Ω → ℝ) (hη : iIndepFun (fun k : Set.Icc 1 M ↦ η k) μ) :
    iIndepFun (fun k ω ↦ if k ∈ Set.Icc 1 M then η k ω else 0) μ := by
  have : IsProbabilityMeasure μ := hη.isProbabilityMeasure
  let f : ℕ → Ω → ℝ := fun k ω ↦ if k ∈ Set.Icc 1 M then η k ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hbad : ∃ i ∈ S, i ∉ Set.Icc 1 M ∧ (0 : ℝ) ∉ sets i
  · obtain ⟨i, hiS, hi_not, h0_not⟩ := hbad
    have hpre : f i ⁻¹' sets i = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, f, hi_not, ↓reduceIte]
      exact h0_not
    have hinter : (⋂ k ∈ S, f k ⁻¹' sets k) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hmem : ω ∈ f i ⁻¹' sets i := (Set.mem_iInter₂.mp hω) i hiS
        rw [hpre] at hmem
        exact hmem
    rw [hinter, measure_empty]
    exact (Finset.prod_eq_zero hiS (by rw [hpre, measure_empty])).symm
  · push Not at hbad
    have hgood : ∀ i ∈ S, i ∉ Set.Icc 1 M → f i ⁻¹' sets i = Set.univ := fun i hiS hi_not ↦ by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, f, hi_not, ↓reduceIte]
      exact hbad i hiS hi_not
    let S' : Finset (Set.Icc 1 M) := S.subtype (· ∈ Set.Icc 1 M)
    have h_inter : (⋂ i ∈ S, f i ⁻¹' sets i) =
        ⋂ k ∈ S', (fun ω ↦ η k.1 ω) ⁻¹' sets k.1 := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_subtype]
      refine ⟨fun h k hkS ↦ ?_, fun h i hiS ↦ ?_⟩
      · have hk := h k.1 hkS
        simp only [f, k.2, ↓reduceIte] at hk
        exact hk
      · dsimp only [f]; split_ifs with hi
        · exact h ⟨i, hi⟩ hiS
        · exact hbad i hiS hi
    have h_prod : (∏ i ∈ S, μ (f i ⁻¹' sets i)) =
        ∏ k ∈ S', μ ((fun ω ↦ η k.1 ω) ⁻¹' sets k.1) := by
      have h1 : ∏ i ∈ S with i ∉ Set.Icc 1 M, μ (f i ⁻¹' sets i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          rw [Finset.mem_filter] at hi; rw [hgood i hi.1 hi.2, measure_univ]
      rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ Set.Icc 1 M)
        (fun i ↦ μ (f i ⁻¹' sets i)), h1, mul_one]
      symm
      refine Finset.prod_bij (fun (k : Set.Icc 1 M) _ ↦ k.1)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hk, k.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ by
          rw [Finset.mem_filter] at hi; exact ⟨⟨i, hi.2⟩, Finset.mem_subtype.mpr hi.1, rfl⟩)
        fun k _ ↦ by
          dsimp only [f]
          congr 1; ext ω; simp [k.2]
    rw [h_inter, h_prod]
    exact hη.measure_inter_preimage_eq_mul S' fun k hk ↦ hsets k.1 (Finset.mem_subtype.mp hk)

/-- Decay of `N ^ 2 * exp (-c * N ^ α) → 0` as `N → ∞` for `c > 0` and `α > 0`. -/
theorem tendsto_nat_sq_mul_exp_neg_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (2 : ℝ) * Real.exp (-c * (N : ℝ) ^ α)) atTop (𝓝 0) := by
  have hlim_x := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / α) c hc
  refine (hlim_x.comp ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  simp only [Function.comp_apply, ← Real.rpow_mul hN0, mul_div_cancel₀ _ hα.ne']

/-- Real summability of `exp (-c * N ^ α)` for `c > 0` and `α > 0`. -/
theorem summable_real_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable fun N : ℕ ↦ Real.exp (-c * (N : ℝ) ^ α) := by
  have hev : ∀ᶠ N : ℕ in atTop, Real.exp (-c * (N : ℝ) ^ α) ≤ ((N : ℝ) ^ (2 : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_order.mp (tendsto_nat_sq_mul_exp_neg_rpow hc hα)).2 1 zero_lt_one] with N hN hlt
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hNpos 2)]
    simpa [mul_comm] using hlt.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  rw [← _root_.summable_nat_add_iff N₀]
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun N ↦ hN₀ (N + N₀) (Nat.le_add_left N₀ N))
    ((_root_.summable_nat_add_iff N₀).mpr (Real.summable_nat_rpow_inv.mpr one_lt_two))

/-- Finiteness of `∑' N, ENNReal.ofReal (Real.exp (-c * N ^ α))` for `c > 0` and `α > 0`. -/
theorem summable_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    (∑' N : ℕ, ENNReal.ofReal (Real.exp (-c * (N : ℝ) ^ α))) < ⊤ :=
  (summable_real_exp_neg_mul_rpow hc hα).tsum_ofReal_lt_top

/-- Congruence for `realPertQ` up to `N + 1` when perturbations agree on `Finset.Icc 1 N`. -/
theorem realPertQ_congr (x : ℝ) {d₁ d₂ : ℕ → ℝ} {N : ℕ}
    (hd : ∀ j ∈ Finset.Icc 1 N, d₁ j = d₂ j) {k : ℕ} (hk : k ≤ N + 1) :
    realPertQ x d₁ k = realPertQ x d₂ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    simp only [realPertQ_add_two]
    rw [hd (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ih0 (by omega), ih1 (by omega)]

/-- Identify `polyQ (fun _ ↦ 1) (fun j ↦ (ε j : ℂ)) k` with `realPertQ` centered at
`2 * Real.cos θ`. -/
theorem polyQ_one_eq_realPertQ (θ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    polyQ (fun _ ↦ 1) (fun j ↦ (ε j : ℂ)) k =
      (realPertQ (2 * Real.cos θ) (fun j ↦ 2 - ε j ^ 2 - 2 * Real.cos θ) k : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp only [polyQ_add_two, realPertQ_add_two, ih0, ih1]; push_cast; ring

/-- Identify `polyR (fun _ ↦ 1) (fun j ↦ (ε j : ℂ)) k` with `realPertR` centered at
`2 * Real.cos θ`. -/
theorem polyR_one_eq_realPertR (θ : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    polyR (fun _ ↦ 1) (fun j ↦ (ε j : ℂ)) k =
      (realPertR (2 * Real.cos θ) (fun j ↦ 2 - ε j ^ 2 - 2 * Real.cos θ) k : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp only [polyR_add_two, realPertR_add_two, ih0, ih1]; push_cast; ring

/-! ### Section 2: Repaired `\label{prop:randombigO}` (`δ > 1 / 2`) -/

/-- Measurability of `ω ↦ realPertQ x (fun j ↦ d j ω) k` whenever each `d j` is measurable. -/
theorem measurable_realPertQ {Ω : Type*} {mΩ : MeasurableSpace Ω} (x : ℝ)
    (d : ℕ → Ω → ℝ) (hd : ∀ j, Measurable (d j)) (k : ℕ) :
    Measurable (fun ω ↦ realPertQ x (fun j ↦ d j ω) k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [realPertQ_zero] using measurable_const
  | one => simpa only [realPertQ_one] using measurable_const
  | more k ih0 ih1 =>
    simp_rw [realPertQ_add_two]
    exact ((measurable_const.add (hd (k + 1))).mul ih1).sub ih0

private lemma measurable_extend_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℕ) (η : ℕ → Ω → ℝ) (hη : ∀ k ∈ Set.Icc 1 M, Measurable (η k)) (k : ℕ) :
    Measurable (fun ω ↦ if k ∈ Set.Icc 1 M then η k ω else 0) := by
  by_cases hk : k ∈ Set.Icc 1 M
  · simpa only [hk, ↓reduceIte] using hη k hk
  · simpa only [hk, ↓reduceIte] using measurable_const

private lemma ae_all_finset_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Finset ℕ} {f : ℕ → Ω → ℝ} {B : ℝ} (hf : ∀ k ∈ s, ∀ᵐ ω ∂μ, |f k ω| ≤ B) :
    ∀ᵐ ω ∂μ, ∀ k ∈ s, |f k ω| ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hk ↦ by simp at hk
  | @insert a s _ ih =>
    filter_upwards [hf a (Finset.mem_insert_self a s),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)] with ω ha_ω hs_ω k hk
    rcases Finset.mem_insert.mp hk with rfl | hks <;> [exact ha_ω; exact hs_ω k hks]

private lemma measureReal_union5_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (A B C D E : Set Ω) :
    μ.real (A ∪ B ∪ C ∪ D ∪ E) ≤ μ.real A + μ.real B + μ.real C + μ.real D + μ.real E := by
  linarith [measureReal_union_le (A ∪ B ∪ C ∪ D) E (μ := μ),
    measureReal_union_le (A ∪ B ∪ C) D (μ := μ),
    measureReal_union_le (A ∪ B) C (μ := μ), measureReal_union_le A B (μ := μ)]

private lemma rpow_azuma_exp_le {N n : ℕ} {δ C : ℝ}
    (hN1 : 1 ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ N + 1) (hC : 0 < C) :
    -((N : ℝ) ^ (-(3 / 4 + δ / 2))) ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (C * n) ≤
      -(1 / (2 * C)) * (N : ℝ) ^ (δ - 1 / 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn_2N : (n : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : n ≤ 2 * N)
  have hnum : ((N : ℝ) ^ (-(3 / 4 + δ / 2))) ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) =
      (N : ℝ) * (N : ℝ) ^ (δ - 1 / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos,
      show -(3 / 4 + δ / 2) * ((2 : ℕ) : ℝ) + 2 * (1 + δ) = 1 + (δ - 1 / 2) by ring,
      Real.rpow_add hNpos, Real.rpow_one]
  rw [show -((N : ℝ) ^ (-(3 / 4 + δ / 2))) ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (C * n) =
      -(((N : ℝ) ^ (-(3 / 4 + δ / 2))) ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) / (C * n)) by ring,
    show -(1 / (2 * C)) * (N : ℝ) ^ (δ - 1 / 2) =
      -((1 / (2 * C)) * (N : ℝ) ^ (δ - 1 / 2)) by ring, neg_le_neg_iff, hnum]
  calc (1 / (2 * C)) * (N : ℝ) ^ (δ - 1 / 2)
      = ((N : ℝ) * (N : ℝ) ^ (δ - 1 / 2)) / (C * (2 * N)) := by
          field_simp [hC.ne', hNpos.ne']
    _ ≤ ((N : ℝ) * (N : ℝ) ^ (δ - 1 / 2)) / (C * n) := by gcongr

private lemma lam_div_sin_le {N : ℕ} (hN2 : 2 ≤ N) (δ : ℝ) :
    (N : ℝ) ^ (-(3 / 4 + δ / 2)) / Real.sin (Real.pi / N) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hexp : (N : ℝ) * (N : ℝ) ^ (-(3 / 4 + δ / 2)) = (N : ℝ) ^ (-(δ - 1 / 2) / 2) := by
    calc (N : ℝ) * (N : ℝ) ^ (-(3 / 4 + δ / 2))
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 / 4 + δ / 2)) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (-(δ - 1 / 2) / 2) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  calc (N : ℝ) ^ (-(3 / 4 + δ / 2)) / Real.sin (Real.pi / N)
      ≤ (N : ℝ) ^ (-(3 / 4 + δ / 2)) / ((2 : ℝ) / N) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (two_div_le_sin_pi_div hN2)
    _ = (1 / 2 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-(3 / 4 + δ / 2))) := by field_simp [hNpos.ne']
    _ = (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) := by rw [hexp]

private lemma ten_mul_exp_le_exp_half {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop,
      10 * Real.exp (-c * (N : ℝ) ^ α) ≤ Real.exp (-(c / 2) * (N : ℝ) ^ α) := by
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp ((c / 2) * (N : ℝ) ^ α)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (half_pos hc)).mpr
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop))
  filter_upwards [hexp.eventually_ge_atTop 10] with N h10
  have hsplit : Real.exp (-c * (N : ℝ) ^ α) =
      Real.exp (-(c / 2) * (N : ℝ) ^ α) * Real.exp (-(c / 2) * (N : ℝ) ^ α) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(c / 2) * (N : ℝ) ^ α) ≤ 1 / 10 := by
    rw [show -(c / 2) * (N : ℝ) ^ α = -((c / 2) * (N : ℝ) ^ α) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h10
  rw [hsplit]; nlinarith [Real.exp_pos (-(c / 2) * (N : ℝ) ^ α)]

private lemma prop_tail_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {N n : ℕ} (hN2 : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N + 1) {δ M' : ℝ} (hM' : 0 < M')
    {ζ : ℕ → Ω → ℝ} (h_indep : iIndepFun ζ μ) (h_meas : ∀ k, Measurable (ζ k))
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |ζ k ω| ≤ M') (h_mean : ∀ k, ∫ ω, ζ k ω ∂μ = 0)
    (h_apriori : ∀ k < n, ∀ᵐ ω ∂μ,
      |realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ ζ j ω / (N : ℝ) ^ (2 + δ)) k| ≤ N) :
    μ.real {ω | (N : ℝ) ^ (-(3 / 4 + δ / 2)) / Real.sin (Real.pi / N) ≤
        |realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ ζ j ω / (N : ℝ) ^ (2 + δ)) n -
          chebU (2 * Real.cos (Real.pi / N)) n|} ≤
      2 * Real.exp (-(1 / (4 * M' ^ 2)) * (N : ℝ) ^ (δ - 1 / 2)) := by
  have haz := measureReal_abs_realPertQ_sub_chebU_ge_le h_indep h_meas (fun k _ ↦ h_bdd k)
    (fun k _ ↦ h_mean k) h_apriori (sin_pi_div_pos hN2) hM' hn1 (by omega)
    (by positivity : 0 ≤ (N : ℝ) ^ (-(3 / 4 + δ / 2)))
  have hexp : Real.exp (-((N : ℝ) ^ (-(3 / 4 + δ / 2))) ^ 2 * (N : ℝ) ^ (2 * (1 + δ)) /
        (2 * M' ^ 2 * n)) ≤ Real.exp (-(1 / (4 * M' ^ 2)) * (N : ℝ) ^ (δ - 1 / 2)) := by
    rw [Real.exp_le_exp]
    simpa only [mul_assoc, show -(1 / (2 * (2 * M' ^ 2))) = -(1 / (4 * M' ^ 2)) by ring] using
      rpow_azuma_exp_le (by omega) hn1 hnN (by positivity : 0 < 2 * M' ^ 2)
  exact haz.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))

/-- Repaired `\label{prop:randombigO}` (`δ > 1 / 2`): for independent, bounded, mean-zero random
variables `ξ N k` (`1 ≤ k ≤ N`) and `d_k = ξ_k / N^(2 + δ)`, all five sequences `q_{N-1} - 1`,
`q_N`, `q_{N+1} + 1`, `s_{N-2} - 2 cos(π/N)`, and `s_{N-1} - 1` simultaneously satisfy
`|⋯| ≤ C N^(-(δ - 1/2)/2)` with probability at least `1 - exp (-c N^(δ - 1/2))`. -/
theorem prop_randombigO_repaired
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {δ M : ℝ} (hδ : 1 / 2 < δ) (hM0 : 0 ≤ M)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ_indep : ∀ N, iIndepFun (fun k : Set.Icc 1 N ↦ ξ N k) μ)
    (hξ_meas : ∀ N, ∀ k ∈ Set.Icc 1 N, Measurable (ξ N k))
    (hξ_bdd : ∀ N, ∀ k ∈ Set.Icc 1 N, ∀ᵐ ω ∂μ, |ξ N k ω| ≤ M)
    (hξ_mean : ∀ N, ∀ k ∈ Set.Icc 1 N, ∫ ω, ξ N k ω ∂μ = 0) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      let θ := Real.pi / N
      let q := fun k ω ↦ realPertQ (2 * Real.cos θ) (fun j ↦ ξ N j ω / (N : ℝ) ^ (2 + δ)) k
      let s := fun k ω ↦
        realPertQ (2 * Real.cos θ) (fun j ↦ ξ N (j + 1) ω / (N : ℝ) ^ (2 + δ)) k
      1 - Real.exp (-c * (N : ℝ) ^ (δ - 1 / 2)) ≤
        μ.real {ω |
          |q (N - 1) ω - 1| ≤ C * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
          |q N ω| ≤ C * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
          |q (N + 1) ω + 1| ≤ C * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
          |s (N - 2) ω - 2 * Real.cos θ| ≤ C * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
          |s (N - 1) ω - 1| ≤ C * (N : ℝ) ^ (-(δ - 1 / 2) / 2)} := by
  have : IsProbabilityMeasure μ := (hξ_indep 0).isProbabilityMeasure
  let M' : ℝ := M + 1
  have hM' : 0 < M' := by linarith
  let c0 : ℝ := 1 / (4 * M' ^ 2)
  have hc0 : 0 < c0 := by positivity
  refine ⟨c0 / 2, half_pos hc0, 1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    abs_realPertQ_le_N_of_rpow_bound (C := M') (δ := δ) (by linarith),
    ten_mul_exp_le_exp_half hc0 (sub_pos.mpr hδ)] with N hN3 h_qbound h_exp_le
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let θ : ℝ := Real.pi / N
  let lam : ℝ := (N : ℝ) ^ (-(3 / 4 + δ / 2))
  let ξ' : ℕ → Ω → ℝ := fun k ω ↦ if k ∈ Set.Icc 1 N then ξ N k ω else 0
  have hξ'_indep : iIndepFun ξ' μ := iIndepFun_extend_zero N (ξ N) (hξ_indep N)
  have hξ'_meas : ∀ k, Measurable (ξ' k) := measurable_extend_zero N (ξ N) (hξ_meas N)
  have hξ'_bdd : ∀ k, ∀ᵐ ω ∂μ, |ξ' k ω| ≤ M' := fun k ↦ by
    by_cases hk : k ∈ Set.Icc 1 N
    · exact (hξ_bdd N k hk).mono fun ω hω ↦ by
        simpa only [ξ', hk, ↓reduceIte] using hω.trans (by linarith)
    · exact Filter.Eventually.of_forall fun ω ↦ by
        simpa only [ξ', hk, ↓reduceIte, abs_zero] using hM'.le
  have hξ'_mean : ∀ k, ∫ ω, ξ' k ω ∂μ = 0 := fun k ↦ by
    by_cases hk : k ∈ Set.Icc 1 N
    · simpa only [ξ', hk, ↓reduceIte] using hξ_mean N k hk
    · simp only [ξ', hk, ↓reduceIte, integral_zero]
  let ξs : ℕ → Ω → ℝ := fun k ω ↦ ξ' (k + 1) ω
  have h_ap : ∀ (ζ : ℕ → Ω → ℝ), (∀ k, ∀ᵐ ω ∂μ, |ζ k ω| ≤ M') → ∀ k ≤ N + 1, ∀ᵐ ω ∂μ,
      |realPertQ (2 * Real.cos θ) (fun j ↦ ζ j ω / (N : ℝ) ^ (2 + δ)) k| ≤ N :=
    fun ζ hζ k hk ↦ (ae_all_finset_abs_le fun j _ ↦ hζ j).mono fun ω hω ↦
      h_qbound _ (fun j hj ↦ by
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
        exact div_le_div_of_nonneg_right (hω j hj) (by positivity)) k hk
  let q' : ℕ → Ω → ℝ := fun k ω ↦
    realPertQ (2 * Real.cos θ) (fun j ↦ ξ' j ω / (N : ℝ) ^ (2 + δ)) k
  let s' : ℕ → Ω → ℝ := fun k ω ↦
    realPertQ (2 * Real.cos θ) (fun j ↦ ξs j ω / (N : ℝ) ^ (2 + δ)) k
  let mkB : (ℕ → Ω → ℝ) → ℕ → Set Ω := fun u n ↦
    {ω | lam / Real.sin θ ≤ |u n ω - chebU (2 * Real.cos θ) n|}
  let B₁ := mkB q' (N - 1); let B₂ := mkB q' N; let B₃ := mkB q' (N + 1)
  let B₄ := mkB s' (N - 2); let B₅ := mkB s' (N - 1)
  have hB_meas : MeasurableSet (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) := by
    have hm_set : ∀ (u : ℕ → Ω → ℝ), (∀ j, Measurable (u j)) → ∀ n, MeasurableSet (mkB u n) :=
      fun u hm n ↦ measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((hm n).sub measurable_const))
    have hmq : ∀ k, Measurable (q' k) := fun k ↦
      measurable_realPertQ _ _ (fun j ↦ (hξ'_meas j).div_const _) k
    have hms : ∀ k, Measurable (s' k) := fun k ↦
      measurable_realPertQ _ _ (fun j ↦ (hξ'_meas (j + 1)).div_const _) k
    exact ((((hm_set q' hmq _).union (hm_set q' hmq _)).union
      (hm_set q' hmq _)).union (hm_set s' hms _)).union (hm_set s' hms _)
  have hq_tail : ∀ n, 1 ≤ n → n ≤ N + 1 →
      μ.real (mkB q' n) ≤ 2 * Real.exp (-c0 * (N : ℝ) ^ (δ - 1 / 2)) := fun n hn1 hnN ↦
    prop_tail_prob hN2 hn1 hnN hM' hξ'_indep hξ'_meas hξ'_bdd hξ'_mean
      (fun k hk ↦ h_ap ξ' hξ'_bdd k (by omega))
  have hs_tail : ∀ n, 1 ≤ n → n ≤ N + 1 →
      μ.real (mkB s' n) ≤ 2 * Real.exp (-c0 * (N : ℝ) ^ (δ - 1 / 2)) := fun n hn1 hnN ↦
    prop_tail_prob hN2 hn1 hnN hM' (hξ'_indep.precomp Nat.succ_injective)
      (fun k ↦ hξ'_meas (k + 1)) (fun k ↦ hξ'_bdd (k + 1)) (fun k ↦ hξ'_mean (k + 1))
      (fun k hk ↦ h_ap ξs (fun m ↦ hξ'_bdd (m + 1)) k (by omega))
  have hB_prob : μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) ≤
      Real.exp (-(c0 / 2) * (N : ℝ) ^ (δ - 1 / 2)) :=
    (measureReal_union5_le B₁ B₂ B₃ B₄ B₅).trans (by
      linarith [hq_tail (N - 1) (by omega) (by omega), hq_tail N (by omega) (by omega),
        hq_tail (N + 1) (by omega) (by omega), hs_tail (N - 2) (by omega) (by omega),
        hs_tail (N - 1) (by omega) (by omega)])
  have hlam_sin := lam_div_sin_le hN2 δ
  have h_sub : (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅)ᶜ ⊆ {ω |
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ N j ω / (N : ℝ) ^ (2 + δ)) (N - 1) - 1| ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ N j ω / (N : ℝ) ^ (2 + δ)) N| ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ N j ω / (N : ℝ) ^ (2 + δ)) (N + 1) + 1| ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ N (j + 1) ω / (N : ℝ) ^ (2 + δ)) (N - 2) -
          2 * Real.cos θ| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) ∧
      |realPertQ (2 * Real.cos θ) (fun j ↦ ξ N (j + 1) ω / (N : ℝ) ^ (2 + δ)) (N - 1) - 1| ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    dsimp only [B₁, B₂, B₃, B₄, B₅, mkB] at h1 h2 h3 h4 h5
    simp only [Set.mem_ofPred_eq, not_le] at h1 h2 h3 h4 h5
    have hq_eq : ∀ k ≤ N + 1,
        realPertQ (2 * Real.cos θ) (fun j ↦ ξ N j ω / (N : ℝ) ^ (2 + δ)) k = q' k ω :=
      fun k hk ↦ realPertQ_congr (2 * Real.cos θ) (fun j hj ↦ by
        have hj' : j ∈ Set.Icc 1 N := Finset.mem_Icc.mp hj
        dsimp only [ξ']; simp only [hj', ↓reduceIte]) hk
    have hs_eq : ∀ k ≤ N,
        realPertQ (2 * Real.cos θ) (fun j ↦ ξ N (j + 1) ω / (N : ℝ) ^ (2 + δ)) k = s' k ω :=
      fun k hk ↦ realPertQ_congr (2 * Real.cos θ) (N := N - 1) (fun j hj ↦ by
        have hj' : j + 1 ∈ Set.Icc 1 N := by rw [Finset.mem_Icc] at hj; exact ⟨by omega, by omega⟩
        dsimp only [ξs, ξ']; simp only [hj', ↓reduceIte]) (by omega)
    have hU_sub2 : chebU (2 * Real.cos θ) (N - 2) = 2 * Real.cos θ := by
      rw [chebU_pi_div_sub hN2 (by omega : 2 ≤ N)]; simpa using chebU_add_two (2 * Real.cos θ) 0
    rw [chebU_pi_div_N_sub_one hN2] at h1 h5
    rw [chebU_pi_div_N hN2, sub_zero] at h2
    rw [chebU_pi_div_N_add_one hN2, sub_neg_eq_add] at h3
    rw [hU_sub2] at h4
    exact ⟨by rw [hq_eq (N - 1) (by omega)]; exact h1.le.trans hlam_sin,
      by rw [hq_eq N (by omega)]; exact h2.le.trans hlam_sin,
      by rw [hq_eq (N + 1) (by omega)]; exact h3.le.trans hlam_sin,
      by rw [hs_eq (N - 2) (by omega)]; exact h4.le.trans hlam_sin,
      by rw [hs_eq (N - 1) (by omega)]; exact h5.le.trans hlam_sin⟩
  have hcompl : μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅)ᶜ = 1 - μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) := by
    rw [measureReal_compl hB_meas, probReal_univ]
  exact (by linarith : 1 - Real.exp (-(c0 / 2) * (N : ℝ) ^ (δ - 1 / 2)) ≤
    μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅)ᶜ).trans (measureReal_mono h_sub)

/-! ### Section 3: Repaired `\label{thm:random}` (`δ > 1 / 2`) -/

private lemma azuma_exp_thm_le {N n : ℕ} {δ M' : ℝ}
    (hN1 : 1 ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ N + 1) (hM' : 0 < M') :
    let lam : ℝ := (N : ℝ) ^ (-(3 / 4 + δ / 2));
    let c : ℝ := -2 * Real.pi / (N : ℝ) ^ (2 + δ);
    -lam ^ 2 / (2 * n * (|c| * M' * N) ^ 2) ≤
      -(1 / (16 * Real.pi ^ 2 * M' ^ 2)) * (N : ℝ) ^ (δ - 1 / 2) := by
  intro lam c
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpow2 : (N : ℝ) ^ (2 + δ) = (N : ℝ) * (N : ℝ) ^ (1 + δ) := by
    conv_lhs => rw [show (2 + δ : ℝ) = 1 + (1 + δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
  have hpow_sq : ((N : ℝ) ^ (1 + δ)) ^ 2 = (N : ℝ) ^ (2 * (1 + δ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have hc_abs : |c| = 2 * Real.pi / (N : ℝ) ^ (2 + δ) := by
    dsimp [c]; rw [abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
  have hmul : |c| * M' * N = 2 * Real.pi * M' / (N : ℝ) ^ (1 + δ) := by
    rw [hc_abs, hpow2]; field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos _).ne']
  have hdenom : 2 * (n : ℝ) * (|c| * M' * N) ^ 2 =
      8 * Real.pi ^ 2 * M' ^ 2 * n / (N : ℝ) ^ (2 * (1 + δ)) := by
    rw [hmul, div_pow, hpow_sq]; ring
  rw [hdenom, div_div_eq_mul_div]
  dsimp [lam]
  have hrw := rpow_azuma_exp_le (N := N) (n := n) (δ := δ) (C := 8 * Real.pi ^ 2 * M' ^ 2)
    hN1 hn1 hn (by positivity)
  have h16 : -(1 / (2 * (8 * Real.pi ^ 2 * M' ^ 2))) = -(1 / (16 * Real.pi ^ 2 * M' ^ 2)) := by
    ring
  rwa [h16] at hrw

private lemma abs_det_pert_le {N : ℕ} (hN1 : 1 ≤ N) {δ M' y : ℝ} (hδ : 1 / 2 < δ)
    (hy : |y| ≤ M') :
    let τ : ℝ := min 1 (2 * δ - 1);
    let C_tot : ℝ := 2 * Real.pi * M' + Real.pi ^ 4 / 12 + M' ^ 2;
    let C_det : ℝ := Real.pi ^ 4 / 12 + M' ^ 2;
    let d_det : ℝ := (2 - (Real.pi / N) ^ 2 - 2 * Real.cos (Real.pi / N)) -
      y ^ 2 / (N : ℝ) ^ (2 + 2 * δ);
    let d_tot : ℝ := 2 - (Real.pi / N + y / (N : ℝ) ^ (1 + δ)) ^ 2 - 2 * Real.cos (Real.pi / N);
    d_tot = -2 * Real.pi / (N : ℝ) ^ (2 + δ) * y + d_det ∧
    |d_det| ≤ C_det / (N : ℝ) ^ (3 + τ) ∧
    |d_tot| ≤ C_tot / (N : ℝ) ^ (2 + 1 / 2 : ℝ) := by
  intro τ C_tot C_det d_det d_tot
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1_r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hM'0 : 0 ≤ M' := le_trans (abs_nonneg _) hy
  have hpow1 : (N : ℝ) * (N : ℝ) ^ (1 + δ) = (N : ℝ) ^ (2 + δ) := by
    conv_rhs => rw [show (2 + δ : ℝ) = 1 + (1 + δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
  have hpow2 : ((N : ℝ) ^ (1 + δ)) ^ 2 = (N : ℝ) ^ (2 + 2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have heq : d_tot = -2 * Real.pi / (N : ℝ) ^ (2 + δ) * y + d_det := by
    dsimp [d_tot, d_det]
    have h1 : (Real.pi / N + y / (N : ℝ) ^ (1 + δ)) ^ 2 = (Real.pi / N) ^ 2 +
        2 * Real.pi * y / ((N : ℝ) * (N : ℝ) ^ (1 + δ)) + y ^ 2 / ((N : ℝ) ^ (1 + δ)) ^ 2 := by
      ring
    rw [h1, hpow1, hpow2]; ring
  have htrig : |2 - (Real.pi / N) ^ 2 - 2 * Real.cos (Real.pi / N)| ≤
      (Real.pi ^ 4 / 12) / (N : ℝ) ^ 4 := by
    simpa [div_pow, div_div, mul_comm (12 : ℝ)] using abs_two_sub_sq_sub_two_cos_le (Real.pi / N)
  have hy2 : |y ^ 2 / (N : ℝ) ^ (2 + 2 * δ)| ≤ M' ^ 2 / (N : ℝ) ^ (2 + 2 * δ) := by
    rw [abs_div, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2) (by positivity)
  have hN_pow4 : (N : ℝ) ^ (3 + τ) ≤ (N : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (N : ℝ) 4]
    exact Real.rpow_le_rpow_of_exponent_le hN1_r
      (by dsimp [τ]; linarith [min_le_left (1 : ℝ) (2 * δ - 1)])
  have hN_pow2δ : (N : ℝ) ^ (3 + τ) ≤ (N : ℝ) ^ (2 + 2 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hN1_r
      (by dsimp [τ]; linarith [min_le_right (1 : ℝ) (2 * δ - 1)])
  have hdet_bd : |d_det| ≤ C_det / (N : ℝ) ^ (3 + τ) := by
    dsimp [d_det, C_det]
    calc |(2 - (Real.pi / N) ^ 2 - 2 * Real.cos (Real.pi / N)) - y ^ 2 / (N : ℝ) ^ (2 + 2 * δ)|
        ≤ |2 - (Real.pi / N) ^ 2 - 2 * Real.cos (Real.pi / N)| +
            |y ^ 2 / (N : ℝ) ^ (2 + 2 * δ)| := abs_sub _ _
      _ ≤ (Real.pi ^ 4 / 12) / (N : ℝ) ^ 4 + M' ^ 2 / (N : ℝ) ^ (2 + 2 * δ) :=
            add_le_add htrig hy2
      _ ≤ (Real.pi ^ 4 / 12) / (N : ℝ) ^ (3 + τ) + M' ^ 2 / (N : ℝ) ^ (3 + τ) := by gcongr
      _ = (Real.pi ^ 4 / 12 + M' ^ 2) / (N : ℝ) ^ (3 + τ) := by ring
  have hN_52_τ : (N : ℝ) ^ (2 + 1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 + τ) :=
    Real.rpow_le_rpow_of_exponent_le hN1_r
      (by have : 0 < τ := lt_min zero_lt_one (by linarith); linarith)
  have hN_52_δ : (N : ℝ) ^ (2 + 1 / 2 : ℝ) ≤ (N : ℝ) ^ (2 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith)
  have htot_bd : |d_tot| ≤ C_tot / (N : ℝ) ^ (2 + 1 / 2 : ℝ) := by
    rw [heq]
    have hrand : |-2 * Real.pi / (N : ℝ) ^ (2 + δ) * y| ≤ 2 * Real.pi * M' / (N : ℝ) ^ (2 + δ) := by
      rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
        abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
      exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)
    calc |-2 * Real.pi / (N : ℝ) ^ (2 + δ) * y + d_det|
        ≤ |-2 * Real.pi / (N : ℝ) ^ (2 + δ) * y| + |d_det| := abs_add_le _ _
      _ ≤ 2 * Real.pi * M' / (N : ℝ) ^ (2 + δ) + C_det / (N : ℝ) ^ (3 + τ) :=
            add_le_add hrand hdet_bd
      _ ≤ 2 * Real.pi * M' / (N : ℝ) ^ (2 + 1 / 2 : ℝ) +
            C_det / (N : ℝ) ^ (2 + 1 / 2 : ℝ) := by gcongr
      _ = C_tot / (N : ℝ) ^ (2 + 1 / 2 : ℝ) := by dsimp [C_tot, C_det]; ring
  exact ⟨heq, hdet_bd, htot_bd⟩

private lemma det_sum_div_sin_le {N n : ℕ} (hN2 : 2 ≤ N) (hn : n ≤ N + 1)
    {C_det τ : ℝ} (hC : 0 ≤ C_det) {d_det q : ℕ → ℝ}
    (hd : ∀ j ∈ Finset.Icc 1 N, |d_det j| ≤ C_det / (N : ℝ) ^ (3 + τ))
    (hq : ∀ j ≤ N + 1, |q j| ≤ N) :
    |∑ j ∈ Finset.Icc 1 (n - 1),
        d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))| /
        Real.sin (Real.pi / N) ≤
      (C_det / 2) * (N : ℝ) ^ (-τ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
  have hsum :
      |∑ j ∈ Finset.Icc 1 (n - 1),
          d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))| ≤
        C_det / (N : ℝ) ^ (1 + τ) := by
    calc |∑ j ∈ Finset.Icc 1 (n - 1),
            d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))|
        ≤ ∑ j ∈ Finset.Icc 1 (n - 1),
            |d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 (n - 1), (C_det / (N : ℝ) ^ (3 + τ)) * N := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjN : j ∈ Finset.Icc 1 N := hsub hj
          have hj_le : j ≤ N + 1 := by have := (Finset.mem_Icc.mp hjN).2; omega
          rw [abs_mul, abs_mul]
          exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
            (mul_one _)).trans (mul_le_mul (hd j hjN) (hq j hj_le) (abs_nonneg _) (by positivity))
      _ = ((Finset.Icc 1 (n - 1)).card : ℝ) * ((C_det / (N : ℝ) ^ (3 + τ)) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((C_det / (N : ℝ) ^ (3 + τ)) * N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 (n - 1)).card ≤ N)
      _ = C_det / (N : ℝ) ^ (1 + τ) := by
          rw [show (N : ℝ) ^ (3 + τ) = (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (1 + τ) by
            rw [← Real.rpow_add hNpos]; congr 1; ring, Real.rpow_two]
          field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (1 + τ)).ne']
  have hpow_neg : (N : ℝ) * (N : ℝ) ^ (-(1 + τ)) = (N : ℝ) ^ (-τ) := by
    calc (N : ℝ) * (N : ℝ) ^ (-(1 + τ))
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 + τ)) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (-τ) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  calc |∑ j ∈ Finset.Icc 1 (n - 1),
          d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))| / Real.sin (Real.pi / N)
      ≤ (C_det / (N : ℝ) ^ (1 + τ)) / ((2 : ℝ) / N) :=
          div_le_div₀ (by positivity) hsum (by positivity) (two_div_le_sin_pi_div hN2)
    _ = (C_det / 2) * ((N : ℝ) * (N : ℝ) ^ (-(1 + τ))) := by
          rw [Real.rpow_neg hNpos.le]
          field_simp [hNpos.ne', (Real.rpow_pos_of_pos hNpos (1 + τ)).ne']
    _ = (C_det / 2) * (N : ℝ) ^ (-τ) := by rw [hpow_neg]

private lemma thm_tail_prob
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {N n : ℕ} (hN1 : 1 ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ N + 1)
    {δ M' : ℝ} (hδ : 1 / 2 < δ) (hM' : 0 < M')
    {η_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun η_seq μ) (h_meas : ∀ k, Measurable (η_seq k))
    (h_bdd : ∀ k, ∀ᵐ ω ∂μ, |η_seq k ω| ≤ M') (h_mean : ∀ k, ∫ ω, η_seq k ω ∂μ = 0)
    (h_apriori : ∀ (d : ℕ → ℝ),
      (∀ j ∈ Finset.Icc 1 N, |d j| ≤
        (2 * Real.pi * M' + Real.pi ^ 4 / 12 + M' ^ 2) / (N : ℝ) ^ (2 + 1 / 2 : ℝ)) →
      ∀ k ≤ N + 1, |realPertQ (2 * Real.cos (Real.pi / N)) d k| ≤ N) :
    let f : ℝ → ℝ := fun y ↦
      2 - (Real.pi / N + y / (N : ℝ) ^ (1 + δ)) ^ 2 - 2 * Real.cos (Real.pi / N);
    μ.real {ω | (N : ℝ) ^ (-(3 / 4 + δ / 2)) ≤ |∑ k ∈ Finset.range n,
      (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * η_seq k ω *
        realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f (η_seq j ω)) k *
        Real.sin (((n - k : ℕ) : ℝ) * (Real.pi / N))|} ≤
      2 * Real.exp (-(1 / (16 * Real.pi ^ 2 * M' ^ 2)) * (N : ℝ) ^ (δ - 1 / 2)) := by
  intro f
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hq_bdd : ∀ k < n, ∀ᵐ ω ∂μ,
      |realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f (η_seq j ω)) k| ≤ N := fun k hk ↦
    (ae_all_finset_abs_le fun j _ ↦ h_bdd j).mono fun ω hω ↦ h_apriori _
      (fun j hj ↦ by simpa [f] using (abs_det_pert_le hN1 hδ (hω j hj)).2.2) k (by omega)
  have haz := measureReal_abs_martingale_sum_ge_le h_indep h_meas
    (fun k ↦ realPertQ_stronglyMeasurable_genFiltration η_seq h_meas
      (2 * Real.cos (Real.pi / N)) (fun _ ↦ f) (fun _ ↦ hf_meas) k)
    (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) (fun k _ ↦ h_bdd k) (fun k _ ↦ h_mean k) hq_bdd
    (fun k ↦ Real.sin (((n - k : ℕ) : ℝ) * (Real.pi / N)))
    (fun k _ ↦ Real.abs_sin_le_one _) (ε := (N : ℝ) ^ (-(3 / 4 + δ / 2))) (by positivity)
  have hexp : Real.exp (-((N : ℝ) ^ (-(3 / 4 + δ / 2))) ^ 2 /
        (2 * n * (|-2 * Real.pi / (N : ℝ) ^ (2 + δ)| * M' * N) ^ 2)) ≤
      Real.exp (-(1 / (16 * Real.pi ^ 2 * M' ^ 2)) * (N : ℝ) ^ (δ - 1 / 2)) := by
    rw [Real.exp_le_exp]; exact azuma_exp_thm_le hN1 hn1 hn hM'
  exact haz.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))

private lemma thm_det_diff_le
    {N n : ℕ} (hN2 : 2 ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ N + 1)
    {δ M' : ℝ} (hδ : 1 / 2 < δ) (hM' : 0 < M') (η_seq : ℕ → ℝ) (hη : ∀ k, |η_seq k| ≤ M')
    (h_apriori : ∀ (d : ℕ → ℝ),
      (∀ j ∈ Finset.Icc 1 N, |d j| ≤
        (2 * Real.pi * M' + Real.pi ^ 4 / 12 + M' ^ 2) / (N : ℝ) ^ (2 + 1 / 2 : ℝ)) →
      ∀ k ≤ N + 1, |realPertQ (2 * Real.cos (Real.pi / N)) d k| ≤ N)
    (hlt : |∑ k ∈ Finset.range n,
      (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * η_seq k *
        realPertQ (2 * Real.cos (Real.pi / N))
          (fun j ↦ 2 - (Real.pi / N + η_seq j / (N : ℝ) ^ (1 + δ)) ^ 2 -
            2 * Real.cos (Real.pi / N)) k *
        Real.sin (((n - k : ℕ) : ℝ) * (Real.pi / N))| ≤
      (N : ℝ) ^ (-(3 / 4 + δ / 2))) :
    |realPertQ (2 * Real.cos (Real.pi / N))
        (fun j ↦ 2 - (Real.pi / N + η_seq j / (N : ℝ) ^ (1 + δ)) ^ 2 -
          2 * Real.cos (Real.pi / N)) n -
      chebU (2 * Real.cos (Real.pi / N)) n| ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) +
        ((Real.pi ^ 4 / 12 + M' ^ 2) / 2) * (N : ℝ) ^ (-min 1 (2 * δ - 1)) := by
  have hN1 : 1 ≤ N := by omega
  have hsin_pos : 0 < Real.sin (Real.pi / N) := sin_pi_div_pos hN2
  let f : ℝ → ℝ := fun y ↦
    2 - (Real.pi / N + y / (N : ℝ) ^ (1 + δ)) ^ 2 - 2 * Real.cos (Real.pi / N)
  let q : ℕ → ℝ := realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f (η_seq j))
  let d_det : ℕ → ℝ := fun j ↦
    (2 - (Real.pi / N) ^ 2 - 2 * Real.cos (Real.pi / N)) - (η_seq j) ^ 2 / (N : ℝ) ^ (2 + 2 * δ)
  have hq_ap : ∀ k ≤ N + 1, |q k| ≤ N := fun k hk ↦ h_apriori (fun j ↦ f (η_seq j))
    (fun j _ ↦ by simpa [f] using (abs_det_pert_le hN1 hδ (hη j)).2.2) k hk
  let sum_r : ℝ := ∑ k ∈ Finset.range n,
    (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * η_seq k * q k *
      Real.sin (((n - k : ℕ) : ℝ) * (Real.pi / N))
  have hsplit : Real.sin (Real.pi / N) * (q n - chebU (2 * Real.cos (Real.pi / N)) n) =
      sum_r + ∑ j ∈ Finset.Icc 1 (n - 1),
        d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N)) := by
    rw [(sin_mul_realPertQ_sub_chebU (Real.pi / N) (fun j ↦ f (η_seq j)) n).1]
    have hsum_eq : sum_r = ∑ j ∈ Finset.Icc 1 (n - 1),
        (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * η_seq j * q j *
          Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N)) := by
      dsimp [sum_r]
      rw [show Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      simp [realPertQ_zero, q]
    rw [hsum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq := (abs_det_pert_le hN1 hδ (hη j)).1
    change f (η_seq j) = (-2 * Real.pi / (N : ℝ) ^ (2 + δ)) * η_seq j + d_det j at heq
    rw [heq]; ring
  have hdet_part := det_sum_div_sin_le hN2 hn (by positivity : 0 ≤ Real.pi ^ 4 / 12 + M' ^ 2)
    (d_det := d_det) (q := q) (fun j _ ↦ (abs_det_pert_le hN1 hδ (hη j)).2.1) hq_ap
  have hdiv_le : |q n - chebU (2 * Real.cos (Real.pi / N)) n| ≤
      (|sum_r| + |∑ j ∈ Finset.Icc 1 (n - 1),
        d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))|) /
        Real.sin (Real.pi / N) := (le_div_iff₀ hsin_pos).mpr <| by
    rw [mul_comm, ← abs_of_pos hsin_pos, ← abs_mul, hsplit]; exact abs_add_le _ _
  calc |q n - chebU (2 * Real.cos (Real.pi / N)) n|
      ≤ |sum_r| / Real.sin (Real.pi / N) + |∑ j ∈ Finset.Icc 1 (n - 1),
          d_det j * q j * Real.sin (((n - j : ℕ) : ℝ) * (Real.pi / N))| /
          Real.sin (Real.pi / N) := hdiv_le.trans (add_div _ _ _).le
    _ ≤ (N : ℝ) ^ (-(3 / 4 + δ / 2)) / Real.sin (Real.pi / N) +
          ((Real.pi ^ 4 / 12 + M' ^ 2) / 2) * (N : ℝ) ^ (-min 1 (2 * δ - 1)) :=
          add_le_add (div_le_div_of_nonneg_right hlt hsin_pos.le) hdet_part
    _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) +
          ((Real.pi ^ 4 / 12 + M' ^ 2) / 2) * (N : ℝ) ^ (-min 1 (2 * δ - 1)) :=
          add_le_add (lam_div_sin_le hN2 δ) le_rfl

/-- Repaired `\label{thm:random}` (`δ > 1 / 2`): for independent, bounded, mean-zero random
variables `η N k` (`1 ≤ k ≤ N + 1`) and `ε N k ω = π / N + η N k ω / N^(1 + δ)`, almost surely
`q_N → 0`, `q_{N+1} → -1`, `r_N → -1`, `r_{N+1} → -1`, and `parabolicCompMap` converges uniformly
to `id` on every compact subset `K ⊆ ℂ`. -/
theorem thm_random_repaired
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {δ M : ℝ} (hδ : 1 / 2 < δ) (hM0 : 0 ≤ M)
    (η : ℕ → ℕ → Ω → ℝ)
    (hη_indep : ∀ N, iIndepFun (fun k : Set.Icc 1 (N + 1) ↦ η N k) μ)
    (hη_meas : ∀ N, ∀ k ∈ Set.Icc 1 (N + 1), Measurable (η N k))
    (hη_bdd : ∀ N, ∀ k ∈ Set.Icc 1 (N + 1), ∀ᵐ ω ∂μ, |η N k ω| ≤ M)
    (hη_mean : ∀ N, ∀ k ∈ Set.Icc 1 (N + 1), ∫ ω, η N k ω ∂μ = 0) :
    let ε : ℕ → ℕ → Ω → ℂ := fun N k ω ↦
      ((Real.pi / N + η N k ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ);
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (fun k ↦ ε N k ω) N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (fun k ↦ ε N k ω) (N + 1)) atTop (𝓝 (-1)) ∧
      Tendsto (fun N ↦ polyR (fun _ ↦ 1) (fun k ↦ ε N k ω) N) atTop (𝓝 (-1)) ∧
      Tendsto (fun N ↦ polyR (fun _ ↦ 1) (fun k ↦ ε N k ω) (N + 1)) atTop (𝓝 (-1)) ∧
      ∀ K : Set ℂ, IsCompact K →
        (∀ᶠ N in atTop, ∀ z ∈ K,
          parabolicCompMap (fun _ ↦ 1) (fun k ↦ ε N k ω)
            (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ) ≠ OnePoint.infty) ∧
        TendstoUniformlyOn
          (fun N (z : ℂ) ↦ OnePoint.affineChart
            (parabolicCompMap (fun _ ↦ 1) (fun k ↦ ε N k ω)
              (fun _ ↦ one_ne_zero) N (z : OnePoint ℂ)))
          id atTop K := by
  intro ε
  have : IsProbabilityMeasure μ := (hη_indep 0).isProbabilityMeasure
  let M' : ℝ := M + 1
  have hM' : 0 < M' := by linarith
  let τ : ℝ := min 1 (2 * δ - 1)
  have hτ : 0 < τ := lt_min zero_lt_one (by linarith)
  let C_tot : ℝ := 2 * Real.pi * M' + Real.pi ^ 4 / 12 + M' ^ 2
  let C_det : ℝ := Real.pi ^ 4 / 12 + M' ^ 2
  let c_az : ℝ := 1 / (16 * Real.pi ^ 2 * M' ^ 2)
  have hc_az : 0 < c_az := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_ge_atTop 3 |>.and
    (abs_realPertQ_le_N_of_rpow_bound (C := C_tot) (by norm_num : (0 : ℝ) < 1 / 2)))
  let η' : ℕ → ℕ → Ω → ℝ := fun N k ω ↦ if k ∈ Set.Icc 1 (N + 1) then η N k ω else 0
  have hη'_indep : ∀ N, iIndepFun (η' N) μ :=
    fun N ↦ iIndepFun_extend_zero (N + 1) (η N) (hη_indep N)
  have hη'_meas : ∀ N k, Measurable (η' N k) := fun N k ↦
    measurable_extend_zero (N + 1) (η N) (hη_meas N) k
  have hη'_bdd : ∀ N k, ∀ᵐ ω ∂μ, |η' N k ω| ≤ M' := fun N k ↦ by
    by_cases hk : k ∈ Set.Icc 1 (N + 1)
    · exact (hη_bdd N k hk).mono fun ω hω ↦ by
        simpa only [η', hk, ↓reduceIte] using hω.trans (by linarith)
    · exact Filter.Eventually.of_forall fun ω ↦ by
        simpa only [η', hk, ↓reduceIte, abs_zero] using hM'.le
  have hη'_mean : ∀ N k, ∫ ω, η' N k ω ∂μ = 0 := fun N k ↦ by
    by_cases hk : k ∈ Set.Icc 1 (N + 1)
    · simpa only [η', hk, ↓reduceIte] using hη_mean N k hk
    · simp only [η', hk, ↓reduceIte, integral_zero]
  let f_pert : ℕ → ℝ → ℝ := fun N y ↦
    2 - (Real.pi / N + y / (N : ℝ) ^ (1 + δ)) ^ 2 - 2 * Real.cos (Real.pi / N)
  let q' : ℕ → ℕ → Ω → ℝ := fun N k ω ↦
    realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f_pert N (η' N j ω)) k
  let s' : ℕ → ℕ → Ω → ℝ := fun N k ω ↦
    realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f_pert N (η' N (j + 1) ω)) k
  let cN : ℕ → ℝ := fun N ↦ -2 * Real.pi / (N : ℝ) ^ (2 + δ)
  let lam : ℕ → ℝ := fun N ↦ (N : ℝ) ^ (-(3 / 4 + δ / 2))
  let sum_q : ℕ → ℕ → Ω → ℝ := fun N n ω ↦ ∑ k ∈ Finset.range n,
    cN N * η' N k ω * q' N k ω * Real.sin (((n - k : ℕ) : ℝ) * (Real.pi / N))
  let sum_s : ℕ → ℕ → Ω → ℝ := fun N n ω ↦ ∑ k ∈ Finset.range n,
    cN N * η' N (k + 1) ω * s' N k ω * Real.sin (((n - k : ℕ) : ℝ) * (Real.pi / N))
  let Bad_bdd : ℕ → Set Ω := fun N ↦ {ω | ¬ ∀ k ∈ Finset.Icc 1 (N + 1), |η N k ω| ≤ M'}
  let Bad : ℕ → Set Ω := fun N ↦
    Bad_bdd N ∪ {ω | lam N ≤ |sum_q N N ω|} ∪ {ω | lam N ≤ |sum_q N (N + 1) ω|} ∪
      {ω | lam N ≤ |sum_s N (N - 1) ω|} ∪ {ω | lam N ≤ |sum_s N N ω|}
  let C_bc : ℝ := max 8 (Real.exp (c_az * (N₀ : ℝ) ^ (δ - 1 / 2)))
  have hBad_prob : ∀ N, μ (Bad N) ≤
      ENNReal.ofReal (C_bc * Real.exp (-c_az * (N : ℝ) ^ (δ - 1 / 2))) := fun N ↦ by
    by_cases hN : N₀ ≤ N
    · have hN3 : 3 ≤ N := (hN₀ N hN).1
      have h_ap := (hN₀ N hN).2
      have hN1 : 1 ≤ N := by omega
      have hBad_bdd_zero : μ (Bad_bdd N) = 0 := ae_iff.mp <|
        ae_all_finset_abs_le fun k hk ↦ (hη_bdd N k (Finset.mem_Icc.mp hk)).mono
          fun _ h ↦ h.trans (by linarith)
      have h1 := thm_tail_prob hN1 (by omega : 1 ≤ N) (by omega) hδ hM'
        (hη'_indep N) (hη'_meas N) (hη'_bdd N) (hη'_mean N) h_ap
      have h2 := thm_tail_prob hN1 (by omega : 1 ≤ N + 1) (by omega) hδ hM'
        (hη'_indep N) (hη'_meas N) (hη'_bdd N) (hη'_mean N) h_ap
      have h3 := thm_tail_prob hN1 (by omega : 1 ≤ N - 1) (by omega) hδ hM'
        ((hη'_indep N).precomp Nat.succ_injective) (fun k ↦ hη'_meas N (k + 1))
        (fun k ↦ hη'_bdd N (k + 1)) (fun k ↦ hη'_mean N (k + 1)) h_ap
      have h4 := thm_tail_prob hN1 (by omega : 1 ≤ N) (by omega) hδ hM'
        ((hη'_indep N).precomp Nat.succ_injective) (fun k ↦ hη'_meas N (k + 1))
        (fun k ↦ hη'_bdd N (k + 1)) (fun k ↦ hη'_mean N (k + 1)) h_ap
      have hBad_real : μ.real (Bad N) ≤ C_bc * Real.exp (-c_az * (N : ℝ) ^ (δ - 1 / 2)) := by
        have hb0 : μ.real (Bad_bdd N) = 0 := by simp [measureReal_def, hBad_bdd_zero]
        have hu := measureReal_union5_le (Bad_bdd N) {ω | lam N ≤ |sum_q N N ω|}
          {ω | lam N ≤ |sum_q N (N + 1) ω|} {ω | lam N ≤ |sum_s N (N - 1) ω|}
          {ω | lam N ≤ |sum_s N N ω|} (μ := μ)
        have h8_le : 8 * Real.exp (-c_az * (N : ℝ) ^ (δ - 1 / 2)) ≤
            C_bc * Real.exp (-c_az * (N : ℝ) ^ (δ - 1 / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        change μ.real (Bad_bdd N ∪ _ ∪ _ ∪ _ ∪ _) ≤ _
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Bad N)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hBad_real
    · have hpow_le : (N : ℝ) ^ (δ - 1 / 2) ≤ (N₀ : ℝ) ^ (δ - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : N ≤ N₀)) (by linarith)
      have hone_le : 1 ≤ C_bc * Real.exp (-c_az * (N : ℝ) ^ (δ - 1 / 2)) := by
        calc (1 : ℝ) = Real.exp (c_az * (N₀ : ℝ) ^ (δ - 1 / 2)) *
              Real.exp (-c_az * (N₀ : ℝ) ^ (δ - 1 / 2)) := by rw [← Real.exp_add]; simp
          _ ≤ C_bc * Real.exp (-c_az * (N : ℝ) ^ (δ - 1 / 2)) :=
              mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
                (Real.exp_pos _).le (by dsimp [C_bc]; positivity)
      exact (prob_le_one (s := Bad N)).trans (by simpa using ENNReal.ofReal_le_ofReal hone_le)
  have hBad_tsum : (∑' N : ℕ, μ (Bad N)) ≠ ⊤ :=
    (lt_of_le_of_lt (tsum_le_tsum hBad_prob)
      (((summable_real_exp_neg_mul_rpow hc_az
        (sub_pos.mpr hδ)).mul_left C_bc).tsum_ofReal_lt_top)).ne
  filter_upwards [MeasureTheory.ae_eventually_notMem hBad_tsum] with ω hω_not_bad
  have herr_tendsto : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) + (C_det / 2) * (N : ℝ) ^ (-τ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2))
        atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < (δ - 1 / 2) / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h
      exact h.congr fun N ↦ congrArg (fun e : ℝ ↦ (1 / 2 : ℝ) * (N : ℝ) ^ e) (by ring)
    have h2 : Tendsto (fun N : ℕ ↦ (C_det / 2) * (N : ℝ) ^ (-τ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hτ).comp
        tendsto_natCast_atTop_atTop).const_mul (C_det / 2)
    simpa using h1.add h2
  let q : ℕ → ℕ → ℝ := fun N k ↦
    realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f_pert N (η N j ω)) k
  let s : ℕ → ℕ → ℝ := fun N k ↦
    realPertQ (2 * Real.cos (Real.pi / N)) (fun j ↦ f_pert N (η N (j + 1) ω)) k
  let err : ℕ → ℝ := fun N ↦
    (1 / 2 : ℝ) * (N : ℝ) ^ (-(δ - 1 / 2) / 2) + (C_det / 2) * (N : ℝ) ^ (-τ)
  have hbound_4 : ∀ᶠ N : ℕ in atTop,
      |q N N - chebU (2 * Real.cos (Real.pi / N)) N| ≤ err N ∧
      |q N (N + 1) - chebU (2 * Real.cos (Real.pi / N)) (N + 1)| ≤ err N ∧
      |s N (N - 1) - chebU (2 * Real.cos (Real.pi / N)) (N - 1)| ≤ err N ∧
      |s N N - chebU (2 * Real.cos (Real.pi / N)) N| ≤ err N := by
    filter_upwards [(eventually_ge_atTop N₀).and hω_not_bad] with N ⟨hN_ge, hN_not⟩
    have hN3 : 3 ≤ N := (hN₀ N hN_ge).1
    have h_ap := (hN₀ N hN_ge).2
    dsimp only [Bad] at hN_not
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hN_not
    rcases hN_not with ⟨⟨⟨⟨hbdd, hq1⟩, hq2⟩, hs1⟩, hs2⟩
    have hη_all : ∀ k : ℕ, |η' N k ω| ≤ M' := fun k ↦ by
      by_cases hk : k ∈ Set.Icc 1 (N + 1)
      · have hnot : ¬ (¬ ∀ j ∈ Finset.Icc 1 (N + 1), |η N j ω| ≤ M') := by
          simpa only [Bad_bdd, Set.mem_ofPred_eq] using hbdd
        rw [not_not] at hnot
        simpa only [η', hk, ↓reduceIte] using hnot k (Finset.mem_Icc.mpr hk)
      · simpa only [η', hk, ↓reduceIte, abs_zero] using hM'.le
    have hq_congr : ∀ k ≤ N + 1, q N k = q' N k ω := fun k hk ↦
      realPertQ_congr _ (N := N) (fun j hj ↦ by
        have hj' : j ∈ Set.Icc 1 (N + 1) := by rw [Finset.mem_Icc] at hj; exact ⟨hj.1, by omega⟩
        simp only [f_pert, η', hj', ↓reduceIte]) hk
    have hs_congr : ∀ k ≤ N + 1, s N k = s' N k ω := fun k hk ↦
      realPertQ_congr _ (N := N) (fun j hj ↦ by
        have hj' : j + 1 ∈ Set.Icc 1 (N + 1) := by
          rw [Finset.mem_Icc] at hj; exact ⟨by omega, by omega⟩
        simp only [f_pert, η', hj', ↓reduceIte]) hk
    rw [hq_congr N (by omega), hq_congr (N + 1) (by omega),
      hs_congr (N - 1) (by omega), hs_congr N (by omega)]
    exact ⟨thm_det_diff_le (by omega) (by omega) (by omega) hδ hM' (fun k ↦ η' N k ω) hη_all
        h_ap hq1.le,
      thm_det_diff_le (by omega) (by omega) (by omega) hδ hM' (fun k ↦ η' N k ω) hη_all
        h_ap hq2.le,
      thm_det_diff_le (by omega) (by omega) (by omega) hδ hM' (fun k ↦ η' N (k + 1) ω)
        (fun k ↦ hη_all (k + 1)) h_ap hs1.le,
      thm_det_diff_le (by omega) (by omega) (by omega) hδ hM' (fun k ↦ η' N (k + 1) ω)
        (fun k ↦ hη_all (k + 1)) h_ap hs2.le⟩
  have h_squeeze {u : ℕ → ℝ} {l : ℝ} (h : ∀ᶠ N : ℕ in atTop, |u N - l| ≤ err N) :
      Tendsto u atTop (𝓝 l) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (h.mono fun N hN ↦ by simpa only [Real.norm_eq_abs] using hN) herr_tendsto)
  have hq_N_real : Tendsto (fun N : ℕ ↦ q N N) atTop (𝓝 0) := h_squeeze <| by
    filter_upwards [eventually_ge_atTop 2, hbound_4] with N hN2 h4
    simpa [chebU_pi_div_N hN2] using h4.1
  have hq_N1_real : Tendsto (fun N : ℕ ↦ q N (N + 1)) atTop (𝓝 (-1)) := h_squeeze <| by
    filter_upwards [eventually_ge_atTop 2, hbound_4] with N hN2 h4
    simpa [chebU_pi_div_N_add_one hN2] using h4.2.1
  have hs_N1_real : Tendsto (fun N : ℕ ↦ s N (N - 1)) atTop (𝓝 1) := h_squeeze <| by
    filter_upwards [eventually_ge_atTop 2, hbound_4] with N hN2 h4
    simpa [chebU_pi_div_N_sub_one hN2] using h4.2.2.1
  have hs_N_real : Tendsto (fun N : ℕ ↦ s N N) atTop (𝓝 0) := h_squeeze <| by
    filter_upwards [eventually_ge_atTop 2, hbound_4] with N hN2 h4
    simpa [chebU_pi_div_N hN2] using h4.2.2.2
  have hr_N_real : Tendsto (fun N : ℕ ↦
      realPertR (2 * Real.cos (Real.pi / N)) (fun j ↦ f_pert N (η N j ω)) N) atTop (𝓝 (-1)) := by
    simpa using (hq_N_real.sub hs_N1_real).congr'
      ((eventually_ge_atTop 1).mono fun N hN1 ↦ (realPertR_eq_sub_shifted _ _ hN1).symm)
  have hr_N1_real : Tendsto (fun N : ℕ ↦
      realPertR (2 * Real.cos (Real.pi / N)) (fun j ↦ f_pert N (η N j ω)) (N + 1))
      atTop (𝓝 (-1)) := by
    simpa using (hq_N1_real.sub hs_N_real).congr' (Eventually.of_forall fun N ↦
      (realPertR_eq_sub_shifted _ (fun j ↦ f_pert N (η N j ω)) (by omega : 1 ≤ N + 1)).symm)
  have h_ofReal {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
      Tendsto (fun N : ℕ ↦ (u N : ℂ)) atTop (𝓝 (l : ℂ)) :=
    (Complex.continuous_ofReal.tendsto l).comp h
  have hqN : Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (fun k ↦ ε N k ω) N) atTop (𝓝 0) := by
    refine Tendsto.congr (fun N : ℕ ↦ ?_) (by simpa using h_ofReal hq_N_real)
    dsimp only [f_pert, ε]
    have hqeq := polyQ_one_eq_realPertQ (Real.pi / N)
      (fun j ↦ Real.pi / N + η N j ω / (N : ℝ) ^ (1 + δ)) N
    have harg : (fun j ↦ ((Real.pi / N + η N j ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ)) =
        fun k ↦ ((Real.pi : ℂ) / N + (η N k ω : ℂ) / ((N : ℝ) ^ (1 + δ) : ℝ)) := by
      ext j; simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast]
    exact hqeq.symm.trans (by rw [harg])
  have hqN1 : Tendsto (fun N ↦ polyQ (fun _ ↦ 1) (fun k ↦ ε N k ω) (N + 1)) atTop (𝓝 (-1)) := by
    refine Tendsto.congr (fun N : ℕ ↦ ?_) (by simpa using h_ofReal hq_N1_real)
    dsimp only [f_pert, ε]
    have hqeq := polyQ_one_eq_realPertQ (Real.pi / N)
      (fun j ↦ Real.pi / N + η N j ω / (N : ℝ) ^ (1 + δ)) (N + 1)
    have harg : (fun j ↦ ((Real.pi / N + η N j ω / (N : ℝ) ^ (1 + δ) : ℝ) : ℂ)) =
        fun k ↦ ((Real.pi : ℂ) / N + (η N k ω : ℂ) / ((N : ℝ) ^ (1 + δ) : ℝ)) := by
      ext j; simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast]
    exact hqeq.symm.trans (by rw [harg])
  have hrN : Tendsto (fun N ↦ polyR (fun _ ↦ 1) (fun k ↦ ε N k ω) N) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (realPertR (2 * Real.cos (Real.pi / N))
        (fun j ↦ f_pert N (η N j ω)) N : ℂ)) atTop (𝓝 (-1)) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using h_ofReal hr_N_real
    refine h1.congr fun N ↦ ?_
    exact (polyR_one_eq_realPertR (Real.pi / N)
      (fun j ↦ Real.pi / N + η N j ω / (N : ℝ) ^ (1 + δ)) N).symm
  have hrN1 : Tendsto (fun N ↦ polyR (fun _ ↦ 1) (fun k ↦ ε N k ω) (N + 1)) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (realPertR (2 * Real.cos (Real.pi / N))
        (fun j ↦ f_pert N (η N j ω)) (N + 1) : ℂ)) atTop (𝓝 (-1)) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using h_ofReal hr_N1_real
    refine h1.congr fun N ↦ ?_
    exact (polyR_one_eq_realPertR (Real.pi / N)
      (fun j ↦ Real.pi / N + η N j ω / (N : ℝ) ^ (1 + δ)) (N + 1)).symm
  exact ⟨hqN, hqN1, hrN, hrN1, fun K hK ↦ tendstoUniformlyOn_id_of_polyQ_polyR (fun _ _ ↦ 1)
    (fun N k ↦ ε N k ω) (fun _ _ ↦ one_ne_zero) (by norm_num : (-1 : ℂ) ≠ 0) hqN hqN1 hrN hrN1 hK⟩


end Papers.arxiv_2601_16311

end

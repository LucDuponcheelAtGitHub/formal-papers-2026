module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2601_17175.OvershootFramework
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Three Families of Martingales with Computable Expected Overshoot (Section 3.3)

This module formalizes Section 3.3 ("Three families of martingales with computable expected
overshoot") of Klass and de la Peña, *Beyond Wald's Equation and the Optional Sampling Theorem*
(`arXiv:2601.17175 (v2)`, `arXiv.tex:154-166`), under standard Lean axioms. Concrete
genuine-carrier probability-space witnesses for Families 2 and 3 live in
`Papers.arxiv_2601_17175.MartingaleFamilyWitnesses`.

## Main Definitions and Results

* **Family 1 ($C_1$, $F_1$)**: `MemC1`, `setIntegral_pos_eq_of_memC1`,
  `condExp_pos_eq_one_of_memC1`, `MemF1`, `memF1_partialSum_of_memC1`,
  `integral_stoppedValue_firstExceedTime_of_memF1`, and the real-threshold version
  `integral_stoppedValue_firstExceedTime_real_of_memF1` yielding $([h] + 1) P(T_h < \infty)$.
* **Family 2 ($C(2, p)$, $F(2, p)$)**: `MemC2`, `setIntegral_gt_nat_eq_of_memC2`,
  `condExp_gt_nat_eq_of_memC2`, `condExp_gt_nat_ne_v2_formula_of_memC2`, `MemF2`,
  `memF2_partialSum_of_memC2`, `integral_stoppedValue_firstExceedTime_of_memF2`,
  `integral_stoppedValue_firstExceedTime_real_of_memF2` yielding
  $([h] + 1 / (1 - p)) P(T_h < \infty)$, `MemF2Swapped`, and the `v2` refutation
  `c2_verbatim_tail_ne_v2_formula` ($p / (1 - p)$).
* **Family 3 ($C(3, a)$, $F(3, a)$)**: `MemC3`, `setIntegral_gt_eq_of_memC3`,
  `condExp_gt_eq_of_memC3`, `MemF3`, `memF3_partialSum_of_memC3`,
  `setIntegral_firstExceedTime_eq_of_memF3`, and
  `integral_stoppedValue_firstExceedTime_of_memF3` yielding $(h + 1 / a) P(T_h < \infty)$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_17175

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### 0. Shared Helpers for Natural Filtrations and Independent Partial Sums -/

/-- For a stopping time `T` and `n ≥ 1`, the pre-crossing event `{n ≤ T}` is `ℱ (n - 1)`-measurable
because `{n ≤ T} = {T ≤ n - 1}ᶜ`. -/
private theorem measurableSet_ge_pred_of_isStoppingTime {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet[ℱ (n - 1)] {ω | (n : WithTop ℕ) ≤ T ω} := by
  have hset : {ω | (n : WithTop ℕ) ≤ T ω} = {ω | T ω ≤ ((n - 1 : ℕ) : WithTop ℕ)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    cases h : T ω with
    | top => simp
    | coe k =>
      simp only [← WithTop.coe_natCast, WithTop.coe_le_coe, WithTop.coe_lt_coe, Nat.cast_id]
      omega
  rw [hset]
  exact (hT.measurableSet_le (n - 1)).compl

/-- Independent mean-zero integrable random variables generate a martingale via partial sums
with respect to `seqNaturalFiltration`. -/
private theorem martingale_partialSum_of_iIndepFun [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hint : ∀ k, Integrable (X k) μ) (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0) :
    Martingale (fun n ω => ∑ j ∈ Finset.range n, X j ω) (seqNaturalFiltration X hX) μ := by
  let ℱ := seqNaturalFiltration X hX
  let M : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.range n, X j ω
  have h_adapt : StronglyAdapted ℱ M := by
    intro n
    have hsm : ∀ j ∈ Finset.range n, StronglyMeasurable[ℱ n] (X j) := by
      intro j hj
      have hlt : j < n := Finset.mem_range.mp hj
      have hle : MeasurableSpace.comap (X j) inferInstance ≤ ℱ n := by
        rw [seqNaturalFiltration_apply]
        exact le_iSup₂_of_le j hlt le_rfl
      exact (comap_measurable (X j)).mono hle le_rfl |>.stronglyMeasurable
    have hsum : M n = ∑ j ∈ Finset.range n, X j := by
      ext ω
      simp [M]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum (Finset.range n) hsm
  have h_int : ∀ n, Integrable (M n) μ := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hsucc : M (n + 1) = fun ω => M n ω + X n ω := by
        ext ω
        simp [M, Finset.sum_range_succ]
      rw [hsucc]
      exact ih.add (hint n)
  refine martingale_of_condExp_sub_eq_zero_nat h_adapt h_int fun n => ?_
  have hsub : M (n + 1) - M n = X n := by
    ext ω
    simp [M, Finset.sum_range_succ]
  rw [hsub]
  have hle₁ : MeasurableSpace.comap (X n) inferInstance ≤ m0 :=
    (hX n).comap_le
  have hle₂ : ℱ n ≤ m0 := ℱ.le n
  have hsm_n : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (X n) :=
    (comap_measurable (X n)).stronglyMeasurable
  have hind := indep_comap_seqNaturalFiltration hX hindep n
  filter_upwards [condExp_indep_eq hle₁ hle₂ hsm_n hind] with ω hω
  rw [hω, hmean n]
  rfl

/-- Conditional expectation of a measurable function of an independent increment `X n` given
`seqNaturalFiltration X hX n` is a.e. constant and equal to its unconditional integral. -/
private theorem condExp_comp_indep_seqNaturalFiltration [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    μ[fun ω => g (X n ω) | seqNaturalFiltration X hX n] =ᵐ[μ]
      fun _ => ∫ ω, g (X n ω) ∂μ := by
  have hle₁ : MeasurableSpace.comap (X n) inferInstance ≤ m0 := (hX n).comap_le
  have hle₂ : seqNaturalFiltration X hX n ≤ m0 := (seqNaturalFiltration X hX).le n
  have hsm : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (fun ω => g (X n ω)) :=
    (hg.comp (comap_measurable (X n))).stronglyMeasurable
  exact condExp_indep_eq hle₁ hle₂ hsm (indep_comap_seqNaturalFiltration hX hindep n)

/-- For an integer-valued process `M` and any real threshold `h ≥ 0`, the first exceedance time
`firstExceedTime M h` agrees almost everywhere with
`firstExceedTime M ((Nat.floor h : ℕ) : ℝ)`. -/
theorem firstExceedTime_ae_eq_floor_of_int {M : ℕ → Ω → ℝ}
    (hZ : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) {h : ℝ} (hh : 0 ≤ h) :
    firstExceedTime M h =ᵐ[μ] firstExceedTime M ((Nat.floor h : ℕ) : ℝ) := by
  filter_upwards [ae_all_iff.mpr hZ] with ω hω
  have hiff : ∀ j : ℕ, (1 ≤ j ∧ M j ω ∈ Set.Ioi h) ↔
      (1 ≤ j ∧ M j ω ∈ Set.Ioi ((Nat.floor h : ℕ) : ℝ)) := by
    intro j
    obtain ⟨k, hk⟩ := hω j
    simp only [Set.mem_Ioi, hk]
    refine and_congr_right fun _ =>
      ⟨fun hlt => lt_of_le_of_lt (Nat.floor_le hh) hlt, fun hlt => ?_⟩
    have hlt_z : (Nat.floor h : ℤ) < k := by exact_mod_cast hlt
    have hle_r : ((Nat.floor h : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show (Nat.floor h : ℤ) + 1 ≤ k by omega)
    exact lt_of_lt_of_le (Nat.lt_floor_add_one h) hle_r
  have hset : {i : ℕ | 1 ≤ i ∧ M i ω ∈ Set.Ioi h} =
      {i : ℕ | 1 ≤ i ∧ M i ω ∈ Set.Ioi ((Nat.floor h : ℕ) : ℝ)} := Set.ext hiff
  rw [firstExceedTime_apply, firstExceedTime_apply, hittingAfter_def, hittingAfter_def]
  dsimp only
  rw [hset]
  classical
  exact if_congr (exists_congr hiff) rfl rfl

private theorem ae_le_floor_of_int {X : Ω → ℝ} {h : ℝ}
    (hZ : ∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) (hle : ∀ᵐ ω ∂μ, X ω ≤ h) :
    ∀ᵐ ω ∂μ, X ω ≤ ((Nat.floor h : ℕ) : ℝ) := by
  filter_upwards [hZ, hle] with ω ⟨k, hk⟩ hleω
  rw [hk] at hleω ⊢
  have hlt_z : k < (Nat.floor h : ℤ) + 1 := by
    exact_mod_cast lt_of_le_of_lt hleω (Nat.lt_floor_add_one h)
  exact_mod_cast (show k ≤ (Nat.floor h : ℤ) by omega)

private theorem stoppedValue_congr_ae_of_ae_eq {M : ℕ → Ω → ℝ} {T₁ T₂ : Ω → WithTop ℕ} {C : ℝ}
    (hT : T₁ =ᵐ[μ] T₂)
    (h2 : IntegrableOn (stoppedValue M T₂) {ω | T₂ ω < ⊤} μ ∧
      ∫ ω in {ω | T₂ ω < ⊤}, stoppedValue M T₂ ω ∂μ = C * μ.real {ω | T₂ ω < ⊤}) :
    IntegrableOn (stoppedValue M T₁) {ω | T₁ ω < ⊤} μ ∧
      ∫ ω in {ω | T₁ ω < ⊤}, stoppedValue M T₁ ω ∂μ = C * μ.real {ω | T₁ ω < ⊤} := by
  have hset : ({ω | T₁ ω < ⊤} : Set Ω) =ᵐ[μ] {ω | T₂ ω < ⊤} := by
    filter_upwards [hT] with ω hω using by simp [hω]
  have hval : stoppedValue M T₁ =ᵐ[μ] stoppedValue M T₂ := by
    filter_upwards [hT] with ω hω using by simp [stoppedValue, hω]
  refine ⟨(h2.1.congr_set_ae hset).congr (ae_restrict_of_ae hval.symm), ?_⟩
  rw [setIntegral_congr_set hset, integral_congr_ae (ae_restrict_of_ae hval), h2.2,
    measureReal_congr hset]

/-! ### 1. Family 1: $C_1$ and $F_1$ (Skip-Free Upward Integer Martingales) -/

/-- A random variable `X` belongs to the family $C_1$ if `X` is integrable with mean zero,
integer-valued almost surely, bounded above by `+1` almost surely, and attains its maximum value
`+1` with strictly positive probability. -/
def MemC1 (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
    (∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) ∧
    (∀ᵐ ω ∂μ, X ω ≤ 1) ∧
    0 < μ.real {ω | X ω = 1}

theorem MemC1_def (X : Ω → ℝ) (μ : Measure Ω) :
    MemC1 X μ = (Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      (∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) ∧
      (∀ᵐ ω ∂μ, X ω ≤ 1) ∧
      0 < μ.real {ω | X ω = 1}) := by
  rfl

theorem memC1_iff {X : Ω → ℝ} :
    MemC1 X μ ↔ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      (∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) ∧
      (∀ᵐ ω ∂μ, X ω ≤ 1) ∧
      0 < μ.real {ω | X ω = 1} :=
  Iff.rfl

/-- For any random variable `X` in $C_1$, the positive event `{0 < X}` has strictly positive
measure and the set integral of `X` over `{0 < X}` equals `1 * μ.real {0 < X}`. -/
theorem setIntegral_pos_eq_of_memC1 {X : Ω → ℝ} (hC1 : MemC1 X μ) :
    0 < μ.real {ω | 0 < X ω} ∧
      ∫ ω in {ω | 0 < X ω}, X ω ∂μ = 1 * μ.real {ω | 0 < X ω} := by
  rcases hC1 with ⟨hX_int, -, hZ, hle, hpos⟩
  let X' := hX_int.aestronglyMeasurable.mk X
  have hX'_meas : Measurable X' := hX_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX_ae : X =ᵐ[μ] X' := hX_int.aestronglyMeasurable.ae_eq_mk
  have hpos_eq : ({ω | 0 < X ω} : Set Ω) =ᵐ[μ] {ω | X ω = 1} := by
    filter_upwards [hZ, hle] with ω ⟨k, hk⟩ h1
    simp only [hk] at h1 ⊢
    refine ⟨fun hlt => ?_, fun heq => by rw [heq]; norm_num⟩
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hlt
    have hk1 : k ≤ 1 := by exact_mod_cast h1
    exact_mod_cast (show k = 1 by omega)
  have hpos_mk : ({ω | 0 < X ω} : Set Ω) =ᵐ[μ] {ω | 0 < X' ω} := by
    filter_upwards [hX_ae] with ω hω using by simp [hω]
  refine ⟨by rwa [measureReal_congr hpos_eq], ?_⟩
  rw [setIntegral_congr_set hpos_mk,
    setIntegral_congr_ae (measurableSet_lt measurable_const hX'_meas)
      (by
        filter_upwards [hX_ae, hpos_eq] with ω hXω hpeq hmem
        exact hpeq.mp (by simpa [hXω] using hmem)),
    setIntegral_const, smul_eq_mul, mul_comm, measureReal_congr hpos_mk.symm]

/-- For any random variable `X` in $C_1$, the conditional expectation $E(X \mid X > 0)$ equals
`1`. -/
theorem condExp_pos_eq_one_of_memC1 {X : Ω → ℝ} (hC1 : MemC1 X μ) :
    (∫ ω in {ω | 0 < X ω}, X ω ∂μ) / μ.real {ω | 0 < X ω} = 1 := by
  obtain ⟨hpos, hint⟩ := setIntegral_pos_eq_of_memC1 hC1
  rw [hint, one_mul, div_self hpos.ne']

/-- If two integer-valued real numbers `x ≤ h` and `y > h` ($h \in \mathbb{N}$) satisfy
`y - x ≤ 1`, then `x = h` and `y = h + 1`. -/
theorem eq_and_add_one_of_int_crossing {x y : ℝ} {h : ℕ}
    (hx_int : ∃ k : ℤ, x = (k : ℝ)) (hy_int : ∃ k : ℤ, y = (k : ℝ))
    (hx_le : x ≤ (h : ℝ)) (hy_gt : (h : ℝ) < y) (hstep : y - x ≤ 1) :
    x = (h : ℝ) ∧ y = (h : ℝ) + 1 := by
  rcases hx_int with ⟨k₀, rfl⟩
  rcases hy_int with ⟨k₁, rfl⟩
  have h1 : k₀ ≤ (h : ℤ) := by exact_mod_cast hx_le
  have h2 : (h : ℤ) < k₁ := by exact_mod_cast hy_gt
  have h3 : k₁ - k₀ ≤ 1 := by exact_mod_cast hstep
  have hk₀ : k₀ = (h : ℤ) := by omega
  have hk₁ : k₁ = (h : ℤ) + 1 := by omega
  subst hk₀ hk₁
  exact ⟨by push_cast; rfl, by push_cast; rfl⟩

/-- A martingale `M` belongs to the family $F_1$ of Section 3.3 (`arXiv:2601.17175v2`,
`arXiv.tex:154–166`) if `M` is a mean-zero integer-valued martingale whose increments
`M (n + 1) - M n` are bounded above by `+1` almost surely. -/
def MemF1 (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
    (∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ 1)

theorem MemF1_def (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    MemF1 M ℱ μ = (Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
      (∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ 1)) := by
  rfl

theorem memF1_iff {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} :
    MemF1 M ℱ μ ↔ Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
      (∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ≤ 1) :=
  Iff.rfl

/-- Bridge lemma: partial sums of independent increments in $C_1$ form a martingale in $F_1$
with respect to `seqNaturalFiltration`. -/
theorem memF1_partialSum_of_memC1 [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hC1 : ∀ k, MemC1 (X k) μ) :
    MemF1 (fun n ω => ∑ j ∈ Finset.range n, X j ω) (seqNaturalFiltration X hX) μ := by
  refine ⟨martingale_partialSum_of_iIndepFun hX hindep (fun k => (hC1 k).1)
      (fun k => (hC1 k).2.1), by simp, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact Eventually.of_forall fun _ => ⟨0, by simp⟩
    | succ n ih =>
      filter_upwards [ih, (hC1 n).2.2.1] with ω ⟨k, hk⟩ ⟨m, hm⟩
      refine ⟨k + m, ?_⟩
      rw [Finset.sum_range_succ, hk, hm]
      push_cast
      rfl
  · intro n
    filter_upwards [(hC1 n).2.2.2.1] with ω hω
    simpa [Finset.sum_range_succ] using hω

/-- For a martingale `M` in $F_1$ with `M 0 ≤ h` a.s., at any crossing time `n ≥ 1` where
`firstExceedTime M h ω = n`, we have `M (n - 1) ω = h` and `M n ω = h + 1` almost everywhere. -/
theorem ae_eq_on_firstExceedTime_of_memF1
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hF1 : MemF1 M ℱ μ)
    {h : ℕ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ (h : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂μ, firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ) →
      M (n - 1) ω = (h : ℝ) ∧ M n ω = (h : ℝ) + 1 := by
  rcases hF1 with ⟨-, -, hint_Z, hstep⟩
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  filter_upwards [hM0, hint_Z (n - 1), hint_Z n, hstep (n - 1)] with ω h0 hZ_prev hZ_curr hst hT
  rw [hn_eq] at hst
  have hmem := (firstExceedTime_eq_coe_iff_mem_crossingEvent hn h0).mp hT
  rw [mem_crossingEvent] at hmem
  exact eq_and_add_one_of_int_crossing hZ_prev hZ_curr hmem.2.2 hmem.2.1 hst

/-- For a martingale `M` in $F_1$ with `M 0 ≤ h` a.s., the set integral of `M n` over
`{firstExceedTime M h = n}` equals `(h + 1) * μ.real {firstExceedTime M h = n}` for every
`n ≥ 1`. -/
theorem setIntegral_firstExceedTime_eq_of_memF1
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hF1 : MemF1 M ℱ μ)
    {h : ℕ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ (h : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω in {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)}, M n ω ∂μ =
      ((h : ℝ) + 1) * μ.real {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)} := by
  have hmeas : MeasurableSet {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)} :=
    measurableSet_setOf_firstExceedTime_eq_coe hF1.1.stronglyAdapted.adapted (h : ℝ) n
  have hae := ae_eq_on_firstExceedTime_of_memF1 hF1 hM0 hn
  rw [setIntegral_congr_ae hmeas (by filter_upwards [hae] with ω hω hmem using (hω hmem).2),
    setIntegral_const, smul_eq_mul, mul_comm]

/-- **Section 3.3, Family $F_1$ Overshoot Theorem** (`arXiv:2601.17175v2`, `arXiv.tex:154–166`):
for any martingale `M` in $F_1$ and any level `h : ℕ` with `M 0 ≤ h` almost surely,
$$\int_{\{T_h < \infty\}} M_{T_h} \, d\mu = (h + 1) \cdot \mu.\text{real}\{T_h < \infty\}.$$ -/
theorem integral_stoppedValue_firstExceedTime_of_memF1 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hF1 : MemF1 M ℱ μ)
    {h : ℕ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ (h : ℝ)) :
    IntegrableOn (stoppedValue M (firstExceedTime M (h : ℝ)))
        {ω | firstExceedTime M (h : ℝ) ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M (h : ℝ) ω < ⊤},
          stoppedValue M (firstExceedTime M (h : ℝ)) ω ∂μ =
        ((h : ℝ) + 1) * μ.real {ω | firstExceedTime M (h : ℝ) ω < ⊤} := by
  have hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)}, M n ω ∂μ =
        ((h : ℝ) + 1) * μ.real {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)} :=
    fun n hn => setIntegral_firstExceedTime_eq_of_memF1 hF1 hM0 hn
  refine ⟨(integral_stoppedValue_firstExceedTime_le hF1.1 (Nat.cast_nonneg h)
      (fun n hn => (hcond n hn).le)).1,
    integral_stoppedValue_firstExceedTime_eq hF1.1 (Nat.cast_nonneg h) hcond⟩

/-- Family $F_1$ overshoot theorem for any nonnegative real threshold `h : ℝ` using `Nat.floor h`:
`∫ ω in {T_h < ⊤}, M_{T_h} ∂μ = ((Nat.floor h : ℝ) + 1) * μ.real {T_h < ⊤}`. -/
theorem integral_stoppedValue_firstExceedTime_real_of_memF1 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hF1 : MemF1 M ℱ μ)
    {h : ℝ} (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) :
    IntegrableOn (stoppedValue M (firstExceedTime M h))
        {ω | firstExceedTime M h ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M h ω < ⊤},
          stoppedValue M (firstExceedTime M h) ω ∂μ =
        ((Nat.floor h : ℝ) + 1) * μ.real {ω | firstExceedTime M h ω < ⊤} :=
  stoppedValue_congr_ae_of_ae_eq (firstExceedTime_ae_eq_floor_of_int hF1.2.2.1 hh)
    (integral_stoppedValue_firstExceedTime_of_memF1 hF1 (ae_le_floor_of_int (hF1.2.2.1 0) hM0))

/-! ### 2. Family 2: $C(2, p)$ and $F(2, p)$ (Geometric Positive-Tail Integer Martingales) -/

/-- A random variable `X` belongs to the family $C(2, p)$ if `0 < p < 1`, `X` is integrable with
mean zero and integer-valued almost surely, and there exists `0 < c < 1 / p` such that
`P(X = k) = c * (1 - p) * p ^ k` for all integers `k ≥ 1`. -/
def MemC2 (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  0 < p ∧ p < 1 ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
    (∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) ∧
    ∃ c : ℝ, 0 < c ∧ c < 1 / p ∧
      ∀ k : ℕ, 1 ≤ k → μ.real {ω | X ω = (k : ℝ)} = c * (1 - p) * p ^ k

theorem MemC2_def (p : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    MemC2 p X μ = (0 < p ∧ p < 1 ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      (∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 / p ∧
        ∀ k : ℕ, 1 ≤ k → μ.real {ω | X ω = (k : ℝ)} = c * (1 - p) * p ^ k) := by
  rfl

theorem memC2_iff {p : ℝ} {X : Ω → ℝ} :
    MemC2 p X μ ↔ 0 < p ∧ p < 1 ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      (∀ᵐ ω ∂μ, ∃ k : ℤ, X ω = (k : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 / p ∧
        ∀ k : ℕ, 1 ≤ k → μ.real {ω | X ω = (k : ℝ)} = c * (1 - p) * p ^ k :=
  Iff.rfl

/-- Exact geometric tail probability sum for $C(2, p)$ increments crossing above level `h` from
an integer state `m ≤ h` (with gap `d = h - m ≥ 0`). -/
theorem hasSum_c2_tail_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ) (d : ℕ) :
    HasSum (fun k : ℕ => c * (1 - p) * p ^ (d + 1 + k)) (c * p ^ (d + 1)) := by
  have h1 : (fun k : ℕ => c * (1 - p) * p ^ (d + 1 + k)) =
      fun k : ℕ => (c * (1 - p) * p ^ (d + 1)) * p ^ k := by
    ext k
    rw [pow_add]
    ring
  rw [h1]
  have hgeom := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (c * (1 - p) * p ^ (d + 1))
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  convert hgeom using 1
  field_simp

theorem tsum_c2_tail_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ) (d : ℕ) :
    (∑' k : ℕ, c * (1 - p) * p ^ (d + 1 + k)) = c * p ^ (d + 1) :=
  (hasSum_c2_tail_prob hp0 hp1 c d).tsum_eq

/-- Exact geometric series overshoot sum for $C(2, p)$ increments crossing above level `h : ℕ`
from an integer level `m ≤ h`:
$$\sum_{k=0}^\infty (m + (h - m + 1 + k)) \cdot c(1 - p) p^{h - m + 1 + k}
  = \left(h + \frac{1}{1 - p}\right) c p^{h - m + 1}.$$ -/
theorem hasSum_c2_overshoot {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ)
    {m : ℤ} {h : ℕ} (hm : m ≤ (h : ℤ)) :
    HasSum (fun k : ℕ =>
        ((m : ℝ) + ((((h : ℤ) - m).toNat + 1 + k : ℕ) : ℝ)) *
          (c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k)))
      (((h : ℝ) + 1 / (1 - p)) * (c * p ^ (((h : ℤ) - m).toNat + 1))) := by
  set d : ℕ := ((h : ℤ) - m).toNat
  have hd_cast : (m : ℝ) + (d : ℝ) = (h : ℝ) := by
    have hd_int : m + (d : ℤ) = (h : ℤ) := by
      have hnonneg : 0 ≤ (h : ℤ) - m := sub_nonneg.mpr hm
      have htoNat : (d : ℤ) = (h : ℤ) - m := Int.toNat_of_nonneg hnonneg
      omega
    exact_mod_cast hd_int
  have hfun : (fun k : ℕ =>
      ((m : ℝ) + ((d + 1 + k : ℕ) : ℝ)) * (c * (1 - p) * p ^ (d + 1 + k))) =
      fun k : ℕ => (c * (1 - p) * p ^ (d + 1)) *
        (((h : ℝ) + 1) * p ^ k + (k : ℝ) * p ^ k) := by
    ext k
    push_cast
    rw [pow_add p (d + 1) k]
    linear_combination (c * (1 - p) * p ^ (d + 1) * p ^ k) * hd_cast
  rw [hfun]
  have hgeom1 : HasSum (fun k : ℕ => ((h : ℝ) + 1) * p ^ k) (((h : ℝ) + 1) * (1 - p)⁻¹) :=
    (hasSum_geometric_of_lt_one hp0.le hp1).mul_left ((h : ℝ) + 1)
  have hnorm : ‖p‖ < 1 := by
    rw [Real.norm_of_nonneg hp0.le]
    exact hp1
  have hgeom2 : HasSum (fun k : ℕ => (k : ℝ) * p ^ k) (p / (1 - p) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hcomb := (hgeom1.add hgeom2).mul_left (c * (1 - p) * p ^ (d + 1))
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  convert hcomb using 1
  field_simp
  ring

/-- The geometric series overshoot identity for $C(2, p)$:
$$\sum'_{k : \mathbb{N}} (m + (h - m + 1 + k)) c(1 - p) p^{h - m + 1 + k}
  = \left(h + \frac{1}{1 - p}\right) \sum'_{k : \mathbb{N}} c(1 - p) p^{h - m + 1 + k}.$$ -/
theorem tsum_c2_overshoot_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ)
    {m : ℤ} {h : ℕ} (hm : m ≤ (h : ℤ)) :
    (∑' k : ℕ, ((m : ℝ) + ((((h : ℤ) - m).toNat + 1 + k : ℕ) : ℝ)) *
        (c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k))) =
      ((h : ℝ) + 1 / (1 - p)) *
        ∑' k : ℕ, c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k) := by
  rw [(hasSum_c2_overshoot hp0 hp1 c hm).tsum_eq,
    tsum_c2_tail_prob hp0 hp1 c ((h : ℤ) - m).toNat]

/-- For any random variable `X` in $C(2, p)$ and `k : ℕ`, the tail event `{k < X}` has strictly
positive measure and the set integral of `X` over `{k < X}` equals
`(k + 1 / (1 - p)) * μ.real {k < X}`. -/
theorem setIntegral_gt_nat_eq_of_memC2 [IsFiniteMeasure μ] {p : ℝ} {X : Ω → ℝ}
    (hC2 : MemC2 p X μ) (k : ℕ) :
    0 < μ.real {ω | (k : ℝ) < X ω} ∧
      ∫ ω in {ω | (k : ℝ) < X ω}, X ω ∂μ =
        ((k : ℝ) + 1 / (1 - p)) * μ.real {ω | (k : ℝ) < X ω} := by
  rcases hC2 with ⟨hp0, hp1, hX_int, -, hZ, c, hc0, -, htail⟩
  let X' := hX_int.aestronglyMeasurable.mk X
  have hX'_meas : Measurable X' := hX_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX_ae : X =ᵐ[μ] X' := hX_int.aestronglyMeasurable.ae_eq_mk
  let S : ℕ → Set Ω := fun j => {ω | X' ω = ((k + 1 + j : ℕ) : ℝ)}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j =>
    measurableSet_eq_fun hX'_meas measurable_const
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij => Set.disjoint_iff.mpr fun ω ⟨hi, hj⟩ =>
    hij (by have := Nat.cast_injective (hi.symm.trans hj); omega)
  have h_ae_eq : ({ω | (k : ℝ) < X ω} : Set Ω) =ᵐ[μ] ⋃ j : ℕ, S j := by
    filter_upwards [hX_ae, hZ] with ω hXω ⟨m, hm⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, ← hXω, hm]
    refine ⟨fun hlt => ?_, fun ⟨j, hj⟩ => ?_⟩
    · have hgt : (k : ℤ) < m := by exact_mod_cast hlt
      refine ⟨(m - (k : ℤ) - 1).toNat, ?_⟩
      exact_mod_cast (show m = ((k + 1 + (m - k - 1).toNat : ℕ) : ℤ) by omega)
    · rw [hj]; exact_mod_cast (show k < k + 1 + j by omega)
  have h_term_meas : ∀ j : ℕ, μ.real (S j) = c * (1 - p) * p ^ (k + 1 + j) := fun j => by
    have hSj : S j =ᵐ[μ] {ω | X ω = ((k + 1 + j : ℕ) : ℝ)} := by
      filter_upwards [hX_ae] with ω hω using by simp [S, hω]
    rw [measureReal_congr hSj, htail (k + 1 + j) (by omega)]
  have h_term_int : ∀ j : ℕ,
      ∫ ω in S j, X ω ∂μ = ((k + 1 + j : ℕ) : ℝ) * (c * (1 - p) * p ^ (k + 1 + j)) := fun j => by
    rw [setIntegral_congr_ae (hS_meas j)
        (by filter_upwards [hX_ae] with ω hω hmem using hω.trans hmem),
      setIntegral_const, smul_eq_mul, mul_comm, h_term_meas j]
  have h_meas_eq : μ.real {ω | (k : ℝ) < X ω} = c * p ^ (k + 1) := by
    rw [measureReal_congr h_ae_eq, ← (hasSum_measureReal_iUnion (μ := μ) hS_meas hS_disj).tsum_eq]
    simp_rw [h_term_meas]
    exact tsum_c2_tail_prob hp0 hp1 c k
  refine ⟨by rw [h_meas_eq]; positivity, ?_⟩
  rw [setIntegral_congr_set h_ae_eq,
    ← (hasSum_integral_iUnion hS_meas hS_disj hX_int.integrableOn).tsum_eq,
    measureReal_congr h_ae_eq,
    ← (hasSum_measureReal_iUnion (μ := μ) hS_meas hS_disj).tsum_eq]
  simp_rw [h_term_int, h_term_meas]
  simpa only [sub_zero, Int.toNat_natCast, Int.cast_zero, zero_add] using
    tsum_c2_overshoot_eq hp0 hp1 c (Int.natCast_nonneg k)

/-- For any random variable `X` in $C(2, p)$ and `k : ℕ`, the conditional expectation
$E(X \mid X > k)$ equals `k + 1 / (1 - p)`. -/
theorem condExp_gt_nat_eq_of_memC2 [IsFiniteMeasure μ] {p : ℝ} {X : Ω → ℝ}
    (hC2 : MemC2 p X μ) (k : ℕ) :
    (∫ ω in {ω | (k : ℝ) < X ω}, X ω ∂μ) / μ.real {ω | (k : ℝ) < X ω} =
      (k : ℝ) + 1 / (1 - p) := by
  obtain ⟨hpos, hint⟩ := setIntegral_gt_nat_eq_of_memC2 hC2 k
  rw [hint, mul_div_cancel_right₀ _ hpos.ne']

/-- Refutation of the printed formula `k + p / (1 - p)` for $C(2, p)$: for every random variable
`X` in $C(2, p)$ and every `k : ℕ`, the conditional expectation $E(X \mid X > k)$ strictly differs
from `k + p / (1 - p)`. -/
theorem condExp_gt_nat_ne_v2_formula_of_memC2 [IsFiniteMeasure μ] {p : ℝ} {X : Ω → ℝ}
    (hC2 : MemC2 p X μ) (k : ℕ) :
    (∫ ω in {ω | (k : ℝ) < X ω}, X ω ∂μ) / μ.real {ω | (k : ℝ) < X ω} ≠
      (k : ℝ) + p / (1 - p) := by
  rw [condExp_gt_nat_eq_of_memC2 hC2 k]
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hC2.2.1.ne'
  have hdiff : ((k : ℝ) + 1 / (1 - p)) - ((k : ℝ) + p / (1 - p)) = 1 := by field_simp; ring
  linarith

/-- A martingale `M` belongs to the family $F(2, p)$ if `0 < p < 1`, `M` is a mean-zero
integer-valued martingale, and at every time `n` the conditional positive tail of the increment
`M (n + 1) - M n` given `ℱ n` is geometric:
`μ[{M (n + 1) - M n = k}.indicator 1 | ℱ n] =ᵐ[μ] fun ω ↦ C ω * (1 - p) * p ^ k` for all
integers `k ≥ 1`, for some `ℱ n`-measurable `C` with `0 < C < 1 / p` a.s. -/
def MemF2 (p : ℝ) (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  0 < p ∧ p < 1 ∧ Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
    (∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) ∧
    ∀ n : ℕ, ∃ C : Ω → ℝ, StronglyMeasurable[ℱ n] C ∧
      (∀ᵐ ω ∂μ, 0 < C ω ∧ C ω < 1 / p) ∧
      ∀ k : ℕ, 1 ≤ k →
        μ[{ω | M (n + 1) ω - M n ω = (k : ℝ)}.indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
          fun ω => C ω * (1 - p) * p ^ k

theorem MemF2_def (p : ℝ) (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    MemF2 p M ℱ μ = (0 < p ∧ p < 1 ∧ Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
      (∀ n : ℕ, ∀ᵐ ω ∂μ, ∃ k : ℤ, M n ω = (k : ℝ)) ∧
      ∀ n : ℕ, ∃ C : Ω → ℝ, StronglyMeasurable[ℱ n] C ∧
        (∀ᵐ ω ∂μ, 0 < C ω ∧ C ω < 1 / p) ∧
        ∀ k : ℕ, 1 ≤ k →
          μ[{ω | M (n + 1) ω - M n ω = (k : ℝ)}.indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
            fun ω => C ω * (1 - p) * p ^ k) := by
  rfl

/-- Bridge lemma: partial sums of independent increments in $C(2, p)$ form a martingale in
$F(2, p)$ with respect to `seqNaturalFiltration`. -/
theorem memF2_partialSum_of_memC2 [IsProbabilityMeasure μ] {p : ℝ}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hC2 : ∀ k, MemC2 p (X k) μ) :
    MemF2 p (fun n ω => ∑ j ∈ Finset.range n, X j ω) (seqNaturalFiltration X hX) μ := by
  have hp0 : 0 < p := (hC2 0).1
  have hp1 : p < 1 := (hC2 0).2.1
  refine ⟨hp0, hp1,
    martingale_partialSum_of_iIndepFun hX hindep (fun k => (hC2 k).2.2.1)
      (fun k => (hC2 k).2.2.2.1),
    by simp, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact Eventually.of_forall fun _ => ⟨0, by simp⟩
    | succ n ih =>
      filter_upwards [ih, (hC2 n).2.2.2.2.1] with ω ⟨k, hk⟩ ⟨m, hm⟩
      refine ⟨k + m, ?_⟩
      rw [Finset.sum_range_succ, hk, hm]
      push_cast
      rfl
  · intro n
    obtain ⟨c, hc0, hc1, htail⟩ := (hC2 n).2.2.2.2.2
    refine ⟨fun _ => c, stronglyMeasurable_const, Eventually.of_forall fun _ => ⟨hc0, hc1⟩, ?_⟩
    intro k hk
    have hfun : {ω | (∑ j ∈ Finset.range (n + 1), X j ω) - (∑ j ∈ Finset.range n, X j ω) =
        (k : ℝ)}.indicator (fun _ => (1 : ℝ)) =
        fun ω => ({(k : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) (X n ω) := by
      ext ω
      simp [Finset.sum_range_succ, Set.indicator]
    rw [hfun]
    have hg : Measurable (({(k : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator (measurableSet_singleton _)
    filter_upwards [condExp_comp_indep_seqNaturalFiltration hX hindep n hg] with ω hω
    rw [hω]
    have hint_ind :
        ∫ ω', ({(k : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) (X n ω') ∂μ =
          μ.real {ω' | X n ω' = (k : ℝ)} := by
      have hpre : (fun ω' => ({(k : ℝ)} : Set ℝ).indicator (fun _ => (1 : ℝ)) (X n ω')) =
          {ω' | X n ω' = (k : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
        ext ω'
        simp [Set.indicator]
      rw [hpre, integral_indicator_const _ (measurableSet_eq_fun (hX n) measurable_const),
        smul_eq_mul, mul_one]
    rw [hint_ind, htail k hk]

/-- Integrating the conditional geometric tail of `MemF2` over any `ℱ (n - 1)`-measurable set `A`
yields `μ.real (A ∩ {M n - M (n - 1) = k}) = (∫ ω in A, C ω ∂μ) * (1 - p) * p ^ k`. -/
private theorem measureReal_inter_eq_of_memF2 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hF2 : MemF2 p M ℱ μ) {n : ℕ} (hn : 1 ≤ n) {A : Set Ω} (hA : MeasurableSet[ℱ (n - 1)] A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, 1 ≤ k →
      μ.real (A ∩ {ω | M n ω - M (n - 1) ω = (k : ℝ)}) = c * (1 - p) * p ^ k := by
  rcases hF2 with ⟨hp0, -, hM, -, -, hcond⟩
  obtain ⟨C, hC_sm, hC_bdd, hC_eq⟩ := hcond (n - 1)
  have hC_int : Integrable C μ := by
    refine Integrable.of_bound (hC_sm.mono (ℱ.le (n - 1))).aestronglyMeasurable (1 / p) ?_
    filter_upwards [hC_bdd] with ω ⟨h0, h1⟩
    rw [Real.norm_of_nonneg h0.le]
    exact h1.le
  have hM_meas : ∀ i, Measurable (M i) := fun i =>
    (hM.stronglyMeasurable i).measurable.mono (ℱ.le i) le_rfl
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  refine ⟨∫ ω in A, C ω ∂μ, ?_, ?_⟩
  · refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [hC_bdd] with ω ⟨h0, _⟩
    exact h0.le
  · intro k hk
    have hset : MeasurableSet {ω | M n ω - M (n - 1) ω = (k : ℝ)} :=
      measurableSet_eq_fun ((hM_meas n).sub (hM_meas (n - 1))) measurable_const
    have hint_ind :
        Integrable ({ω | M n ω - M (n - 1) ω = (k : ℝ)}.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hset
    have hce := setIntegral_condExp (ℱ.le (n - 1)) hint_ind hA
    have h1 :
        ∫ ω in A, {ω | M n ω - M (n - 1) ω = (k : ℝ)}.indicator (fun _ => (1 : ℝ)) ω ∂μ =
          μ.real (A ∩ {ω | M n ω - M (n - 1) ω = (k : ℝ)}) := by
      rw [setIntegral_indicator hset, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]
    have hC_k :
        μ[{ω | M n ω - M (n - 1) ω = (k : ℝ)}.indicator (fun _ => (1 : ℝ)) | ℱ (n - 1)] =ᵐ[μ]
          fun ω => C ω * (1 - p) * p ^ k := by
      simpa only [hn_eq] using hC_eq k hk
    have h2 :
        ∫ ω in A,
            μ[{ω | M n ω - M (n - 1) ω = (k : ℝ)}.indicator (fun _ => (1 : ℝ)) | ℱ (n - 1)] ω ∂μ =
          (∫ ω in A, C ω ∂μ) * (1 - p) * p ^ k := by
      rw [setIntegral_congr_ae (ℱ.le (n - 1) A hA)
        (by filter_upwards [hC_k] with ω hω _ using hω),
        integral_mul_const, integral_mul_const]
    linarith

/-- On each pre-crossing fiber `{firstExceedTime M h ≥ n, M_{n-1} = m, M_n > h}` ($m \le h$) of a
martingale `M` in $F(2, p)$, the expected value of `M_n` equals `(h + 1 / (1 - p))` times the
measure of the fiber. -/
theorem setIntegral_fiber_eq_of_memF2 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hF2 : MemF2 p M ℱ μ) {h : ℕ} {n : ℕ} (hn : 1 ≤ n) {m : ℤ} (hm : m ≤ (h : ℤ)) :
    ∫ ω in {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω ∧
        M (n - 1) ω = (m : ℝ) ∧ (h : ℝ) < M n ω}, M n ω ∂μ =
      ((h : ℝ) + 1 / (1 - p)) *
        μ.real {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω ∧
          M (n - 1) ω = (m : ℝ) ∧ (h : ℝ) < M n ω} := by
  have hM := hF2.2.2.1
  have hp0 := hF2.1
  have hp1 := hF2.2.1
  have hZ := hF2.2.2.2.2.1
  have hST : IsStoppingTime ℱ (firstExceedTime M (h : ℝ)) :=
    isStoppingTime_firstExceedTime hM.stronglyAdapted.adapted (h : ℝ)
  let A : Set Ω := {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω ∧ M (n - 1) ω = (m : ℝ)}
  have hA_meas_pred : MeasurableSet[ℱ (n - 1)] A := by
    have h1 : MeasurableSet[ℱ (n - 1)] {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω} :=
      measurableSet_ge_pred_of_isStoppingTime hST hn
    have h2 : MeasurableSet[ℱ (n - 1)] {ω | M (n - 1) ω = (m : ℝ)} :=
      measurableSet_eq_fun (m := ℱ (n - 1))
        (hM.stronglyMeasurable (n - 1)).measurable measurable_const
    exact h1.inter h2
  obtain ⟨c, -, hc⟩ := measureReal_inter_eq_of_memF2 hF2 hn hA_meas_pred
  set d : ℕ := ((h : ℤ) - m).toNat
  have hd_int : m + (d : ℤ) = (h : ℤ) := by
    have hnonneg : 0 ≤ (h : ℤ) - m := sub_nonneg.mpr hm
    have htoNat : (d : ℤ) = (h : ℤ) - m := Int.toNat_of_nonneg hnonneg
    omega
  let B : Set Ω := {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω ∧
    M (n - 1) ω = (m : ℝ) ∧ (h : ℝ) < M n ω}
  let S : ℕ → Set Ω := fun k => {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω ∧
    M (n - 1) ω = (m : ℝ) ∧ M n ω - M (n - 1) ω = ((d + 1 + k : ℕ) : ℝ)}
  have hM_meas : ∀ i, Measurable (M i) := fun i =>
    (hM.stronglyMeasurable i).measurable.mono (ℱ.le i) le_rfl
  have hT_ge_meas : MeasurableSet {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω} :=
    ℱ.le n _ (hST.measurableSet_ge n)
  have hS_meas : ∀ k, MeasurableSet (S k) := by
    intro k
    exact hT_ge_meas.inter
      ((measurableSet_eq_fun (hM_meas (n - 1)) measurable_const).inter
        (measurableSet_eq_fun ((hM_meas n).sub (hM_meas (n - 1))) measurable_const))
  have hS_disj : Pairwise (Disjoint on S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    rw [Set.disjoint_iff]
    intro ω ⟨hi, hj⟩
    have heq : ((d + 1 + i : ℕ) : ℝ) = ((d + 1 + j : ℕ) : ℝ) := hi.2.2.symm.trans hj.2.2
    have heq' : d + 1 + i = d + 1 + j := Nat.cast_injective heq
    exact hij (by omega)
  have hB_ae_eq : B =ᵐ[μ] ⋃ k : ℕ, S k := by
    filter_upwards [hZ n] with ω ⟨k₁, hk₁⟩
    simp only [B, S, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hk₁] at h3
      have hgt : (h : ℤ) < k₁ := by exact_mod_cast h3
      have hge : d + 1 ≤ (k₁ - m).toNat := by omega
      refine ⟨(k₁ - m).toNat - (d + 1), h1, h2, ?_⟩
      rw [hk₁, h2]
      exact_mod_cast (show k₁ - m = ((d + 1 + ((k₁ - m).toNat - (d + 1)) : ℕ) : ℤ) by omega)
    · rintro ⟨k, h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      have h4 : M n ω = (m : ℝ) + ((d + 1 + k : ℕ) : ℝ) := by linarith
      rw [h4]
      exact_mod_cast (show (h : ℤ) < m + ((d + 1 + k : ℕ) : ℤ) by omega)
  have hS_eq_inter : ∀ k : ℕ,
      S k = A ∩ {ω | M n ω - M (n - 1) ω = ((d + 1 + k : ℕ) : ℝ)} := fun k => by
    ext ω; simp [S, A, and_assoc]
  have h_int_sum := hasSum_integral_iUnion hS_meas hS_disj (hM.integrable n).integrableOn
  have h_meas_sum := hasSum_measureReal_iUnion (μ := μ) hS_meas hS_disj
  have h_term_meas : ∀ k : ℕ, μ.real (S k) = c * (1 - p) * p ^ (d + 1 + k) := fun k => by
    rw [hS_eq_inter k]; exact hc (d + 1 + k) (by omega)
  have h_term_int : ∀ k : ℕ,
      ∫ ω in S k, M n ω ∂μ =
        ((m : ℝ) + ((d + 1 + k : ℕ) : ℝ)) * (c * (1 - p) * p ^ (d + 1 + k)) := fun k => by
    rw [setIntegral_congr_fun (hS_meas k)
        (fun ω hω => show M n ω = (m : ℝ) + ((d + 1 + k : ℕ) : ℝ) by linarith [hω.2.1, hω.2.2]),
      setIntegral_const, smul_eq_mul, mul_comm, h_term_meas k]
  rw [setIntegral_congr_set hB_ae_eq, measureReal_congr hB_ae_eq,
    ← h_int_sum.tsum_eq, ← h_meas_sum.tsum_eq]
  simp_rw [h_term_int, h_term_meas]
  exact tsum_c2_overshoot_eq hp0 hp1 c hm

/-- For a martingale `M` in $F(2, p)$ and any level `h : ℕ` with `M 0 ≤ h` a.s., the set integral
of `M n` over `{firstExceedTime M h = n}` equals
`(h + 1 / (1 - p)) * μ.real {firstExceedTime M h = n}` for every `n ≥ 1`. -/
theorem setIntegral_firstExceedTime_eq_of_memF2 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hF2 : MemF2 p M ℱ μ) {h : ℕ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ (h : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω in {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)}, M n ω ∂μ =
      ((h : ℝ) + 1 / (1 - p)) *
        μ.real {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)} := by
  let F : ℕ → Set Ω := fun j =>
    {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω ∧
      M (n - 1) ω = (((h : ℤ) - (j : ℤ) : ℤ) : ℝ) ∧ (h : ℝ) < M n ω}
  have hM_meas : ∀ i, Measurable (M i) := fun i =>
    (hF2.2.2.1.stronglyMeasurable i).measurable.mono (ℱ.le i) le_rfl
  have hST : IsStoppingTime ℱ (firstExceedTime M (h : ℝ)) :=
    isStoppingTime_firstExceedTime hF2.2.2.1.stronglyAdapted.adapted (h : ℝ)
  have hT_ge_meas : MeasurableSet {ω | (n : WithTop ℕ) ≤ firstExceedTime M (h : ℝ) ω} :=
    ℱ.le n _ (hST.measurableSet_ge n)
  have hF_meas : ∀ j, MeasurableSet (F j) := fun j => hT_ge_meas.inter
    ((measurableSet_eq_fun (hM_meas (n - 1)) measurable_const).inter
      (measurableSet_lt measurable_const (hM_meas n)))
  have hF_disj : Pairwise (Disjoint on F) :=
    fun i j hij => Set.disjoint_iff.mpr fun ω ⟨hi, hj⟩ => by
    have heq : (((h : ℤ) - (i : ℤ) : ℤ) : ℝ) = (((h : ℤ) - (j : ℤ) : ℤ) : ℝ) :=
      hi.2.1.symm.trans hj.2.1
    have heq_int : (h : ℤ) - (i : ℤ) = (h : ℤ) - (j : ℤ) := by exact_mod_cast heq
    exact hij (by omega)
  have h_ae_eq :
      ({ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ] ⋃ j : ℕ, F j := by
    filter_upwards [hM0, hF2.2.2.2.2.1 (n - 1)] with ω h0 ⟨k₀, hk₀⟩
    simp only [F, Set.mem_ofPred_eq, firstExceedTime_eq_coe_iff_mem_crossingEvent hn h0,
      mem_crossingEvent, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hk₀] at h3
      have hle : k₀ ≤ (h : ℤ) := by exact_mod_cast h3
      refine ⟨((h : ℤ) - k₀).toNat, h1, ?_, h2⟩
      rw [hk₀]
      have hsub : k₀ = (h : ℤ) - (((h : ℤ) - k₀).toNat : ℤ) := by omega
      exact_mod_cast hsub
    · rintro ⟨j, h1, h2, h3⟩
      refine ⟨h1, h3, ?_⟩
      rw [h2]
      have hle : (h : ℤ) - (j : ℤ) ≤ (h : ℤ) := by omega
      exact_mod_cast hle
  have h_int_union : IntegrableOn (M n) (⋃ j : ℕ, F j) μ :=
    (hF2.2.2.1.integrable n).integrableOn
  have h_int_sum := hasSum_integral_iUnion hF_meas hF_disj h_int_union
  have h_meas_sum :=
    (hasSum_measureReal_iUnion (μ := μ) hF_meas hF_disj).mul_left ((h : ℝ) + 1 / (1 - p))
  rw [setIntegral_congr_set h_ae_eq, measureReal_congr h_ae_eq]
  refine h_int_sum.unique ?_
  convert h_meas_sum using 1
  ext j
  exact setIntegral_fiber_eq_of_memF2 hF2 hn (by omega : (h : ℤ) - (j : ℤ) ≤ (h : ℤ))

/-- **Section 3.3, Family $F(2, p)$ Overshoot Theorem** (`arXiv:2601.17175v2`,
`arXiv.tex:154–166`): for any martingale `M` in $F(2, p)$ and any level `h : ℕ` with `M 0 ≤ h`
almost surely,
$$\int_{\{T_h < \infty\}} M_{T_h} \, d\mu =
  \left(h + \frac{1}{1 - p}\right) \mu.\text{real}\{T_h < \infty\}.$$ -/
theorem integral_stoppedValue_firstExceedTime_of_memF2 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hF2 : MemF2 p M ℱ μ) {h : ℕ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ (h : ℝ)) :
    IntegrableOn (stoppedValue M (firstExceedTime M (h : ℝ)))
        {ω | firstExceedTime M (h : ℝ) ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M (h : ℝ) ω < ⊤},
          stoppedValue M (firstExceedTime M (h : ℝ)) ω ∂μ =
        ((h : ℝ) + 1 / (1 - p)) * μ.real {ω | firstExceedTime M (h : ℝ) ω < ⊤} := by
  have hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)}, M n ω ∂μ =
        ((h : ℝ) + 1 / (1 - p)) *
          μ.real {ω | firstExceedTime M (h : ℝ) ω = (n : WithTop ℕ)} :=
    fun n hn => setIntegral_firstExceedTime_eq_of_memF2 hF2 hM0 hn
  refine ⟨(integral_stoppedValue_firstExceedTime_le hF2.2.2.1 (Nat.cast_nonneg h)
      (fun n hn => (hcond n hn).le)).1,
    integral_stoppedValue_firstExceedTime_eq hF2.2.2.1 (Nat.cast_nonneg h) hcond⟩

/-- Family $F(2, p)$ overshoot theorem for any nonnegative real threshold `h : ℝ` using
`Nat.floor h`:
`∫ ω in {T_h < ⊤}, M_{T_h} ∂μ = ((Nat.floor h : ℝ) + 1 / (1 - p)) * μ.real {T_h < ⊤}`. -/
theorem integral_stoppedValue_firstExceedTime_real_of_memF2 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hF2 : MemF2 p M ℱ μ) {h : ℝ} (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) :
    IntegrableOn (stoppedValue M (firstExceedTime M h))
        {ω | firstExceedTime M h ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M h ω < ⊤},
          stoppedValue M (firstExceedTime M h) ω ∂μ =
        ((Nat.floor h : ℝ) + 1 / (1 - p)) * μ.real {ω | firstExceedTime M h ω < ⊤} :=
  stoppedValue_congr_ae_of_ae_eq (firstExceedTime_ae_eq_floor_of_int hF2.2.2.2.2.1 hh)
    (integral_stoppedValue_firstExceedTime_of_memF2 hF2
      (ae_le_floor_of_int (hF2.2.2.2.2.1 0) hM0))

/-- The parameter-swapped geometric family $F_{\mathrm{swap}}(2, p) := F(2, 1 - p)$ whose positive
increment tail is $c p (1 - p)^k$ for $k \ge 1$ (decay ratio $1 - p$ and success parameter $p$). -/
def MemF2Swapped (p : ℝ) (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  MemF2 (1 - p) M ℱ μ

theorem MemF2Swapped_def (p : ℝ) (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    MemF2Swapped p M ℱ μ = MemF2 (1 - p) M ℱ μ := by
  rfl

/-- Under the parameter-swapped geometric tail $c p (1 - p)^k$ (`MemF2Swapped p`), the expected
stopped value equals $(h + 1 / p) P(T_h < \infty)$. -/
theorem integral_stoppedValue_firstExceedTime_of_memF2Swapped [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {p : ℝ}
    (hF2 : MemF2Swapped p M ℱ μ) {h : ℕ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ (h : ℝ)) :
    IntegrableOn (stoppedValue M (firstExceedTime M (h : ℝ)))
        {ω | firstExceedTime M (h : ℝ) ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M (h : ℝ) ω < ⊤},
          stoppedValue M (firstExceedTime M (h : ℝ)) ω ∂μ =
        ((h : ℝ) + 1 / p) * μ.real {ω | firstExceedTime M (h : ℝ) ω < ⊤} := by
  have h1 := integral_stoppedValue_firstExceedTime_of_memF2 hF2 hM0
  simpa [sub_sub_cancel] using h1

/-- Counterexample against the formula $(h + p / (1 - p)) P(X > h)$: under the verbatim positive
tail $P(X = k) = c(1 - p) p^k$ ($k \ge 1$) of $C(2, p)$ with $p = 1/3$, $c = 1 \in (0, 1/p)$, and
$h = 0$ ($m = 0$), the exact expected post-crossing value is $\frac{1}{1 - p} P(X > 0) = \frac{1}{2}
\neq \frac{1}{6} = \frac{p}{1 - p} P(X > 0)$. -/
theorem c2_verbatim_tail_ne_v2_formula :
    let p : ℝ := 1 / 3
    let c : ℝ := 1
    let h : ℕ := 0
    let m : ℤ := 0
    0 < p ∧ p < 1 ∧ 0 < c ∧ c < 1 / p ∧
      (∑' k : ℕ, c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k)) = 1 / 3 ∧
      (∑' k : ℕ, ((m : ℝ) + ((((h : ℤ) - m).toNat + 1 + k : ℕ) : ℝ)) *
          (c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k))) =
        ((h : ℝ) + 1 / (1 - p)) *
          (∑' k : ℕ, c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k)) ∧
      (∑' k : ℕ, ((m : ℝ) + ((((h : ℤ) - m).toNat + 1 + k : ℕ) : ℝ)) *
          (c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k))) ≠
        ((h : ℝ) + p / (1 - p)) *
          (∑' k : ℕ, c * (1 - p) * p ^ (((h : ℤ) - m).toNat + 1 + k)) := by
  dsimp only
  have hp0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) < 1 := by norm_num
  have htail := tsum_c2_tail_prob hp0 hp1 1 (((0 : ℕ) : ℤ) - (0 : ℤ)).toNat
  have hover := tsum_c2_overshoot_eq hp0 hp1 1 (le_rfl : (0 : ℤ) ≤ ((0 : ℕ) : ℤ))
  refine ⟨hp0, hp1, by norm_num, by norm_num, by simpa using htail, hover, ?_⟩
  rw [hover, htail]; norm_num

/-! ### 3. Family 3: $C(3, a)$ and $F(3, a)$ (Exponential Right-Tail Martingales) -/

/-- A random variable `X` belongs to the family $C(3, a)$ if `0 < a`, `X` is integrable with mean
zero, and there exists `0 < c < 1` such that `P(X > y) = c * exp(-a * y)` for all `y > 0`. -/
def MemC3 (a : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  0 < a ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ y : ℝ, 0 < y → μ.real {ω | y < X ω} = c * Real.exp (-a * y)

theorem MemC3_def (a : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    MemC3 a X μ = (0 < a ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ y : ℝ, 0 < y → μ.real {ω | y < X ω} = c * Real.exp (-a * y)) := by
  rfl

theorem memC3_iff {a : ℝ} {X : Ω → ℝ} :
    MemC3 a X μ ↔ 0 < a ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        ∀ y : ℝ, 0 < y → μ.real {ω | y < X ω} = c * Real.exp (-a * y) :=
  Iff.rfl

private theorem setIntegral_eq_of_exp_excess_tail [IsFiniteMeasure μ] {a y : ℝ} (ha : 0 < a)
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_int : Integrable X μ)
    {E : Set Ω} (hE_meas : MeasurableSet E) (hE_gt : ∀ ω ∈ E, y < X ω)
    (h_tail : ∀ t : ℝ, 0 < t →
      μ.real (E ∩ {ω | t < X ω - y}) = Real.exp (-a * t) * μ.real E) :
    ∫ ω in E, X ω ∂μ = (y + 1 / a) * μ.real E := by
  have hf_nn : 0 ≤ᵐ[μ.restrict E] (fun ω => X ω - y) :=
    ae_restrict_of_forall_mem hE_meas fun ω hω => sub_nonneg.mpr (hE_gt ω hω).le
  have hf_mble : AEMeasurable (fun ω => X ω - y) (μ.restrict E) :=
    (hX_meas.sub measurable_const).aemeasurable
  have h_lintegral :
      ∫⁻ ω in E, ENNReal.ofReal (X ω - y) ∂μ = ENNReal.ofReal ((1 / a) * μ.real E) := by
    rw [lintegral_eq_lintegral_meas_lt (μ.restrict E) hf_nn hf_mble]
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), (μ.restrict E) {ω | t < X ω - y} =
        ENNReal.ofReal (Real.exp (-a * t)) * ENNReal.ofReal (μ.real E) := fun t ht => by
      have hset_t : MeasurableSet {ω | t < X ω - y} :=
        measurableSet_lt measurable_const (hX_meas.sub measurable_const)
      rw [Measure.restrict_apply hset_t, Set.inter_comm,
        ← ENNReal.ofReal_toReal (measure_ne_top μ (E ∩ {ω | t < X ω - y})),
        ← Measure.real, h_tail t ht, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hmeas_exp : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-a * t))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-a)))
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_mul_const _ hmeas_exp]
    have hexp_lint :
        (∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-a * t))) = ENNReal.ofReal (1 / a) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le),
        integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
      congr 1; have hne : a ≠ 0 := ha.ne'; simp only [mul_zero, Real.exp_zero]; field_simp
    rw [hexp_lint, ← ENNReal.ofReal_mul (by positivity)]
  have h_excess : ∫ ω in E, (X ω - y) ∂μ = (1 / a) * μ.real E := by
    rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_mble.aestronglyMeasurable, h_lintegral,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) measureReal_nonneg)]
  have h_split : ∫ ω in E, (X ω - y) ∂μ = (∫ ω in E, X ω ∂μ) - y * μ.real E := by
    rw [integral_sub hX_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul, mul_comm]
  linarith

/-- For any random variable `X` in $C(3, a)$ and any threshold `y ≥ 0`, the tail event `{y < X}`
has strictly positive measure and the set integral of `X` over `{y < X}` equals
`(y + 1 / a) * μ.real {y < X}`. -/
theorem setIntegral_gt_eq_of_memC3 [IsFiniteMeasure μ] {a : ℝ} {X : Ω → ℝ}
    (hC3 : MemC3 a X μ) {y : ℝ} (hy : 0 ≤ y) :
    0 < μ.real {ω | y < X ω} ∧
      ∫ ω in {ω | y < X ω}, X ω ∂μ = (y + 1 / a) * μ.real {ω | y < X ω} := by
  rcases hC3 with ⟨ha, hX_int, -, c, hc0, -, htail⟩
  let X' := hX_int.aestronglyMeasurable.mk X
  have hX'_meas : Measurable X' := hX_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX_ae : X =ᵐ[μ] X' := hX_int.aestronglyMeasurable.ae_eq_mk
  have hE_ae : ({ω | y < X ω} : Set Ω) =ᵐ[μ] {ω | y < X' ω} := by
    filter_upwards [hX_ae] with ω hω using by simp [hω]
  have htail' : ∀ z : ℝ, 0 < z → μ.real {ω | z < X' ω} = c * Real.exp (-a * z) := fun z hz => by
    have hz_ae : ({ω | z < X' ω} : Set Ω) =ᵐ[μ] {ω | z < X ω} := by
      filter_upwards [hX_ae] with ω hω using by simp [hω]
    rw [measureReal_congr hz_ae, htail z hz]
  have hprob : μ.real {ω | y < X' ω} = c * Real.exp (-a * y) := by
    let F : ℕ → Set Ω := fun n => {ω | y + 1 / ((n : ℝ) + 1) < X' ω}
    have hmono : Monotone F := fun i j hij ω hω => lt_of_le_of_lt
      (add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)) y) hω
    have hunion : (⋃ n : ℕ, F n) = {ω | y < X' ω} := by
      ext ω; simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun ⟨n, hn⟩ => lt_trans
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hn, fun hlt => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by linarith⟩
    have h_lhs : Tendsto (fun n : ℕ => μ.real (F n)) atTop (𝓝 (μ.real {ω | y < X' ω})) := by
      have hμ := tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [hunion] at hμ
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hμ
    have h_rhs : Tendsto (fun n : ℕ => c * Real.exp (-a * (y + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (c * Real.exp (-a * y))) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.mul
        (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)))
    have hFn : ∀ n : ℕ, μ.real (F n) = c * Real.exp (-a * (y + 1 / ((n : ℝ) + 1))) := fun n =>
      htail' _ (by positivity)
    simp_rw [hFn] at h_lhs
    exact tendsto_nhds_unique h_lhs h_rhs
  have hE_meas : MeasurableSet {ω | y < X' ω} := measurableSet_lt measurable_const hX'_meas
  have h_int' := setIntegral_eq_of_exp_excess_tail ha hX'_meas (hX_int.congr hX_ae) hE_meas
    (fun _ hω => hω) (fun t ht => by
      have hinter : {ω | y < X' ω} ∩ {ω | t < X' ω - y} = {ω | y + t < X' ω} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor <;> intro h <;>
          [linarith [h.2]; exact ⟨by linarith, by linarith⟩]
      rw [hinter, htail' (y + t) (by linarith), hprob,
        show -a * (y + t) = -a * t + -a * y by ring, Real.exp_add]; ring)
  refine ⟨by rw [measureReal_congr hE_ae, hprob]; positivity, ?_⟩
  rw [setIntegral_congr_set hE_ae,
    setIntegral_congr_ae hE_meas (by filter_upwards [hX_ae] with ω hω _ using hω),
    h_int', measureReal_congr hE_ae]

/-- For any random variable `X` in $C(3, a)$ and any threshold `y ≥ 0`, the conditional expectation
$E(X \mid X > y)$ equals `y + 1 / a`. -/
theorem condExp_gt_eq_of_memC3 [IsFiniteMeasure μ] {a : ℝ} {X : Ω → ℝ}
    (hC3 : MemC3 a X μ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ ω in {ω | y < X ω}, X ω ∂μ) / μ.real {ω | y < X ω} = y + 1 / a := by
  obtain ⟨hpos, hint⟩ := setIntegral_gt_eq_of_memC3 hC3 hy
  rw [hint, mul_div_cancel_right₀ _ hpos.ne']

/-- Integrating the exponential right-tail density `c * a * exp(-a * y)` over `(y₀, ∞)` recovers
the tail probability `c * exp(-a * y₀)`. -/
theorem integral_c3_tail_density {a : ℝ} (ha : 0 < a) (c y₀ : ℝ) :
    (∫ y : ℝ in Set.Ioi y₀, c * a * Real.exp (-a * y)) = c * Real.exp (-a * y₀) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) y₀]
  have hne : a ≠ 0 := ha.ne'
  field_simp

/-- Integrating the post-crossing value `(m + y) * (c * a * exp(-a * y))` over `(h - m, ∞)` for
`0 < a`, `0 ≤ c`, `0 ≤ h`, and `m ≤ h` yields `(h + 1 / a) * (c * exp(-a * (h - m)))`. -/
theorem integral_c3_overshoot_density {a c m h : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    (∫ y : ℝ in Set.Ioi (h - m), (m + y) * (c * a * Real.exp (-a * y))) =
      (h + 1 / a) * (c * Real.exp (-a * (h - m))) := by
  let g : ℝ → ℝ := fun y => -(m + y + 1 / a) * c * Real.exp (-a * y)
  let g' : ℝ → ℝ := fun y => (m + y) * (c * a * Real.exp (-a * y))
  have hne : a ≠ 0 := ha.ne'
  have hderiv : ∀ y ∈ Set.Ici (h - m), HasDerivAt g (g' y) y := by
    intro y _
    have hd1 : HasDerivAt (fun t : ℝ => -(m + t + 1 / a) * c) (-c) y := by
      have hlin : HasDerivAt (fun t : ℝ => m + t + 1 / a) 1 y := by
        simpa using ((hasDerivAt_id y).const_add m).add_const (1 / a)
      convert (hlin.neg).mul_const c using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * y)) y := by
      have hmul : HasDerivAt (fun t : ℝ => -a * t) (-a) y := by
        simpa using (hasDerivAt_id y).const_mul (-a)
      convert hmul.exp using 1
      ring
    convert hd1.mul hd2 using 1
    simp only [g']
    field_simp
    ring
  have hg'_nonneg : ∀ y ∈ Set.Ioi (h - m), 0 ≤ g' y := by
    intro y hy
    rw [Set.mem_Ioi] at hy
    have hmy : 0 ≤ m + y := by linarith
    have hexp : 0 ≤ Real.exp (-a * y) := (Real.exp_pos _).le
    positivity
  have htendsto : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun y : ℝ => y ^ (1 : ℝ) * Real.exp (-a * y)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
    have ht0 : Tendsto (fun y : ℝ => y ^ (0 : ℝ) * Real.exp (-a * y)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
    have hcomb : Tendsto (fun y : ℝ =>
        (-c) * (y ^ (1 : ℝ) * Real.exp (-a * y)) +
        (-(m + 1 / a) * c) * (y ^ (0 : ℝ) * Real.exp (-a * y))) atTop (𝓝 0) := by
      simpa using (ht1.const_mul (-c)).add (ht0.const_mul (-(m + 1 / a) * c))
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [g, Real.rpow_one, Real.rpow_zero]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg htendsto
  rw [hint]
  simp only [g]
  ring

/-- The exponential right-tail overshoot identity for $C(3, a)$:
$$\int_{h - m}^\infty (m + y) c a e^{-a y} \, dy =
  \left(h + \frac{1}{a}\right) \int_{h - m}^\infty c a e^{-a y} \, dy.$$ -/
private theorem integral_c3_overshoot_eq_mul_tail {a c m h : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hh : 0 ≤ h) :
    (∫ y : ℝ in Set.Ioi (h - m), (m + y) * (c * a * Real.exp (-a * y))) =
      (h + 1 / a) * ∫ y : ℝ in Set.Ioi (h - m), c * a * Real.exp (-a * y) := by
  rw [integral_c3_overshoot_density ha hc hh, integral_c3_tail_density ha c (h - m)]

/-- A martingale `M` belongs to the family $F(3, a)$ of Section 3.3 (`arXiv:2601.17175v2`,
`arXiv.tex:154–166`) if `0 < a`, `M` is a mean-zero martingale, and at every time `n` the
conditional right tail of the increment `M (n + 1) - M n` given `ℱ n` is exponential:
`μ[{y < M (n + 1) - M n}.indicator 1 | ℱ n] =ᵐ[μ] fun ω ↦ C ω * Real.exp (-a * y)` for all
`y > 0`, for some `ℱ n`-measurable `C` with `0 < C < 1` a.s. -/
def MemF3 (a : ℝ) (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  0 < a ∧ Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
    ∀ n : ℕ, ∃ C : Ω → ℝ, StronglyMeasurable[ℱ n] C ∧
      (∀ᵐ ω ∂μ, 0 < C ω ∧ C ω < 1) ∧
      ∀ y : ℝ, 0 < y →
        μ[{ω | y < M (n + 1) ω - M n ω}.indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
          fun ω => C ω * Real.exp (-a * y)

theorem MemF3_def (a : ℝ) (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    MemF3 a M ℱ μ = (0 < a ∧ Martingale M ℱ μ ∧ ∫ ω, M 0 ω ∂μ = 0 ∧
      ∀ n : ℕ, ∃ C : Ω → ℝ, StronglyMeasurable[ℱ n] C ∧
        (∀ᵐ ω ∂μ, 0 < C ω ∧ C ω < 1) ∧
        ∀ y : ℝ, 0 < y →
          μ[{ω | y < M (n + 1) ω - M n ω}.indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
            fun ω => C ω * Real.exp (-a * y)) := by
  rfl

/-- Bridge lemma: partial sums of independent increments in $C(3, a)$ form a martingale in
$F(3, a)$ with respect to `seqNaturalFiltration`. -/
theorem memF3_partialSum_of_memC3 [IsProbabilityMeasure μ] {a : ℝ}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hC3 : ∀ k, MemC3 a (X k) μ) :
    MemF3 a (fun n ω => ∑ j ∈ Finset.range n, X j ω) (seqNaturalFiltration X hX) μ := by
  have ha : 0 < a := (hC3 0).1
  refine ⟨ha,
    martingale_partialSum_of_iIndepFun hX hindep (fun k => (hC3 k).2.1)
      (fun k => (hC3 k).2.2.1),
    by simp, ?_⟩
  intro n
  obtain ⟨c, hc0, hc1, htail⟩ := (hC3 n).2.2.2
  refine ⟨fun _ => c, stronglyMeasurable_const, Eventually.of_forall fun _ => ⟨hc0, hc1⟩, ?_⟩
  intro y hy
  have hfun :
      {ω | y < (∑ j ∈ Finset.range (n + 1), X j ω) - (∑ j ∈ Finset.range n, X j ω)}.indicator
        (fun _ => (1 : ℝ)) =
      fun ω => (Set.Ioi y).indicator (fun _ => (1 : ℝ)) (X n ω) := by
    ext ω
    simp [Finset.sum_range_succ, Set.indicator]
  rw [hfun]
  have hg : Measurable ((Set.Ioi y).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ioi
  filter_upwards [condExp_comp_indep_seqNaturalFiltration hX hindep n hg] with ω hω
  rw [hω]
  have hint_ind :
      ∫ ω', (Set.Ioi y).indicator (fun _ => (1 : ℝ)) (X n ω') ∂μ =
        μ.real {ω' | y < X n ω'} := by
    have hpre : (fun ω' => (Set.Ioi y).indicator (fun _ => (1 : ℝ)) (X n ω')) =
        {ω' | y < X n ω'}.indicator (fun _ => (1 : ℝ)) := by
      ext ω'
      simp [Set.indicator]
    rw [hpre, integral_indicator_const _ (measurableSet_lt measurable_const (hX n)),
      smul_eq_mul, mul_one]
  rw [hint_ind, htail y hy]

/-- Dyadic-approximation helper for `MemF3`: given a random increment `X` whose conditional right
tail given a sub-σ-algebra `m ≤ m₀` satisfies
`μ[{y < X}.indicator 1 | m] =ᵐ[μ] fun ω ↦ C ω * exp(-a * y)` for all `y > 0`, for any
`m`-measurable set `A` and any nonnegative `m`-measurable threshold `Y : Ω → ℝ`,
`μ.real (A ∩ {Y < X}) = ∫ ω in A, C ω * exp(-a * Y ω) ∂μ`. -/
private theorem measureReal_inter_lt_eq_of_condExp_exp_tail
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {a : ℝ} (ha : 0 < a)
    {X C Y : Ω → ℝ} (hX : Measurable X) (hC_sm : StronglyMeasurable[m] C)
    (hC_bdd : ∀ᵐ ω ∂μ, 0 < C ω ∧ C ω < 1)
    (hcond : ∀ y : ℝ, 0 < y →
      μ[{ω | y < X ω}.indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ]
        fun ω => C ω * Real.exp (-a * y))
    {A : Set Ω} (hA : MeasurableSet[m] A) (hY_meas : Measurable[m] Y) (hY_nn : ∀ ω, 0 ≤ Y ω) :
    μ.real (A ∩ {ω | Y ω < X ω}) = ∫ ω in A, C ω * Real.exp (-a * Y ω) ∂μ := by
  have hstep_const : ∀ (B : Set Ω), MeasurableSet[m] B → ∀ y : ℝ, 0 < y →
      μ.real (B ∩ {ω | y < X ω}) = ∫ ω in B, C ω * Real.exp (-a * y) ∂μ := by
    intro B hB y hy
    have hset_y : MeasurableSet {ω | y < X ω} := measurableSet_lt measurable_const hX
    have hint_ind : Integrable ({ω | y < X ω}.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hset_y
    have hce := setIntegral_condExp hm hint_ind hB
    have h1 : ∫ ω in B, {ω | y < X ω}.indicator (fun _ => (1 : ℝ)) ω ∂μ =
        μ.real (B ∩ {ω | y < X ω}) := by
      rw [setIntegral_indicator hset_y, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ ω in B, μ[{ω | y < X ω}.indicator (fun _ => (1 : ℝ)) | m] ω ∂μ =
        ∫ ω in B, C ω * Real.exp (-a * y) ∂μ :=
      setIntegral_congr_ae (hm B hB) (by filter_upwards [hcond y hy] with ω hω _ using hω)
    linarith
  let dyad : ℕ → Ω → ℝ := fun j ω =>
    ((Nat.floor ((2 : ℝ) ^ j * Y ω) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j
  have hdyad_gt : ∀ j ω, Y ω < dyad j ω := by
    intro j ω
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [lt_div_iff₀ h2pos, mul_comm]
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ j * Y ω)
    exact_mod_cast this
  have hdyad_le : ∀ j ω, dyad j ω ≤ Y ω + (2 : ℝ)⁻¹ ^ j := by
    intro j ω
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hfl : (Nat.floor ((2 : ℝ) ^ j * Y ω) : ℝ) ≤ (2 : ℝ) ^ j * Y ω :=
      Nat.floor_le (mul_nonneg h2pos.le (hY_nn ω))
    have hnum : ((Nat.floor ((2 : ℝ) ^ j * Y ω) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j * Y ω + 1 := by
      push_cast
      linarith
    calc dyad j ω
        = ((Nat.floor ((2 : ℝ) ^ j * Y ω) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := rfl
      _ ≤ ((2 : ℝ) ^ j * Y ω + 1) / (2 : ℝ) ^ j := div_le_div_of_nonneg_right hnum h2pos.le
      _ = Y ω + (2 : ℝ)⁻¹ ^ j := by
          rw [add_div, mul_div_cancel_left₀ _ h2pos.ne', one_div, inv_pow]
  have hdyad_anti : ∀ ω, Antitone (fun j => dyad j ω) := by
    intro ω
    refine antitone_nat_of_succ_le fun j => ?_
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    set k := Nat.floor ((2 : ℝ) ^ j * Y ω)
    have hlt : (2 : ℝ) ^ j * Y ω < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt2 : (2 : ℝ) ^ (j + 1) * Y ω < ((2 * k + 2 : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ']
      linarith
    have hfl2 : Nat.floor ((2 : ℝ) ^ (j + 1) * Y ω) < 2 * k + 2 :=
      (Nat.floor_lt (mul_nonneg (by positivity) (hY_nn ω))).mpr hlt2
    have hnum : ((Nat.floor ((2 : ℝ) ^ (j + 1) * Y ω) + 1 : ℕ) : ℝ) ≤
        2 * ((k + 1 : ℕ) : ℝ) := by
      have : Nat.floor ((2 : ℝ) ^ (j + 1) * Y ω) + 1 ≤ 2 * (k + 1) := by omega
      exact_mod_cast this
    calc dyad (j + 1) ω
        = ((Nat.floor ((2 : ℝ) ^ (j + 1) * Y ω) + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ j) := by
            simp only [dyad, pow_succ']
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) / (2 * (2 : ℝ) ^ j) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j :=
            mul_div_mul_left _ _ two_ne_zero
  have hdyad_tendsto : ∀ ω, Tendsto (fun j => dyad j ω) atTop (𝓝 (Y ω)) := by
    intro ω
    have hupper : Tendsto (fun j : ℕ => Y ω + (2 : ℝ)⁻¹ ^ j) atTop (𝓝 (Y ω)) := by
      have hpow : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [add_zero] using tendsto_const_nhds.add hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => (hdyad_gt j ω).le) (fun j => hdyad_le j ω)
  have hdyad_meas : ∀ j, Measurable (dyad j) := fun j =>
    ((Nat.measurable_floor.comp ((hY_meas.mono hm le_rfl).const_mul _)).add measurable_const
      |> measurable_from_top.comp).div_const _
  have hstep_dyad : ∀ j : ℕ,
      μ.real (A ∩ {ω | dyad j ω < X ω}) = ∫ ω in A, C ω * Real.exp (-a * dyad j ω) ∂μ := by
    intro j
    let B : ℕ → Set Ω := fun r => A ∩ {ω | Nat.floor ((2 : ℝ) ^ j * Y ω) = r}
    have hB_meas_m : ∀ r, MeasurableSet[m] (B r) := fun r => by
      have hset : {ω | Nat.floor ((2 : ℝ) ^ j * Y ω) = r} =
          {ω | (r : ℝ) ≤ (2 : ℝ) ^ j * Y ω} ∩ {ω | (2 : ℝ) ^ j * Y ω < (r : ℝ) + 1} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact Nat.floor_eq_iff (mul_nonneg (by positivity) (hY_nn ω))
      dsimp only [B]; rw [hset]
      have hmul_m : Measurable[m] (fun ω => (2 : ℝ) ^ j * Y ω) := hY_meas.const_mul ((2 : ℝ) ^ j)
      exact hA.inter ((measurableSet_le measurable_const hmul_m).inter
        (measurableSet_lt hmul_m measurable_const))
    have hB_meas : ∀ r, MeasurableSet (B r) := fun r => hm _ (hB_meas_m r)
    have hB_disj : Pairwise (Disjoint on B) := fun r₁ r₂ hne =>
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ => hne (h1.2.symm.trans h2.2)
    have hB_union : (⋃ r : ℕ, B r) = A := by ext ω; simp [B]
    let S : ℕ → Set Ω := fun r => B r ∩ {ω | dyad j ω < X ω}
    have hS_meas : ∀ r, MeasurableSet (S r) := fun r =>
      (hB_meas r).inter (measurableSet_lt (hdyad_meas j) hX)
    have hS_disj : Pairwise (Disjoint on S) := fun _ _ hne =>
      (hB_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hS_union : (⋃ r : ℕ, S r) = A ∩ {ω | dyad j ω < X ω} := by
      rw [← Set.iUnion_inter, hB_union]
    have hint_f : IntegrableOn (fun ω => C ω * Real.exp (-a * dyad j ω)) (⋃ r : ℕ, B r) μ := by
      have hexp_asm : AEStronglyMeasurable (fun ω => Real.exp (-a * dyad j ω)) μ :=
        (Real.continuous_exp.measurable.comp ((hdyad_meas j).const_mul (-a))).aestronglyMeasurable
      refine (Integrable.of_bound
        ((hC_sm.mono hm).aestronglyMeasurable.mul hexp_asm) 1 ?_).integrableOn
      filter_upwards [hC_bdd] with ω ⟨h0, h1⟩
      have hexp_le : Real.exp (-a * dyad j ω) ≤ 1 := Real.exp_le_one_iff.mpr
        (by have := le_trans (hY_nn ω) (hdyad_gt j ω).le; nlinarith)
      dsimp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg h0.le (Real.exp_pos _).le)]
      nlinarith [Real.exp_pos (-a * dyad j ω)]
    have h_lhs := hasSum_measureReal_iUnion (μ := μ) hS_meas hS_disj
    rw [hS_union] at h_lhs
    have h_rhs := hasSum_integral_iUnion hB_meas hB_disj hint_f
    rw [hB_union] at h_rhs
    refine h_lhs.unique ?_
    convert h_rhs using 1
    ext r
    let q : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j
    have hS_eq : S r = B r ∩ {ω | q < X ω} := by
      ext ω; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, dyad, q]
      exact ⟨fun ⟨hBω, hlt⟩ => ⟨hBω, by rwa [hBω.2] at hlt⟩,
        fun ⟨hBω, hlt⟩ => ⟨hBω, by rwa [hBω.2]⟩⟩
    have hint_eq : ∫ ω in B r, C ω * Real.exp (-a * q) ∂μ =
        ∫ ω in B r, C ω * Real.exp (-a * dyad j ω) ∂μ :=
      setIntegral_congr_fun (hB_meas r) fun ω hω => by
        have hfl : Nat.floor ((2 : ℝ) ^ j * Y ω) = r := hω.2
        simp only [dyad, q, hfl]
    rw [hS_eq, hstep_const (B r) (hB_meas_m r) q (by positivity), hint_eq]
  have hE_mono : Monotone (fun j : ℕ => A ∩ {ω | dyad j ω < X ω}) :=
    fun _ _ hj ω ⟨hAω, hlt⟩ => ⟨hAω, lt_of_le_of_lt (hdyad_anti ω hj) hlt⟩
  have hE_union : (⋃ j : ℕ, A ∩ {ω | dyad j ω < X ω}) = A ∩ {ω | Y ω < X ω} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hAω, hlt⟩ => ⟨hAω, lt_trans (hdyad_gt j ω) hlt⟩,
      fun ⟨hAω, hlt⟩ => let ⟨j, hj⟩ := ((hdyad_tendsto ω).eventually (gt_mem_nhds hlt)).exists
        ⟨j, hAω, hj⟩⟩
  have h_tendsto_lhs : Tendsto (fun j : ℕ => μ.real (A ∩ {ω | dyad j ω < X ω})) atTop
      (𝓝 (μ.real (A ∩ {ω | Y ω < X ω}))) := by
    have hμ := tendsto_measure_iUnion_atTop (μ := μ) hE_mono
    rw [hE_union] at hμ
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hμ
  have h_tendsto_rhs : Tendsto (fun j : ℕ => ∫ ω in A, C ω * Real.exp (-a * dyad j ω) ∂μ) atTop
      (𝓝 (∫ ω in A, C ω * Real.exp (-a * Y ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (hC_sm.mono hm).aestronglyMeasurable.mul
        (Real.continuous_exp.measurable.comp ((hdyad_meas j).const_mul (-a))).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun j => ae_restrict_of_ae ?_)
      (Eventually.of_forall fun ω => tendsto_const_nhds.mul
        (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hdyad_tendsto ω))))
    filter_upwards [hC_bdd] with ω ⟨h0, h1⟩
    have hexp_le : Real.exp (-a * dyad j ω) ≤ 1 := Real.exp_le_one_iff.mpr
      (by have := le_trans (hY_nn ω) (hdyad_gt j ω).le; nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg h0.le (Real.exp_pos _).le)]
    nlinarith [Real.exp_pos (-a * dyad j ω)]
  simp_rw [hstep_dyad] at h_tendsto_lhs
  exact tendsto_nhds_unique h_tendsto_lhs h_tendsto_rhs

/-- For a martingale `M` in $F(3, a)$ and any threshold `h : ℝ` with `M 0 ≤ h` a.s., the set
integral of `M n` over `{firstExceedTime M h = n}` equals
`(h + 1 / a) * μ.real {firstExceedTime M h = n}` for every `n ≥ 1`. -/
theorem setIntegral_firstExceedTime_eq_of_memF3 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {a : ℝ}
    (hF3 : MemF3 a M ℱ μ) {h : ℝ} (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω in {ω | firstExceedTime M h ω = (n : WithTop ℕ)}, M n ω ∂μ =
      (h + 1 / a) * μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)} := by
  rcases hF3 with ⟨ha, hM, -, hcond⟩
  let m : ℕ := n - 1
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨C, hC_sm, hC_bdd, hC_eq⟩ := hcond m
  have hC_eq' : ∀ y : ℝ, 0 < y →
      μ[{ω | y < M n ω - M m ω}.indicator (fun _ => (1 : ℝ)) | ℱ m] =ᵐ[μ]
        fun ω => C ω * Real.exp (-a * y) := fun y hy => by simpa [hm_succ] using hC_eq y hy
  have hM_meas : ∀ i, Measurable (M i) := fun i =>
    (hM.stronglyMeasurable i).measurable.mono (ℱ.le i) le_rfl
  have hX_meas : Measurable (fun ω => M n ω - M m ω) := (hM_meas n).sub (hM_meas m)
  have hST : IsStoppingTime ℱ (firstExceedTime M h) :=
    isStoppingTime_firstExceedTime hM.stronglyAdapted.adapted h
  let A : Set Ω := {ω | (n : WithTop ℕ) ≤ firstExceedTime M h ω}
  have hA_meas : MeasurableSet[ℱ m] A := measurableSet_ge_pred_of_isStoppingTime hST hn
  let D : Ω → ℝ := fun ω => max (h - M m ω) 0
  have hD_meas : Measurable[ℱ m] D :=
    (measurable_const.sub (hM.stronglyMeasurable m).measurable).max measurable_const
  have hD_nn : ∀ ω, 0 ≤ D ω := fun ω => le_max_right _ _
  have hM_prev_le : ∀ ω, M 0 ω ≤ h → ω ∈ A → M m ω ≤ h := by
    intro ω h0 hAω
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simpa [m] using h0
    · have hlt : (m : WithTop ℕ) < hittingAfter M (Set.Ioi h) 1 ω := by
        have hlt_n : (m : WithTop ℕ) < (n : WithTop ℕ) := by
          exact_mod_cast Nat.sub_lt (by omega) Nat.one_pos
        rw [← firstExceedTime_apply]
        exact lt_of_lt_of_le hlt_n hAω
      simpa using notMem_of_lt_hittingAfter hlt (by omega : 1 ≤ m)
  have hTn_ae :
      ({ω | firstExceedTime M h ω = (n : WithTop ℕ)} : Set Ω) =ᵐ[μ]
        A ∩ {ω | D ω < M n ω - M m ω} := by
    filter_upwards [hM0] with ω h0
    simp only [A, D, Set.mem_inter_iff, Set.mem_ofPred_eq,
      firstExceedTime_eq_coe_iff_mem_crossingEvent hn h0, mem_crossingEvent]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by rw [max_eq_left (sub_nonneg.mpr h3)]; linarith⟩,
      fun ⟨h1, h2⟩ => ?_⟩
    have h3 := hM_prev_le ω h0 h1
    rw [max_eq_left (sub_nonneg.mpr h3)] at h2
    exact ⟨h1, by linarith, h3⟩
  have hTn_tail_ae : ∀ t : ℝ, 0 < t →
      ({ω | firstExceedTime M h ω = (n : WithTop ℕ)} ∩ {ω | t < M n ω - h} : Set Ω) =ᵐ[μ]
        A ∩ {ω | D ω + t < M n ω - M m ω} := fun t _ => by
    filter_upwards [hM0] with ω h0
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      firstExceedTime_eq_coe_iff_mem_crossingEvent hn h0, mem_crossingEvent, A, D]
    refine ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨h1, by rw [max_eq_left (sub_nonneg.mpr h3)]; linarith⟩,
      fun ⟨h1, h2⟩ => ?_⟩
    have h3 := hM_prev_le ω h0 h1
    rw [max_eq_left (sub_nonneg.mpr h3)] at h2
    exact ⟨⟨h1, by linarith, h3⟩, by linarith⟩
  have h_prob_n : μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)} =
      ∫ ω in A, C ω * Real.exp (-a * D ω) ∂μ := by
    rw [measureReal_congr hTn_ae]
    exact measureReal_inter_lt_eq_of_condExp_exp_tail (ℱ.le m) ha hX_meas hC_sm hC_bdd hC_eq'
      hA_meas hD_meas hD_nn
  have h_tail_n : ∀ t : ℝ, 0 < t →
      μ.real ({ω | firstExceedTime M h ω = (n : WithTop ℕ)} ∩ {ω | t < M n ω - h}) =
        Real.exp (-a * t) * μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)} := fun t ht => by
    have hDt_meas : Measurable[ℱ m] (fun ω => D ω + t) := hD_meas.add measurable_const
    rw [measureReal_congr (hTn_tail_ae t ht),
      measureReal_inter_lt_eq_of_condExp_exp_tail (ℱ.le m) ha hX_meas hC_sm hC_bdd hC_eq'
        hA_meas hDt_meas (fun ω => by linarith [hD_nn ω]),
      h_prob_n, ← integral_const_mul]
    congr 1; ext ω
    rw [show -a * (D ω + t) = -a * t + -a * D ω by ring, Real.exp_add]; ring
  refine setIntegral_eq_of_exp_excess_tail ha (hM_meas n) (hM.integrable n)
    (measurableSet_setOf_firstExceedTime_eq_coe hM.stronglyAdapted.adapted h n) (fun ω hω => ?_)
    h_tail_n
  have := lt_stoppedValue_firstExceedTime_of_eq_coe hω
  rwa [stoppedValue_eq_of_eq_coe hω] at this

/-- Family $F(3, a)$ overshoot theorem: for any martingale `M` in $F(3, a)$ and any threshold
`h ≥ 0` with `M 0 ≤ h` a.s.,
$$\int_{\{T_h < \infty\}} M_{T_h} \, d\mu =
  \left(h + \frac{1}{a}\right) \mu.\text{real}\{T_h < \infty\}.$$ -/
theorem integral_stoppedValue_firstExceedTime_of_memF3 [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {a h : ℝ}
    (hF3 : MemF3 a M ℱ μ) (hh : 0 ≤ h) (hM0 : ∀ᵐ ω ∂μ, M 0 ω ≤ h) :
    IntegrableOn (stoppedValue M (firstExceedTime M h))
        {ω | firstExceedTime M h ω < ⊤} μ ∧
      ∫ ω in {ω | firstExceedTime M h ω < ⊤},
          stoppedValue M (firstExceedTime M h) ω ∂μ =
        (h + 1 / a) * μ.real {ω | firstExceedTime M h ω < ⊤} := by
  have hcond : ∀ n : ℕ, 1 ≤ n →
      ∫ ω in {ω | firstExceedTime M h ω = (n : WithTop ℕ)}, M n ω ∂μ =
        (h + 1 / a) * μ.real {ω | firstExceedTime M h ω = (n : WithTop ℕ)} :=
    fun n hn => setIntegral_firstExceedTime_eq_of_memF3 hF3 hM0 hn
  refine ⟨(integral_stoppedValue_firstExceedTime_le hF3.2.1 hh
      (fun n hn => (hcond n hn).le)).1,
    integral_stoppedValue_firstExceedTime_eq hF3.2.1 hh hcond⟩

end Papers.arxiv_2601_17175

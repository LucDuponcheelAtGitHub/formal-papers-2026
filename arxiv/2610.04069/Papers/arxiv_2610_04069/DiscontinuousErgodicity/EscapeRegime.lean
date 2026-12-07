module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2610_04069.DiscontinuousErgodicity.Kernel
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Kernel.Invariance

/-!
# Parametric Transition Kernel with Discontinuous Ergodic Regime: `θ ≠ 0` Escape Regime

Formalizes the second bullet of Proposition 1.1 (`prop:no-continuity`, `sec-introduction.tex:151`)
in `arXiv:2610.04069v1`: for every `θ ≠ 0`, `paramEscapeKernel θ` on `ℤ` escapes monotonically to
`+∞` or `-∞` with strictly positive probability (`hasProd_paramEscapeKernel_avoid_zero`,
`markovChainLaw_paramEscapeKernel_avoid_zero_eq_tprod`,
`markovChainLaw_paramEscapeKernel_escape_atTop_pos`,
`markovChainLaw_paramEscapeKernel_escape_atBot_pos`,
`markovChainLaw_paramEscapeKernel_escape_pos`) and admits **no** invariant probability measure on
`ℤ` (`not_exists_invariant_paramEscapeKernel_of_ne_zero`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2610_04069

private lemma resetProb_pos (θ : ℝ) (x : ℤ) : 0 < 1 / (1 + |θ| * (x : ℝ) ^ 2) := by positivity

private lemma stepProb_nonneg (θ : ℝ) (x : ℤ) : 0 ≤ 1 - 1 / (1 + |θ| * (x : ℝ) ^ 2) :=
  sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity))

/-- For every `θ ≠ 0`, the series `∑_{k ≥ 0} 1 / (1 + |θ| * (k + 1)^2)` is summable in `ℝ`. -/
theorem summable_inv_one_add_abs_mul_sq {θ : ℝ} (hθ : θ ≠ 0) :
    Summable fun k : ℕ ↦ 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hp2 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hshift : Summable fun k : ℕ ↦ (1 / |θ|) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr hp2).mul_left (1 / |θ|)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le (mul_pos hθ_pos hk_pos) (by linarith)

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hquad : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  calc
    Real.exp (-2 * u) = 1 * Real.exp (-(2 * u)) := by ring_nf
    _ ≤ ((1 - u) * Real.exp (2 * u)) * Real.exp (-(2 * u)) :=
      mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (1 - u) * (Real.exp (2 * u) * Real.exp (-(2 * u))) := by ring
    _ = 1 - u := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Uniform strictly positive lower bound on all finite partial products
`∏_{k < N} (1 - 1 / (1 + |θ| * (k + 1)^2))` when `θ ≠ 0`. -/
private lemma exists_pos_forall_le_prod_stepProb {θ : ℝ} (hθ : θ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ,
      c ≤ ∏ k ∈ Finset.range N, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  set u : ℕ → ℝ := fun k ↦ 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hu_pos : ∀ k : ℕ, 0 < 1 - u k := by
    intro k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      nlinarith
    have hden : 1 < 1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hden)
  have hu_le_one : ∀ k : ℕ, 1 - u k ≤ 1 := fun k ↦ sub_le_self 1 (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (1 / |θ|)
  have hu_half : ∀ k : ℕ, K₀ ≤ k → u k ≤ 1 / 2 := by
    intro k hk
    have hk_ge : (1 : ℝ) / |θ| ≤ ((k + 1 : ℕ) : ℝ) :=
      hK₀.trans (by exact_mod_cast Nat.le_succ_of_le hk)
    have hmul1 : 1 ≤ |θ| * ((k + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ge hθ_pos.le
      rwa [mul_one_div_cancel hθ_pos.ne'] at this
    have hk_one : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hmul_sq : 1 ≤ |θ| * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le zero_lt_two (by linarith)
  have hsum : Summable u := summable_inv_one_add_abs_mul_sq hθ
  refine ⟨(∏ k ∈ Finset.range K₀, (1 - u k)) * Real.exp (-2 * ∑' k : ℕ, u k),
    mul_pos (Finset.prod_pos fun k _ ↦ hu_pos k) (Real.exp_pos _), fun N ↦ ?_⟩
  set M := max N K₀
  have hNM : ∏ k ∈ Finset.range M, (1 - u k) ≤ ∏ k ∈ Finset.range N, (1 - u k) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono (le_max_left N K₀))
      (fun k _ ↦ (hu_pos k).le) fun k _ _ ↦ hu_le_one k
  refine le_trans ?_ hNM
  rw [← Finset.prod_range_mul_prod_Ico _ (le_max_right N K₀)]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ (hu_pos k).le)
  calc
    Real.exp (-2 * ∑' k : ℕ, u k)
      ≤ Real.exp (-2 * ∑ k ∈ Finset.Ico K₀ M, u k) := by
        apply Real.exp_le_exp.mpr
        have hle : ∑ k ∈ Finset.Ico K₀ M, u k ≤ ∑' k : ℕ, u k :=
          hsum.sum_le_tsum (Finset.Ico K₀ M) (fun k _ ↦ by positivity)
        linarith
    _ = Real.exp (∑ k ∈ Finset.Ico K₀ M, (-2 * u k)) := by rw [← Finset.mul_sum]
    _ = ∏ k ∈ Finset.Ico K₀ M, Real.exp (-2 * u k) := Real.exp_sum _ _
    _ ≤ ∏ k ∈ Finset.Ico K₀ M, (1 - u k) := by
        gcongr with k hk
        exact exp_neg_two_mul_le_one_sub (by positivity) (hu_half k (Finset.mem_Ico.mp hk).1)

private lemma tendsto_markovChainLaw_forall_eq (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (κ : Kernel ℤ ℤ) [IsMarkovKernel κ] (r : ℕ → ℤ) :
    Tendsto (fun N : ℕ ↦ ν {r 0} * ∏ k ∈ Finset.range N, κ (r k) {r (k + 1)})
      atTop (𝓝 (markovChainLaw ν κ {ω | ∀ n : ℕ, ω n = r n})) := by
  let C : ℕ → Set (ℕ → ℤ) := fun N ↦
    (fun (ω : ℕ → ℤ) (i : Fin (N + 1)) ↦ ω i.1) ⁻¹' {fun i ↦ r i.1}
  have hmeas : ∀ N : ℕ, MeasurableSet (C N) := fun N ↦
    (measurableSet_singleton _).preimage (by fun_prop)
  have hanti : Antitone C := by
    intro M N hMN ω hω
    simp only [C, Set.mem_preimage, Set.mem_singleton_iff, funext_iff] at hω ⊢
    intro i
    exact hω ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hMN)⟩
  have hiInter : (⋂ N : ℕ, C N) = {ω | ∀ n : ℕ, ω n = r n} := by
    ext ω
    simp only [C, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h n ↦ h n (Fin.last n), fun h N i ↦ h i.1⟩
  have hcyl : ∀ N : ℕ, markovChainLaw ν κ (C N) =
      ν {r 0} * ∏ k ∈ Finset.range N, κ (r k) {r (k + 1)} := by
    intro N
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      markovChainLaw_map_prefix_apply_singleton ν κ N (fun i ↦ r i.1),
      ← Fin.prod_univ_eq_prod_range]
    rfl
  have htend := tendsto_measure_iInter_atTop (fun N ↦ (hmeas N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (markovChainLaw ν κ) (C 0)⟩
  rw [hiInter] at htend
  exact htend.congr hcyl

private lemma markovChainLaw_avoid_zero_eq_escape_ray (θ : ℝ) :
    markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ) {ω | ∀ n : ℕ, ω n ≠ 0} =
      markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)
        {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} := by
  set P := markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)
  apply le_antisymm
  · let B : ℕ → Set (ℕ → ℤ) := fun n ↦
      {ω | ω n = ((n + 1 : ℕ) : ℤ) ∧ ω (n + 1) ≠ 0 ∧ ω (n + 1) ≠ ((n + 2 : ℕ) : ℤ)}
    have hsub : {ω : ℕ → ℤ | ∀ n : ℕ, ω n ≠ 0} ⊆
        {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} ∪ {ω | ω 0 ≠ 1} ∪ ⋃ n : ℕ, B n := by
      intro ω hω
      by_cases h0 : ω 0 = 1
      · by_cases hstep : ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ) → ω (n + 1) = ((n + 2 : ℕ) : ℤ)
        · refine Or.inl (Or.inl fun n ↦ ?_)
          induction n with
          | zero => simpa using h0
          | succ n ih => exact hstep n ih
        · push Not at hstep
          obtain ⟨n, hn, hne⟩ := hstep
          exact Or.inr (Set.mem_iUnion.mpr ⟨n, hn, hω (n + 1), hne⟩)
      · exact Or.inl (Or.inr h0)
    have hP0 : P {ω | ω 0 ≠ 1} = 0 :=
      ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (paramEscapeKernel θ) (1 : ℤ))
    have hPB : ∀ n : ℕ, P (B n) = 0 := by
      intro n
      let S : Set ℤ := ({0, ((n + 2 : ℕ) : ℤ)} : Set ℤ)ᶜ
      have hB_eq : B n =
          (fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' ({((n + 1 : ℕ) : ℤ)} ×ˢ S) := by
        ext ω
        simp [B, S]
      rw [hB_eq, ← Measure.map_apply (by fun_prop)
          ((measurableSet_singleton _).prod MeasurableSet.of_discrete),
        markovChainLaw_map_pair_succ,
        Measure.compProd_apply_prod (measurableSet_singleton _) MeasurableSet.of_discrete,
        lintegral_singleton]
      have hpos : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
      have hne0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hsign : ((n + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos hpos
      have hstep_eq : ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ).sign = ((n + 2 : ℕ) : ℤ) := by
        rw [hsign]; push_cast; ring
      have hker0 : paramEscapeKernel θ ((n + 1 : ℕ) : ℤ) S = 0 := by
        rw [paramEscapeKernel_ne_zero θ hne0, hstep_eq, _root_.add_apply, _root_.smul_apply,
          _root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (by simp [S]), Set.indicator_of_notMem (by simp [S])]
        simp
      push_cast at hker0
      simp [hker0]
    calc
      P {ω | ∀ n : ℕ, ω n ≠ 0}
        ≤ P ({ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} ∪ {ω | ω 0 ≠ 1} ∪ ⋃ n : ℕ, B n) :=
          measure_mono hsub
      _ ≤ P ({ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} ∪ {ω | ω 0 ≠ 1}) + P (⋃ n : ℕ, B n) :=
          measure_union_le _ _
      _ ≤ P {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} + P {ω | ω 0 ≠ 1} + P (⋃ n : ℕ, B n) :=
          add_le_add_left (measure_union_le _ _) _
      _ = P {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} := by
          rw [hP0, measure_iUnion_null hPB, add_zero, add_zero]
  · refine measure_mono fun ω hω n ↦ ?_
    rw [hω n]
    omega

private lemma markovChainLaw_real_avoid_zero_eq_escape_ray (θ : ℝ) :
    (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
        {ω | ∀ n : ℕ, ω n ≠ 0} =
      (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
        {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} := by
  simp only [Measure.real, markovChainLaw_avoid_zero_eq_escape_ray θ]

private lemma hasProd_of_tendsto_range_of_mem_unit {f : ℕ → ℝ} {a : ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∀ k, f k ≤ 1)
    (htend : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, f k) atTop (𝓝 a)) :
    HasProd f a := by
  have hanti : Antitone (fun N : ℕ ↦ ∏ k ∈ Finset.range N, f k) := fun M N hMN ↦
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.range_mono hMN)
      (fun k _ ↦ hf0 k) fun k _ _ ↦ hf1 k
  have ha_le : ∀ N : ℕ, a ≤ ∏ k ∈ Finset.range N, f k := fun N ↦
    le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun M hNM ↦ hanti hNM⟩)
  have ha_le_finset : ∀ s : Finset ℕ, a ≤ ∏ k ∈ s, f k := by
    intro s
    have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    exact (ha_le (s.sup id + 1)).trans
      (Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun k _ ↦ hf0 k) fun k _ _ ↦ hf1 k)
  refine tendsto_order.mpr ⟨fun l hl ↦ Eventually.of_forall fun s ↦ hl.trans_le (ha_le_finset s),
    fun u hu ↦ ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 u hu |> eventually_atTop.mp
  refine eventually_atTop.mpr ⟨Finset.range N, fun s hs ↦ ?_⟩
  exact (Finset.prod_le_prod_of_subset_of_le_one₀ hs (fun k _ ↦ hf0 k)
    fun k _ _ ↦ hf1 k).trans_lt (hN N le_rfl)

private lemma step_toReal_succ (θ : ℝ) (k : ℕ) :
    (paramEscapeKernel θ ((k + 1 : ℕ) : ℤ) {((k + 1 + 1 : ℕ) : ℤ)}).toReal =
      1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hk_ne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hk_sign : ((k + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have hnext : ((k + 1 + 1 : ℕ) : ℤ) =
      ((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ).sign := by
    rw [hk_sign]; push_cast; ring
  rw [hnext, paramEscapeKernel_apply_step_of_ne_zero θ hk_ne,
    ENNReal.toReal_ofReal (stepProb_nonneg θ ((k + 1 : ℕ) : ℤ)), Int.cast_natCast]

/-- Starting from `1 : ℤ`, the survival probability `(markovChainLaw (Measure.dirac 1)
(paramEscapeKernel θ)).real {ω | ∀ n : ℕ, ω n ≠ 0}` is the convergent infinite product
`∏_{k ≥ 0} (1 - 1 / (1 + |θ| * (k + 1)^2))`. -/
theorem hasProd_paramEscapeKernel_avoid_zero (θ : ℝ) :
    HasProd (fun k : ℕ ↦ 1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2))
      ((markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
        {ω | ∀ n : ℕ, ω n ≠ 0}) := by
  have htend_enn := tendsto_markovChainLaw_forall_eq (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))
  have htend_real : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)))
      atTop
      (𝓝 ((markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
        {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)})) := by
    have htr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
    refine htr.congr fun N ↦ ?_
    simp only [Function.comp_apply, zero_add, Nat.cast_one,
      Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℤ)), one_mul, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ step_toReal_succ θ k
  rw [markovChainLaw_real_avoid_zero_eq_escape_ray θ]
  exact hasProd_of_tendsto_range_of_mem_unit
    (fun k ↦ stepProb_nonneg θ ((k + 1 : ℕ) : ℤ))
    (fun k ↦ sub_le_self 1 (resetProb_pos θ ((k + 1 : ℕ) : ℤ)).le)
    htend_real

/-- Infinite-product formula (`∏'`) for the probability of never hitting `0` starting from `1 : ℤ`
under `paramEscapeKernel θ`. -/
theorem markovChainLaw_paramEscapeKernel_avoid_zero_eq_tprod (θ : ℝ) :
    (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
        {ω | ∀ n : ℕ, ω n ≠ 0} =
      ∏' k : ℕ, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
  (hasProd_paramEscapeKernel_avoid_zero θ).tprod_eq.symm

private lemma escape_ray_pos_prob {θ : ℝ} (hθ : θ ≠ 0) :
    0 < (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
      {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_forall_le_prod_stepProb hθ
  have hprod := hasProd_paramEscapeKernel_avoid_zero θ
  rw [markovChainLaw_real_avoid_zero_eq_escape_ray θ] at hprod
  have hle : c ≤ (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
      {ω | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} :=
    ge_of_tendsto' hprod.tendsto_prod_nat hc_le
  exact hc_pos.trans_le hle

/-- For every `θ ≠ 0`, starting from `1 : ℤ`, the chain has strictly positive probability of never
visiting `0`. -/
theorem markovChainLaw_paramEscapeKernel_avoid_zero_pos {θ : ℝ} (hθ : θ ≠ 0) :
    0 < (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
      {ω | ∀ n : ℕ, ω n ≠ 0} := by
  rw [markovChainLaw_real_avoid_zero_eq_escape_ray θ]
  exact escape_ray_pos_prob hθ

/-- For every `θ ≠ 0`, starting from `1 : ℤ`, the chain never visits `0` and escapes to `+∞` with
strictly positive probability. -/
theorem markovChainLaw_paramEscapeKernel_escape_atTop_pos {θ : ℝ} (hθ : θ ≠ 0) :
    0 < (markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)).real
      {ω | (∀ n : ℕ, ω n ≠ 0) ∧ Tendsto ω atTop atTop} := by
  set P := markovChainLaw (Measure.dirac (1 : ℤ)) (paramEscapeKernel θ)
  have hsub : {ω : ℕ → ℤ | ∀ n : ℕ, ω n = ((n + 1 : ℕ) : ℤ)} ⊆
      {ω | (∀ n : ℕ, ω n ≠ 0) ∧ Tendsto ω atTop atTop} := by
    intro ω hω
    have hfun : ω = fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ) := funext hω
    refine ⟨fun n ↦ by rw [hω n]; omega, ?_⟩
    rw [hfun]
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_natCast_atTop_atTop
  exact (escape_ray_pos_prob hθ).trans_le
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

/-- For every `θ ≠ 0`, starting from `-1 : ℤ`, the chain never visits `0` and escapes to `-∞` with
strictly positive probability. -/
theorem markovChainLaw_paramEscapeKernel_escape_atBot_pos {θ : ℝ} (hθ : θ ≠ 0) :
    0 < (markovChainLaw (Measure.dirac (-1 : ℤ)) (paramEscapeKernel θ)).real
      {ω | (∀ n : ℕ, ω n ≠ 0) ∧ Tendsto ω atTop atBot} := by
  set P := markovChainLaw (Measure.dirac (-1 : ℤ)) (paramEscapeKernel θ)
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_forall_le_prod_stepProb hθ
  have htend_enn := tendsto_markovChainLaw_forall_eq (Measure.dirac (-1 : ℤ)) (paramEscapeKernel θ)
    (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
  have htend_real : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)))
      atTop (𝓝 (P.real {ω | ∀ n : ℕ, ω n = -((n + 1 : ℕ) : ℤ)})) := by
    have htr := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend_enn
    refine htr.congr fun N ↦ ?_
    simp only [Function.comp_apply, zero_add, Nat.cast_one,
      Measure.dirac_apply_of_mem (Set.mem_singleton (-1 : ℤ)), one_mul, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_neg : -((k + 1 : ℕ) : ℤ) < 0 := by omega
    have hk_ne : -((k + 1 : ℕ) : ℤ) ≠ 0 := hk_neg.ne
    have hk_sign : (-((k + 1 : ℕ) : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg hk_neg
    have hnext : -((k + 1 + 1 : ℕ) : ℤ) =
        -((k + 1 : ℕ) : ℤ) + (-((k + 1 : ℕ) : ℤ)).sign := by
      rw [hk_sign]; push_cast; ring
    rw [hnext, paramEscapeKernel_apply_step_of_ne_zero θ hk_ne,
      ENNReal.toReal_ofReal (stepProb_nonneg θ (-((k + 1 : ℕ) : ℤ)))]
    push_cast
    ring_nf
  have hray_pos : 0 < P.real {ω | ∀ n : ℕ, ω n = -((n + 1 : ℕ) : ℤ)} :=
    hc_pos.trans_le (ge_of_tendsto' htend_real hc_le)
  have hsub : {ω : ℕ → ℤ | ∀ n : ℕ, ω n = -((n + 1 : ℕ) : ℤ)} ⊆
      {ω | (∀ n : ℕ, ω n ≠ 0) ∧ Tendsto ω atTop atBot} := by
    intro ω hω
    have hfun : ω = fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ) := funext hω
    refine ⟨fun n ↦ by rw [hω n]; omega, ?_⟩
    rw [hfun]
    have htop : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_natCast_atTop_atTop
    exact tendsto_neg_atTop_atBot.comp htop
  exact hray_pos.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

/-- For every `θ ≠ 0` and every initial state `x₀ : ℤ`, the chain escapes to `+∞` or `-∞` with
strictly positive probability. -/
theorem markovChainLaw_paramEscapeKernel_escape_pos {θ : ℝ} (hθ : θ ≠ 0) (x₀ : ℤ) :
    0 < (markovChainLaw (Measure.dirac x₀) (paramEscapeKernel θ)).real
      {ω | Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot} := by
  set P := markovChainLaw (Measure.dirac x₀) (paramEscapeKernel θ)
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_forall_le_prod_stepProb hθ
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    let r : ℕ → ℤ := fun n ↦ (n : ℤ)
    have hsub : {ω : ℕ → ℤ | ∀ n : ℕ, ω n = r n} ⊆
        {ω | Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot} := fun ω hω ↦
      Or.inl ((funext hω).symm ▸ tendsto_natCast_atTop_atTop)
    suffices hpos : 0 < P.real {ω | ∀ n : ℕ, ω n = r n} from
      hpos.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))
    have htend_real := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_markovChainLaw_forall_eq (Measure.dirac (0 : ℤ)) (paramEscapeKernel θ) r)
    have hlow : ∀ N : ℕ, 1 ≤ N →
        (1 / 4 : ℝ) * c ≤
          ((Measure.dirac (0 : ℤ)) {r 0} *
            ∏ k ∈ Finset.range N, paramEscapeKernel θ (r k) {r (k + 1)}).toReal := by
      intro N hN
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      dsimp only [r]
      rw [Nat.cast_zero, Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℤ)), one_mul,
        Nat.succ_eq_add_one, Finset.prod_range_succ', ENNReal.toReal_mul, ENNReal.toReal_prod]
      have h0 : (paramEscapeKernel θ 0 {(1 : ℤ)}).toReal = 1 / 4 :=
        paramEscapeKernel_zero_real_one θ
      have htail : (∏ k ∈ Finset.range M,
            (paramEscapeKernel θ ((k + 1 : ℕ) : ℤ) {((k + 1 + 1 : ℕ) : ℤ)}).toReal) =
          ∏ k ∈ Finset.range M, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.prod_congr rfl fun k _ ↦ step_toReal_succ θ k
      rw [mul_comm, Nat.cast_zero, Nat.zero_add, Nat.cast_one, h0, htail]
      linarith [mul_le_mul_of_nonneg_left (hc_le M) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hge : (1 / 4 : ℝ) * c ≤ P.real {ω | ∀ n : ℕ, ω n = r n} :=
      ge_of_tendsto htend_real (eventually_atTop.mpr ⟨1, hlow⟩)
    exact (mul_pos (by norm_num) hc_pos).trans_le hge
  · let r : ℕ → ℤ := Nat.rec x₀ fun m _ ↦ (m : ℤ)
    have hr_atTop : Tendsto r atTop atTop := by
      rw [← tendsto_add_atTop_iff_nat 1]
      exact tendsto_natCast_atTop_atTop
    have hsub : {ω : ℕ → ℤ | ∀ n : ℕ, ω n = r n} ⊆
        {ω | Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot} := fun ω hω ↦
      Or.inl ((funext hω).symm ▸ hr_atTop)
    suffices hpos : 0 < P.real {ω | ∀ n : ℕ, ω n = r n} from
      hpos.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))
    have htend_real := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_markovChainLaw_forall_eq (Measure.dirac x₀) (paramEscapeKernel θ) r)
    set q₀ : ℝ := 1 / (1 + |θ| * (x₀ : ℝ) ^ 2)
    have hq₀_pos : 0 < q₀ := resetProb_pos θ x₀
    have hlow : ∀ N : ℕ, 2 ≤ N →
        q₀ * (1 / 4) * c ≤
          ((Measure.dirac x₀) {r 0} *
            ∏ k ∈ Finset.range N, paramEscapeKernel θ (r k) {r (k + 1)}).toReal := by
      intro N hN
      obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 2 := ⟨N - 2, by omega⟩
      have hd : (Measure.dirac x₀ : Measure ℤ) {r 0} = 1 := Measure.dirac_apply_of_mem rfl
      rw [hd, one_mul, Finset.prod_range_succ', Finset.prod_range_succ',
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
      have h0 : (paramEscapeKernel θ (r 0) {r (0 + 1)}).toReal = q₀ :=
        paramEscapeKernel_real_zero_of_ne_zero θ hx₀
      have h1 : (paramEscapeKernel θ (r (0 + 1)) {r (0 + 1 + 1)}).toReal = 1 / 4 :=
        paramEscapeKernel_zero_real_one θ
      have htail : (∏ k ∈ Finset.range M,
            (paramEscapeKernel θ (r (k + 1 + 1)) {r (k + 1 + 1 + 1)}).toReal) =
          ∏ k ∈ Finset.range M, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.prod_congr rfl fun k _ ↦ step_toReal_succ θ k
      rw [h0, h1, htail]
      have hcoef : 0 ≤ q₀ * (1 / 4) := mul_nonneg hq₀_pos.le (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left (hc_le M) hcoef
      linarith
    have hge : q₀ * (1 / 4) * c ≤ P.real {ω | ∀ n : ℕ, ω n = r n} :=
      ge_of_tendsto htend_real (eventually_atTop.mpr ⟨2, hlow⟩)
    exact (mul_pos (mul_pos hq₀_pos (by norm_num)) hc_pos).trans_le hge

private lemma dirac_singleton_of_ne'' {a b : ℤ} (h : a ≠ b) :
    (Measure.dirac a : Measure ℤ) {b} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton b),
    Set.indicator_of_notMem (fun hab ↦ h (Set.mem_singleton_iff.mp hab))]

private lemma paramEscapeKernel_apply_succ_succ_eq_zero_of_ne (θ : ℝ) (k : ℕ) {y : ℤ}
    (hy : y ≠ ((k + 1 : ℕ) : ℤ)) :
    paramEscapeKernel θ y {((k + 2 : ℕ) : ℤ)} = 0 := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [paramEscapeKernel_zero_state, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply,
      dirac_singleton_of_ne'' (by omega : (-1 : ℤ) ≠ ((k + 2 : ℕ) : ℤ)),
      dirac_singleton_of_ne'' (by omega : (0 : ℤ) ≠ ((k + 2 : ℕ) : ℤ)),
      dirac_singleton_of_ne'' (by omega : (1 : ℤ) ≠ ((k + 2 : ℕ) : ℤ))]
    simp
  · rw [paramEscapeKernel_ne_zero θ hy0, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
    have hstep : y + y.sign ≠ ((k + 2 : ℕ) : ℤ) := by
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]; omega
      · rw [Int.sign_eq_one_of_pos hgt]
        intro heq
        exact hy (by omega)
    rw [dirac_singleton_of_ne'' hstep,
      dirac_singleton_of_ne'' (by omega : (0 : ℤ) ≠ ((k + 2 : ℕ) : ℤ))]
    simp

private lemma invariant_real_singleton_pos_step (θ : ℝ) {π : Measure ℤ}
    (hπ : (paramEscapeKernel θ).Invariant π) :
    ∀ N : ℕ, π.real {((N + 1 : ℕ) : ℤ)} =
      π.real {(1 : ℤ)} * ∏ k ∈ Finset.range N, (1 - 1 / (1 + |θ| * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  have hbal := Kernel.invariant_iff_singleton.mp hπ
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep_enn : π {((N + 2 : ℕ) : ℤ)} =
        π {((N + 1 : ℕ) : ℤ)} *
          paramEscapeKernel θ ((N + 1 : ℕ) : ℤ) {((N + 2 : ℕ) : ℤ)} := by
      rw [← hbal ((N + 2 : ℕ) : ℤ), tsum_eq_single ((N + 1 : ℕ) : ℤ)]
      intro y hy
      rw [paramEscapeKernel_apply_succ_succ_eq_zero_of_ne θ N hy, mul_zero]
    have hstep_real : π.real {((N + 2 : ℕ) : ℤ)} =
        π.real {((N + 1 : ℕ) : ℤ)} * (1 - 1 / (1 + |θ| * ((N + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [Measure.real, hstep_enn, ENNReal.toReal_mul, step_toReal_succ θ N]
      rfl
    rw [show N + 1 + 1 = N + 2 from rfl, hstep_real, ih, Finset.prod_range_succ, mul_assoc]

/-- For every `θ ≠ 0`, `paramEscapeKernel θ` admits **no** invariant probability distribution on
`ℤ`. -/
theorem not_exists_invariant_paramEscapeKernel_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    ¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧ (paramEscapeKernel θ).Invariant π := by
  rintro ⟨π, hprob, hπ⟩
  have := hprob
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_forall_le_prod_stepProb hθ
  have hrec := invariant_real_singleton_pos_step θ hπ
  have hπ1_real_zero : π.real {(1 : ℤ)} = 0 := by
    by_contra hne
    have hπ1_pos : 0 < π.real {(1 : ℤ)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hlower : ∀ N : ℕ, c * π.real {(1 : ℤ)} ≤ π.real {((N + 1 : ℕ) : ℤ)} := by
      intro N
      rw [hrec N, mul_comm]
      exact mul_le_mul_of_nonneg_left (hc_le N) hπ1_pos.le
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (c * π.real {(1 : ℤ)}))
    have hsum_le_one : ∑ N ∈ Finset.range M, π.real {((N + 1 : ℕ) : ℤ)} ≤ 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
          (fun N : ℕ ↦ ({((N + 1 : ℕ) : ℤ)} : Set ℤ)) :=
        fun i _ j _ hij ↦ Set.disjoint_singleton.mpr (by omega)
      have henn : ∑ N ∈ Finset.range M, π {((N + 1 : ℕ) : ℤ)} ≤ 1 := by
        rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
        exact prob_le_one
      have htr := ENNReal.toReal_mono ENNReal.one_ne_top henn
      rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _)] at htr
    have hM_le : (M : ℝ) * (c * π.real {(1 : ℤ)}) ≤ 1 := by
      calc
        (M : ℝ) * (c * π.real {(1 : ℤ)})
          = ∑ _N ∈ Finset.range M, c * π.real {(1 : ℤ)} := by simp
        _ ≤ ∑ N ∈ Finset.range M, π.real {((N + 1 : ℕ) : ℤ)} :=
          Finset.sum_le_sum fun N _ ↦ hlower N
        _ ≤ 1 := hsum_le_one
    have hgt : 1 < (M : ℝ) * (c * π.real {(1 : ℤ)}) := by
      have := mul_lt_mul_of_pos_right hM (mul_pos hc_pos hπ1_pos)
      rwa [one_div_mul_cancel (mul_pos hc_pos hπ1_pos).ne'] at this
    linarith
  have hπ1_zero : π {(1 : ℤ)} = 0 :=
    (ENNReal.toReal_eq_zero_iff (π {(1 : ℤ)})).mp hπ1_real_zero |>.resolve_right
      (measure_ne_top π _)
  have hbal := Kernel.invariant_iff_singleton.mp hπ
  have hπ0_zero : π {(0 : ℤ)} = 0 := by
    have h1 := hbal 1
    rw [hπ1_zero, tsum_eq_zero_iff] at h1
    have h01 := h1 0
    rw [paramEscapeKernel_zero_apply_one] at h01
    exact (mul_eq_zero.mp h01).resolve_right (by norm_num)
  have hall_zero : ∀ y : ℤ, π {y} = 0 := by
    have h0 := hbal 0
    rw [hπ0_zero, tsum_eq_zero_iff] at h0
    intro y
    have hy0 := h0 y
    have hker_ne : paramEscapeKernel θ y {0} ≠ 0 := by
      by_cases hy : y = 0
      · subst hy; norm_num [paramEscapeKernel_zero_apply_zero]
      · rw [paramEscapeKernel_apply_zero_of_ne_zero θ hy]
        exact (ENNReal.ofReal_pos.mpr (resetProb_pos θ y)).ne'
    exact (mul_eq_zero.mp hy0).resolve_right hker_ne
  have hπ_eq_zero : π = 0 := Measure.ext_iff_singleton.mpr fun y ↦ by simp [hall_zero y]
  exact IsProbabilityMeasure.ne_zero π hπ_eq_zero

end Papers.arxiv_2610_04069

end

end

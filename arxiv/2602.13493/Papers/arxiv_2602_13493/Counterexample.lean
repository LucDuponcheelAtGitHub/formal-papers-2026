/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Godavarti, "Convergence of
   Differential Entropies -- II", arXiv:2602.13493 (v2), https://arxiv.org/abs/2602.13493v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_13493.BoundedDomain

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexample to the Moving-Exponent Godavarti–Hero Conjecture

Formalizes Section 5 of Mahesh Godavarti,
*Convergence of Differential Entropies -- II* (`arXiv:2602.13493v2`):

* `GodavartiHeroMovingExponentConjecture`, `godavartiHeroMovingExponentConjecture_def`,
  `godavartiHeroMovingExponentConjecture_iff`: formal statement of the moving-exponent
  Godavarti–Hero conjecture (`α_n ↓ 1` strictly, `sup_n ∫ f_n |log f_n|^{α_n} < ∞` implies
  `H(f_n) → H(f)` under a.e. convergence).
* `ghCounterLimit`, `ghCounterDensity`, `ghCounterExponent`: the explicit `[0, 1]` density
  family (indexed by `m = n + 2 ≥ 2`) with spike height `e^m` on `[0, e^{-m}/m]` and strictly
  decreasing moving exponent `α_n = 1 + 1 / log (n + 2) ↓ 1`.
* `godavarti_hero_counterexample`,
  `not_godavartiHeroMovingExponentConjecture`: disproof of `GodavartiHeroMovingExponentConjecture`.
* `not_exists_superlinear_le_ghCounterExponent`,
  `not_uniformIntegrable_ghCounterDensity_entropy`,
  `tendsto_rpow_moment_ghCounterDensity_atTop`:
  section remarks showing why no single superlinear Orlicz test function `Ψ` is dominated by all
  `t^{α_n}`, why `{f_n |log f_n|}` fails uniform integrability via Theorem 7, and why every
  fixed `α > 1` moment diverges along
  `ghCounterDensity`.

## Main declarations

* `Papers.arxiv_2602_13493.GodavartiHeroMovingExponentConjecture`
* `Papers.arxiv_2602_13493.godavartiHeroMovingExponentConjecture_def`
* `Papers.arxiv_2602_13493.godavartiHeroMovingExponentConjecture_iff`
* `Papers.arxiv_2602_13493.ghCounterLimit`
* `Papers.arxiv_2602_13493.ghCounterExponent`
* `Papers.arxiv_2602_13493.ghCounterDensity`
* `Papers.arxiv_2602_13493.godavarti_hero_counterexample`
* `Papers.arxiv_2602_13493.not_godavartiHeroMovingExponentConjecture`
* `Papers.arxiv_2602_13493.not_exists_superlinear_le_ghCounterExponent`
* `Papers.arxiv_2602_13493.not_uniformIntegrable_ghCounterDensity_entropy`
* `Papers.arxiv_2602_13493.tendsto_rpow_moment_ghCounterDensity_atTop`

## Source correspondence

* Section 5 GH Conjecture: `GodavartiHeroMovingExponentConjecture`,
  `godavartiHeroMovingExponentConjecture_def`, `godavartiHeroMovingExponentConjecture_iff`
* `\label{thm:counter}`: `ghCounterLimit`, `ghCounterExponent`, `ghCounterDensity`,
  `isProbabilityDensity_ghCounterLimit`, `isProbabilityDensity_ghCounterDensity`,
  `ghCounterExponent_properties`, `tendsto_ae_ghCounterDensity`,
  `integrable_and_bddAbove_ghCounterDensity_movingExponent`,
  `tendsto_shannonDiffEntropy_ghCounterDensity`, `godavarti_hero_counterexample`,
  `not_godavartiHeroMovingExponentConjecture`
* Section 5 post-proof failure mechanism remarks:
  `not_exists_superlinear_le_ghCounterExponent`,
  `not_uniformIntegrable_ghCounterDensity_entropy`,
  `tendsto_rpow_moment_ghCounterDensity_atTop`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal

universe u

/-- **Godavarti–Hero moving-exponent conjecture** (Section 5 of `arXiv:2602.13493v2`): if `{f_n}`
and `f` are Lebesgue probability densities on `E` with `H(f)` finite, `f_n → f` almost
everywhere, and `sup_n ∫ x, f_n(x) |log f_n(x)|^{α_n} < ∞` for a strictly decreasing sequence
`α_n ↓ 1`, then `H(f_n) → H(f)`. -/
def GodavartiHeroMovingExponentConjecture : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    (f_seq : ℕ → E → ℝ) (f : E → ℝ) (α : ℕ → ℝ),
    (∀ n, IsProbabilityDensity (f_seq n)) →
    IsProbabilityDensity f →
    Integrable (fun x ↦ f x * Real.log (f x)) volume →
    (∀ᵐ x ∂(volume : Measure E), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) →
    StrictAnti α →
    (∀ n, 1 < α n) →
    Tendsto α atTop (𝓝 1) →
    (∀ n, Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ α n) volume) →
    BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ α n) →
    Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f))

/-- Definitional unfolding of `GodavartiHeroMovingExponentConjecture`. -/
theorem godavartiHeroMovingExponentConjecture_def :
    GodavartiHeroMovingExponentConjecture.{u} =
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
        [BorelSpace E] [FiniteDimensional ℝ E]
        (f_seq : ℕ → E → ℝ) (f : E → ℝ) (α : ℕ → ℝ),
        (∀ n, IsProbabilityDensity (f_seq n)) →
        IsProbabilityDensity f →
        Integrable (fun x ↦ f x * Real.log (f x)) volume →
        (∀ᵐ x ∂(volume : Measure E), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) →
        StrictAnti α →
        (∀ n, 1 < α n) →
        Tendsto α atTop (𝓝 1) →
        (∀ n, Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ α n) volume) →
        BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ α n) →
        Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) :=
  rfl

/-- Logical equivalence unfolding `GodavartiHeroMovingExponentConjecture`. -/
theorem godavartiHeroMovingExponentConjecture_iff :
    GodavartiHeroMovingExponentConjecture.{u} ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
        [BorelSpace E] [FiniteDimensional ℝ E]
        (f_seq : ℕ → E → ℝ) (f : E → ℝ) (α : ℕ → ℝ),
        (∀ n, IsProbabilityDensity (f_seq n)) →
        IsProbabilityDensity f →
        Integrable (fun x ↦ f x * Real.log (f x)) volume →
        (∀ᵐ x ∂(volume : Measure E), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) →
        StrictAnti α →
        (∀ n, 1 < α n) →
        Tendsto α atTop (𝓝 1) →
        (∀ n, Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ α n) volume) →
        BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ α n) →
        Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) :=
  Iff.rfl

/-- Limiting uniform density `f = 1_{[0, 1]}` in Theorem 15. -/
noncomputable def ghCounterLimit : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)

/-- Moving exponent sequence `α_n = 1 + 1 / log (n + 2) ↓ 1` in Theorem 15,
indexed by `m = n + 2 ≥ 2`. -/
noncomputable def ghCounterExponent (n : ℕ) : ℝ :=
  1 + 1 / Real.log ((n + 2 : ℕ) : ℝ)

/-- Counterexample density sequence `f_n` supported on `[0, 1]` in Theorem 15: for `m = n + 2 ≥
2`, `e^m` on `[0, e^{-m}/m]` and
`(1 - 1/m) / (1 - e^{-m}/m)` on `(e^{-m}/m, 1]`. -/
noncomputable def ghCounterDensity (n : ℕ) : ℝ → ℝ :=
  let m : ℝ := ((n + 2 : ℕ) : ℝ)
  let δ := Real.exp (-m) / m
  let c := (1 - 1 / m) / (1 - δ)
  Set.indicator (Set.Icc (0 : ℝ) δ) (fun _ ↦ Real.exp m) +
    Set.indicator (Set.Ioc δ 1) (fun _ ↦ c)

private lemma ghCounter_delta_lt_one (n : ℕ) :
    Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) < 1 := by
  have hm_real : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hm_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hexp_le : Real.exp (-((n + 2 : ℕ) : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm_pos.le)
  rw [div_lt_one hm_pos]
  linarith

private lemma ghCounter_c_bounds (n : ℕ) :
    let m : ℝ := ((n + 2 : ℕ) : ℝ)
    let δ := Real.exp (-m) / m
    let c := (1 - 1 / m) / (1 - δ)
    1 / 2 ≤ c ∧ c < 1 := by
  intro m δ c
  have hm_real : (2 : ℝ) ≤ m := by simp [m]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hδ_lt : δ < 1 := ghCounter_delta_lt_one n
  have hden_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hexp_lt : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδ_lt_inv : δ < 1 / m := div_lt_div_of_pos_right hexp_lt hm_pos
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hδ_nn : 0 ≤ δ := div_nonneg (Real.exp_pos _).le hm_pos.le
    have hinv_le : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm_real
    linarith
  · rw [div_lt_one hden_pos]
    linarith

private lemma apply_two_disjoint_indicators {s₁ s₂ : Set ℝ} (h12 : Disjoint s₁ s₂)
    (F : ℝ → ℝ) (hF0 : F 0 = 0) (a₁ a₂ x : ℝ) :
    F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x) =
      s₁.indicator (fun _ ↦ F a₁) x + s₂.indicator (fun _ ↦ F a₂) x := by
  by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂
  · exact absurd h2 (disjoint_left.mp h12 h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, hF0]

private lemma integrable_and_integral_two_disjoint_indicators
    {s₁ s₂ : Set ℝ} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (h12 : Disjoint s₁ s₂) (hv₁ : volume s₁ < ∞) (hv₂ : volume s₂ < ∞)
    (F : ℝ → ℝ) (hF0 : F 0 = 0) (a₁ a₂ : ℝ) :
    Integrable (fun x ↦ F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x)) volume ∧
      ∫ x, F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x) =
        F a₁ * volume.real s₁ + F a₂ * volume.real s₂ := by
  have hfun : (fun x ↦ F (s₁.indicator (fun _ ↦ a₁) x + s₂.indicator (fun _ ↦ a₂) x)) =
      s₁.indicator (fun _ ↦ F a₁) + s₂.indicator (fun _ ↦ F a₂) :=
    funext fun x ↦ apply_two_disjoint_indicators h12 F hF0 a₁ a₂ x
  have hi₁ : Integrable (s₁.indicator (fun _ ↦ F a₁)) volume :=
    (integrableOn_const (C := F a₁) hv₁.ne).integrable_indicator hs₁
  have hi₂ : Integrable (s₂.indicator (fun _ ↦ F a₂)) volume :=
    (integrableOn_const (C := F a₂) hv₂.ne).integrable_indicator hs₂
  rw [hfun]
  refine ⟨hi₁.add hi₂, ?_⟩
  change ∫ x, s₁.indicator (fun _ ↦ F a₁) x + s₂.indicator (fun _ ↦ F a₂) x =
    F a₁ * volume.real s₁ + F a₂ * volume.real s₂
  rw [integral_add hi₁ hi₂, integral_indicator hs₁, integral_indicator hs₂,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_comm (volume.real s₁), mul_comm (volume.real s₂)]

private lemma integrable_and_integral_comp_ghCounterDensity
    (n : ℕ) (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    let m : ℝ := ((n + 2 : ℕ) : ℝ)
    let δ := Real.exp (-m) / m
    let c := (1 - 1 / m) / (1 - δ)
    Integrable (fun x ↦ F (ghCounterDensity n x)) volume ∧
      ∫ x, F (ghCounterDensity n x) = F (Real.exp m) * δ + F c * (1 - δ) := by
  intro m δ c
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_lt : δ < 1 := ghCounter_delta_lt_one n
  have h12 : Disjoint (Set.Icc 0 δ) (Set.Ioc δ 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hid := integrable_and_integral_two_disjoint_indicators
    measurableSet_Icc measurableSet_Ioc h12
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Ioc])
    F hF0 (Real.exp m) c
  have hrew : (fun x ↦ F (ghCounterDensity n x)) =
      fun x ↦ F ((Set.Icc 0 δ).indicator (fun _ ↦ Real.exp m) x +
        (Set.Ioc δ 1).indicator (fun _ ↦ c) x) := by
    ext x
    simp [ghCounterDensity, m, δ, c]
  refine ⟨hrew ▸ hid.1, ?_⟩
  rw [hrew, hid.2, Real.volume_real_Icc_of_le hδ_nn,
    Real.volume_real_Ioc_of_le hδ_lt.le, sub_zero]

/-- `ghCounterLimit` is a Lebesgue probability density supported on `[0, 1]` with entropy `0`. -/
theorem isProbabilityDensity_ghCounterLimit :
    IsProbabilityDensity ghCounterLimit ∧
      Integrable (fun x ↦ ghCounterLimit x * Real.log (ghCounterLimit x)) volume ∧
      shannonDiffEntropy ghCounterLimit = 0 ∧
      ∀ x ∉ Set.Icc (0 : ℝ) 1, ghCounterLimit x = 0 := by
  have hnn : ∀ x, 0 ≤ ghCounterLimit x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hint : Integrable ghCounterLimit volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hint_eq : ∫ x, ghCounterLimit x = 1 := by
    simp [ghCounterLimit, integral_indicator measurableSet_Icc,
      Real.volume_real_Icc_of_le zero_le_one]
  have hlog0 : (fun x ↦ ghCounterLimit x * Real.log (ghCounterLimit x)) = 0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [ghCounterLimit, hx]
  refine ⟨⟨hnn, hint, hint_eq⟩, hlog0 ▸ integrable_zero _ _ _,
    by rw [shannonDiffEntropy_def, hlog0]; simp, fun x hx ↦ Set.indicator_of_notMem hx _⟩

/-- Every `ghCounterDensity n` is a Lebesgue probability density supported on `[0, 1]`. -/
theorem isProbabilityDensity_ghCounterDensity (n : ℕ) :
    IsProbabilityDensity (ghCounterDensity n) ∧
      ∀ x ∉ Set.Icc (0 : ℝ) 1, ghCounterDensity n x = 0 := by
  set m : ℝ := ((n + 2 : ℕ) : ℝ)
  set δ := Real.exp (-m) / m
  set c := (1 - 1 / m) / (1 - δ)
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_lt : δ < 1 := ghCounter_delta_lt_one n
  obtain ⟨hc_lb, _⟩ := ghCounter_c_bounds n
  have hc_nn : 0 ≤ c := by linarith
  have hnn : ∀ x, 0 ≤ ghCounterDensity n x := fun x ↦
    add_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x)
      (Set.indicator_nonneg (fun _ _ ↦ hc_nn) x)
  have hid := integrable_and_integral_comp_ghCounterDensity n id rfl
  refine ⟨⟨hnn, hid.1, ?_⟩, fun x hx ↦ ?_⟩
  · change ∫ x, id (ghCounterDensity n x) = 1
    rw [hid.2]
    dsimp only [id]
    have hden_ne : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ_lt.ne'
    have hexp_mul : Real.exp m * Real.exp (-m) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hspike : Real.exp m * δ = 1 / m := by
      dsimp [δ]
      calc Real.exp m * (Real.exp (-m) / m)
          = (Real.exp m * Real.exp (-m)) / m := by ring
        _ = 1 / m := by rw [hexp_mul]
    have hbg : c * (1 - δ) = 1 - 1 / m := by
      dsimp [c]
      exact div_mul_cancel₀ _ hden_ne
    rw [hspike, hbg]
    ring
  · have hx1 : x ∉ Set.Icc 0 δ := fun h ↦ hx ⟨h.1, h.2.trans hδ_lt.le⟩
    have hx2 : x ∉ Set.Ioc δ 1 := fun h ↦ hx ⟨hδ_nn.trans h.1.le, h.2⟩
    dsimp only [ghCounterDensity, m, δ, c]
    rw [Pi.add_apply, Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, add_zero]

/-- Properties of `ghCounterExponent`: `StrictAnti`, strictly above `1`, and limit `1`. -/
theorem ghCounterExponent_properties :
    StrictAnti ghCounterExponent ∧ (∀ n, 1 < ghCounterExponent n) ∧
      Tendsto ghCounterExponent atTop (𝓝 1) := by
  have hlog_pos : ∀ n : ℕ, 0 < Real.log ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    refine Real.log_pos ?_
    exact_mod_cast (by omega : 1 < n + 2)
  refine ⟨fun i j hij ↦ ?_, fun n ↦ by simpa [ghCounterExponent] using hlog_pos n, ?_⟩
  · simp only [ghCounterExponent, add_lt_add_iff_left]
    refine one_div_lt_one_div_of_lt (hlog_pos i) (Real.log_lt_log (by positivity) ?_)
    exact_mod_cast Nat.add_lt_add_right hij 2
  · have hshift : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hlim : Tendsto (fun n : ℕ ↦ 1 + 1 / Real.log ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hshift))
    change Tendsto (fun n : ℕ ↦ 1 + 1 / Real.log ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1)
    simpa using hlim

/-- Almost everywhere convergence `ghCounterDensity n → ghCounterLimit` on `ℝ`. -/
theorem tendsto_ae_ghCounterDensity :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ ghCounterDensity n x) atTop (𝓝 (ghCounterLimit x)) := by
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have hconst : (fun n ↦ ghCounterDensity n x) = fun _ ↦ 0 := funext fun n ↦
      (isProbabilityDensity_ghCounterDensity n).2 x fun h ↦ by linarith [h.1]
    have hlim0 : ghCounterLimit x = 0 :=
      isProbabilityDensity_ghCounterLimit.2.2.2 x fun h ↦ by linarith [h.1]
    rw [hconst, hlim0]
    exact tendsto_const_nhds
  · by_cases hx1 : x ≤ 1
    · have hlim1 : ghCounterLimit x = 1 :=
        Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hx_pos.le, hx1⟩) _
      obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
      have hev : ∀ᶠ n in atTop, ghCounterDensity n x =
          (1 - 1 / ((n + 2 : ℕ) : ℝ)) /
            (1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        set m : ℝ := ((n + 2 : ℕ) : ℝ)
        have hN_le : (N : ℝ) ≤ m := by
          simpa [m] using (Nat.cast_le (α := ℝ)).mpr (by omega : N ≤ n + 2)
        have hm_pos : (0 : ℝ) < m := by positivity
        have hexp_le : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm_pos.le)
        have hδ_lt_x : Real.exp (-m) / m < x := by
          have h1 : x⁻¹ < m := hN.trans_le hN_le
          have h2 : m⁻¹ < x := (inv_lt_comm₀ hx_pos hm_pos).mp h1
          calc Real.exp (-m) / m
              ≤ 1 / m := div_le_div_of_nonneg_right hexp_le hm_pos.le
            _ = m⁻¹ := one_div _
            _ < x := h2
        have hnot1 : x ∉ Set.Icc 0 (Real.exp (-m) / m) := fun h ↦ not_le.mpr hδ_lt_x h.2
        have hin2 : x ∈ Set.Ioc (Real.exp (-m) / m) 1 := ⟨hδ_lt_x, hx1⟩
        dsimp only [ghCounterDensity]
        change (Set.Icc 0 (Real.exp (-m) / m)).indicator (fun _ ↦ Real.exp m) x +
            (Set.Ioc (Real.exp (-m) / m) 1).indicator
              (fun _ ↦ (1 - 1 / m) / (1 - Real.exp (-m) / m)) x =
          (1 - 1 / m) / (1 - Real.exp (-m) / m)
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hin2, zero_add]
      rw [hlim1]
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      have hshift : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have hnum : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hshift)
      have hden_tail :
          Tendsto (fun n : ℕ ↦ Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hshift)
        exact div_le_div_of_nonneg_right
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
      have hden :
          Tendsto (fun n : ℕ ↦ 1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ))
            atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hden_tail
      have hdiv := hnum.div hden (by norm_num)
      simpa [Pi.div_def] using hdiv
    · push Not at hx1
      have hconst : (fun n ↦ ghCounterDensity n x) = fun _ ↦ 0 := funext fun n ↦
        (isProbabilityDensity_ghCounterDensity n).2 x fun h ↦ by linarith [h.2]
      have hlim0 : ghCounterLimit x = 0 :=
        isProbabilityDensity_ghCounterLimit.2.2.2 x fun h ↦ by linarith [h.2]
      rw [hconst, hlim0]
      exact tendsto_const_nhds

/-- Moving-exponent integrability and uniform bound
`∫ x, ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ ghCounterExponent n ≤ exp 1 + 1`
in Theorem 15. -/
theorem integrable_and_bddAbove_ghCounterDensity_movingExponent :
    (∀ n, Integrable (fun x ↦
        ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ ghCounterExponent n) volume) ∧
      BddAbove (Set.range fun n ↦
        ∫ x, ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ ghCounterExponent n) := by
  have hbound : ∀ n,
      Integrable (fun x ↦
        ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ ghCounterExponent n) volume ∧
      ∫ x, ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ ghCounterExponent n ≤
        Real.exp 1 + 1 := by
    intro n
    set α := ghCounterExponent n
    have hα_gt : 1 < α := ghCounterExponent_properties.2.1 n
    have hα_pos : 0 < α := zero_lt_one.trans hα_gt
    have hF0 : (0 : ℝ) * |Real.log 0| ^ α = 0 := by simp [Real.zero_rpow hα_pos.ne']
    set m : ℝ := ((n + 2 : ℕ) : ℝ)
    have hm_real : (2 : ℝ) ≤ m := by simp [m]
    have hm_pos : (0 : ℝ) < m := by positivity
    set δ := Real.exp (-m) / m
    set c := (1 - 1 / m) / (1 - δ)
    have hδ_lt : δ < 1 := ghCounter_delta_lt_one n
    obtain ⟨hc_lb, hc_lt⟩ := ghCounter_c_bounds n
    have hc_pos : 0 < c := by linarith
    have hid := integrable_and_integral_comp_ghCounterDensity n (fun t ↦ t * |Real.log t| ^ α) hF0
    refine ⟨hid.1, ?_⟩
    change ∫ x, (fun t ↦ t * |Real.log t| ^ α) (ghCounterDensity n x) ≤ Real.exp 1 + 1
    rw [hid.2]
    have hα_sub : α - 1 = 1 / Real.log m := by
      simp [α, ghCounterExponent, m]
    have hlog_m_pos : 0 < Real.log m := Real.log_pos (by linarith)
    have hspike_term :
        Real.exp m * |Real.log (Real.exp m)| ^ α * δ = Real.exp 1 := by
      rw [Real.log_exp, abs_of_nonneg hm_pos.le]
      have hexp_mul : Real.exp m * Real.exp (-m) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrpow_split : m ^ α / m = m ^ (α - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one m]
        rw [← Real.rpow_sub hm_pos]
      have hrpow_e : m ^ (α - 1) = Real.exp 1 := by
        rw [hα_sub, Real.rpow_def_of_pos hm_pos, mul_one_div_cancel hlog_m_pos.ne']
      calc Real.exp m * m ^ α * (Real.exp (-m) / m)
          = (Real.exp m * Real.exp (-m)) * (m ^ α / m) := by ring
        _ = 1 * Real.exp 1 := by rw [hexp_mul, hrpow_split, hrpow_e]
        _ = Real.exp 1 := one_mul _
    have hlog_c_neg : Real.log c < 0 := Real.log_neg hc_pos hc_lt
    have hlog_c_le_one : |Real.log c| ≤ 1 := by
      rw [abs_of_neg hlog_c_neg]
      have h1 : -Real.log c ≤ Real.log 2 := by
        rw [← Real.log_inv]
        refine Real.log_le_log (inv_pos.mpr hc_pos) ?_
        rw [inv_le_comm₀ hc_pos (by norm_num)]
        linarith
      have h2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      linarith
    have hbg_term : c * |Real.log c| ^ α * (1 - δ) ≤ 1 := by
      have hrpow_le : |Real.log c| ^ α ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hlog_c_le_one hα_pos.le
      have h1 : c * |Real.log c| ^ α ≤ 1 := by nlinarith
      have h2 : 1 - δ ≤ 1 := sub_le_self 1 (by positivity)
      have h3 : 0 ≤ c * |Real.log c| ^ α :=
        mul_nonneg hc_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
      nlinarith
    linarith
  exact ⟨fun n ↦ (hbound n).1, ⟨Real.exp 1 + 1, by rintro _ ⟨n, rfl⟩; exact (hbound n).2⟩⟩

/-- Differential entropies `shannonDiffEntropy (ghCounterDensity n)` converge to `-1`, whereas
`shannonDiffEntropy ghCounterLimit = 0` in Theorem 15. -/
theorem tendsto_shannonDiffEntropy_ghCounterDensity :
    Tendsto (fun n ↦ shannonDiffEntropy (ghCounterDensity n)) atTop (𝓝 (-1)) ∧
      ¬ Tendsto (fun n ↦ shannonDiffEntropy (ghCounterDensity n)) atTop
          (𝓝 (shannonDiffEntropy ghCounterLimit)) := by
  have heq_all : ∀ n : ℕ, shannonDiffEntropy (ghCounterDensity n) =
      -1 - (1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)) *
        (((1 - 1 / ((n + 2 : ℕ) : ℝ)) /
            (1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ))) *
          Real.log ((1 - 1 / ((n + 2 : ℕ) : ℝ)) /
            (1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)))) := by
    intro n
    set m : ℝ := ((n + 2 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by positivity
    set δ := Real.exp (-m) / m
    set c := (1 - 1 / m) / (1 - δ)
    have hid := integrable_and_integral_comp_ghCounterDensity n (fun t ↦ t * Real.log t) (by simp)
    rw [shannonDiffEntropy_def]
    change -(∫ x, (fun t ↦ t * Real.log t) (ghCounterDensity n x)) = _
    rw [hid.2, Real.log_exp]
    have hexp_mul : Real.exp m * Real.exp (-m) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hspike : Real.exp m * m * δ = 1 := by
      dsimp [δ]
      calc Real.exp m * m * (Real.exp (-m) / m)
          = (Real.exp m * Real.exp (-m)) * (m / m) := by ring
        _ = 1 * 1 := by rw [hexp_mul, div_self hm_pos.ne']
        _ = 1 := mul_one 1
    rw [hspike]
    ring
  have hlim : Tendsto (fun n ↦ shannonDiffEntropy (ghCounterDensity n)) atTop (𝓝 (-1)) := by
    refine Tendsto.congr (fun n ↦ (heq_all n).symm) ?_
    have hshift : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hδ_lim :
        Tendsto (fun n : ℕ ↦ Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hshift)
      exact div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    have h1mδ :
        Tendsto (fun n : ℕ ↦ 1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ))
          atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hδ_lim
    have hnum : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hshift)
    have hc_lim : Tendsto
        (fun n : ℕ ↦ (1 - 1 / ((n + 2 : ℕ) : ℝ)) /
          (1 - Real.exp (-((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)))
        atTop (𝓝 1) := by
      simpa [Pi.div_def] using hnum.div h1mδ (by norm_num)
    have hml_lim := Real.continuous_mul_log.continuousAt.tendsto.comp hc_lim
    have hbg_lim := h1mδ.mul hml_lim
    have hfull := (tendsto_const_nhds (x := (-1 : ℝ))).sub hbg_lim
    simpa using hfull
  refine ⟨hlim, fun h0 ↦ ?_⟩
  rw [isProbabilityDensity_ghCounterLimit.2.2.1] at h0
  have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique hlim h0
  norm_num at heq

private lemma tendstoInMeasure_ghCounterDensity :
    TendstoInMeasure volume ghCounterDensity atTop ghCounterLimit :=
  (tendstoInMeasure_of_tendsto_ae_pdf
    (fun n ↦ (isProbabilityDensity_ghCounterDensity n).1)
    isProbabilityDensity_ghCounterLimit.1
    tendsto_ae_ghCounterDensity).2

/-- **Theorem 15 (`\label{thm:counter}`, Counterexample to the GH conjecture)**: there exist
probability densities `{f_n}` and `f` on `[0, 1]` with finite entropies and strictly decreasing
exponents `α_n ↓ 1` such that `f_n → f` a.e. (hence in measure and in `L¹`),
`sup_n ∫₀¹ f_n |log f_n|^{α_n} dx < ∞`, and `H(f_n) ↛ H(f)`. -/
theorem godavarti_hero_counterexample :
    ∃ (f_seq : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (α : ℕ → ℝ),
      (∀ n, IsProbabilityDensity (f_seq n)) ∧
      IsProbabilityDensity f ∧
      (∀ n x, x ∉ Set.Icc (0 : ℝ) 1 → f_seq n x = 0) ∧
      (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0) ∧
      (∀ n, Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      Integrable (fun x ↦ f x * Real.log (f x)) volume ∧
      (∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) ∧
      TendstoInMeasure volume f_seq atTop f ∧
      Tendsto (fun n ↦ ∫ x, ‖f_seq n x - f x‖) atTop (𝓝 0) ∧
      StrictAnti α ∧
      (∀ n, 1 < α n) ∧
      Tendsto α atTop (𝓝 1) ∧
      (∀ n, Integrable (fun x ↦ f_seq n x * |Real.log (f_seq n x)| ^ α n) volume) ∧
      BddAbove (Set.range fun n ↦ ∫ x, f_seq n x * |Real.log (f_seq n x)| ^ α n) ∧
      ¬ Tendsto (fun n ↦ shannonDiffEntropy (f_seq n)) atTop (𝓝 (shannonDiffEntropy f)) := by
  have hl1 := (tendstoInMeasure_of_tendsto_ae_pdf
    (fun n ↦ (isProbabilityDensity_ghCounterDensity n).1)
    isProbabilityDensity_ghCounterLimit.1
    tendsto_ae_ghCounterDensity).1
  exact ⟨ghCounterDensity, ghCounterLimit, ghCounterExponent,
    fun n ↦ (isProbabilityDensity_ghCounterDensity n).1,
    isProbabilityDensity_ghCounterLimit.1,
    fun n ↦ (isProbabilityDensity_ghCounterDensity n).2,
    isProbabilityDensity_ghCounterLimit.2.2.2,
    fun n ↦ (integrable_and_integral_comp_ghCounterDensity n (fun t ↦ t * Real.log t) (by simp)).1,
    isProbabilityDensity_ghCounterLimit.2.1,
    tendsto_ae_ghCounterDensity,
    tendstoInMeasure_ghCounterDensity,
    hl1,
    ghCounterExponent_properties.1,
    ghCounterExponent_properties.2.1,
    ghCounterExponent_properties.2.2,
    integrable_and_bddAbove_ghCounterDensity_movingExponent.1,
    integrable_and_bddAbove_ghCounterDensity_movingExponent.2,
    tendsto_shannonDiffEntropy_ghCounterDensity.2⟩

/-- **Refutation of the Godavarti–Hero moving-exponent conjecture** (Section 5 of
`arXiv:2602.13493v2`). -/
theorem not_godavartiHeroMovingExponentConjecture :
    ¬ GodavartiHeroMovingExponentConjecture.{0} := by
  intro hconj
  obtain ⟨f_seq, f, α, hf_seq, hf, _, _, _, hf_ent, hae, _, _,
      hstrict, h1, hα1, hint, hbdd, hnot⟩ :=
    godavarti_hero_counterexample
  exact hnot (hconj ℝ f_seq f α hf_seq hf hf_ent hae hstrict h1 hα1 hint hbdd)

/-- **Section 5 remark (failure of single Orlicz domination)**: no superlinear function
`Ψ : ℝ → ℝ` (`Ψ(t)/t → ∞`) can satisfy `Ψ(t) ≤ t^{ghCounterExponent n}` for all `n` and
all sufficiently large `t`. -/
theorem not_exists_superlinear_le_ghCounterExponent :
    ¬ ∃ Ψ : ℝ → ℝ, Tendsto (fun t ↦ Ψ t / t) atTop atTop ∧
      ∃ T ≥ 1, ∀ n, ∀ t ≥ T, Ψ t ≤ t ^ ghCounterExponent n := by
  rintro ⟨Ψ, hsup, T, hT1, hle⟩
  obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.mp hsup 2
  set t : ℝ := max T (max t₀ 2)
  have htT : T ≤ t := le_max_left _ _
  have htt₀ : t₀ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht2 : 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht_pos : 0 < t := by linarith
  have hdiv2 : 2 ≤ Ψ t / t := ht₀ t htt₀
  have h2t_le : 2 * t ≤ Ψ t := (le_div_iff₀ ht_pos).mp hdiv2
  have hrpow_tendsto : Tendsto (fun n ↦ t ^ ghCounterExponent n) atTop (𝓝 (t ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow ht_pos.ne').tendsto.comp ghCounterExponent_properties.2.2
  rw [Real.rpow_one] at hrpow_tendsto
  have hle_lim : Ψ t ≤ t := ge_of_tendsto hrpow_tendsto (Eventually.of_forall fun n ↦ hle n t htT)
  linarith

/-- **Section 5 remark (failure of uniform integrability via Theorem 7)**: because
`ghCounterDensity` is supported on the bounded domain `[0, 1]` and its differential entropy does not
converge to `shannonDiffEntropy ghCounterLimit`, Theorem 7 (`\label{prop:compact-iff}`,
`bounded_domain_entropy_tendsto_iff`) implies that `{f_n |log f_n|}` is not uniformly integrable. -/
theorem not_uniformIntegrable_ghCounterDensity_entropy :
    ¬ UniformIntegrable
        (fun n x ↦ ghCounterDensity n x * |Real.log (ghCounterDensity n x)|) 1 volume := by
  intro hUI
  have hconv := (bounded_domain_entropy_tendsto_iff (Ω := Set.Icc (0 : ℝ) 1) isCompact_Icc.isBounded
    (fun n ↦ (isProbabilityDensity_ghCounterDensity n).1)
    isProbabilityDensity_ghCounterLimit.1
    (fun n ↦ (isProbabilityDensity_ghCounterDensity n).2)
    isProbabilityDensity_ghCounterLimit.2.2.2
    tendstoInMeasure_ghCounterDensity
    isProbabilityDensity_ghCounterLimit.2.1).mpr hUI
  exact tendsto_shannonDiffEntropy_ghCounterDensity.2 hconv.2

/-- **Section 5 remark (divergence of every fixed-`α` moment along the counterexample)**: for
every fixed `α > 1`, `∫ x, ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ α → ∞`
as `n → ∞`. -/
theorem tendsto_rpow_moment_ghCounterDensity_atTop {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n ↦ ∫ x, ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ α)
      atTop atTop := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hle : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) ^ (α - 1) ≤
        ∫ x, ghCounterDensity n x * |Real.log (ghCounterDensity n x)| ^ α := by
    intro n
    set m : ℝ := ((n + 2 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by positivity
    set δ := Real.exp (-m) / m
    set c := (1 - 1 / m) / (1 - δ)
    have hδ_lt : δ < 1 := ghCounter_delta_lt_one n
    obtain ⟨hc_lb, _⟩ := ghCounter_c_bounds n
    have hc_nn : 0 ≤ c := by linarith
    have hF0 : (0 : ℝ) * |Real.log 0| ^ α = 0 := by simp [Real.zero_rpow hα_pos.ne']
    have hid := integrable_and_integral_comp_ghCounterDensity n (fun t ↦ t * |Real.log t| ^ α) hF0
    change m ^ (α - 1) ≤ ∫ x, (fun t ↦ t * |Real.log t| ^ α) (ghCounterDensity n x)
    rw [hid.2, Real.log_exp, abs_of_nonneg hm_pos.le]
    have hexp_mul : Real.exp m * Real.exp (-m) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrpow_split : m ^ α / m = m ^ (α - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one m]
      rw [← Real.rpow_sub hm_pos]
    have hspike : Real.exp m * m ^ α * δ = m ^ (α - 1) := by
      dsimp [δ]
      calc Real.exp m * m ^ α * (Real.exp (-m) / m)
          = (Real.exp m * Real.exp (-m)) * (m ^ α / m) := by ring
        _ = 1 * (m ^ α / m) := by rw [hexp_mul]
        _ = m ^ (α - 1) := by rw [one_mul, hrpow_split]
    have hbg_nn : 0 ≤ c * |Real.log c| ^ α * (1 - δ) :=
      mul_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg (abs_nonneg _) _)) (sub_nonneg.mpr hδ_lt.le)
    linarith
  have hshift : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hrpow_top : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp hshift
  exact tendsto_atTop_mono hle hrpow_top

end Papers.arxiv_2602_13493

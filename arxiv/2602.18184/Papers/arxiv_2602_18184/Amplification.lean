module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2602_18184.Defs
public import Papers.arxiv_2602_18184.IndependentBounds
public import Papers.arxiv_2602_18184.PoissonGammaMoments
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import PaperLib.Probability.Copula.Measure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Quantile
import TauCeti.Probability.Distributions.Poisson.StochasticOrder
import TauCeti.Probability.Quantile

/-!
# Amplification of Partial-Sum Deviations Under Shared Gamma Mixing

Formalizes Section 5.3 (`prop:amplification`) of Doumas and Spektor (`arXiv:2602.18184v2`) under
standard Lean axioms via supermodularity of `prefixAbsMax` and monotone Poisson quantile coupling:
moment-matching (`moment_matched_nb_params_eq`, `moment_matched_nb_law_eq`), supermodularity
(`prefixAbsMax_supermodular_pair`, `prefixAbsMax_monotone_supermodular`,
`maxAbsPartialSum_supermodular`), non-strict/strict amplification
(`amplification_under_gamma_mixing`, `amplification_under_gamma_mixing_strict`, variants), and
`amplification_eq_at_theta_one_zero`.

* Source (`paper_corrected_final_version.tex` §5.3, `prop:amplification`, L626–663): strict
  inequality requires `∃ i < j, 0 < θ i ∧ 0 < θ j` rather than merely `n ≥ 2` and `θ` non-constant
  (since `n = 2`, `θ = ![1, 0]` has equality).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2602_18184

/-! ### Section 1: Exact Moment-Matching Equivalence -/

/-- Exact matching of both NB mean and NB variance to the Poisson-Gamma marginal moments forces
the shape and success probability to equal `(α, β / (β + θ))` whenever `0 < θ`. -/
theorem moment_matched_nb_params_eq {α β r p : ℝ} {θ : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hmean : nbMean r p = α * (θ : ℝ) / β)
    (hvar : nbVariance r p = α * (θ : ℝ) * (β + θ) / β ^ 2) : r = α ∧ p = β / (β + θ) := by
  have hμ : 0 < α * (θ : ℝ) / β := hmean ▸ nbMean_pos hr hp0 hp1
  have htw := nb_tweedie_variance_eq hr.ne' hp0.ne'
  rw [hmean, hvar, tweedieDispersion_def] at htw
  have htw_alpha : α * (θ : ℝ) * (β + θ) / β ^ 2 =
      α * (θ : ℝ) / β + α⁻¹ * (α * (θ : ℝ) / β) ^ 2 := by field_simp [hα.ne', hβ.ne']
  have hr_eq : r = α := inv_inj.mp (mul_right_cancel₀ (sq_pos_of_pos hμ).ne' (by linarith))
  rw [nbMean_def, hr_eq] at hmean
  have hratio : (1 - p) / p = (θ : ℝ) / β := mul_left_cancel₀ hα.ne' (by
    rw [show α * ((1 - p) / p) = α * (1 - p) / p by ring, hmean]; ring)
  rw [div_eq_div_iff hp0.ne' hβ.ne'] at hratio
  exact ⟨hr_eq, (eq_div_iff (add_pos hβ (NNReal.coe_pos.mpr hθ)).ne').mpr (by linarith)⟩

/-- When `θ = 0`, zero NB mean forces `negativeBinomialMeasure r p = Measure.dirac 0`, matching
`negativeBinomialMeasure α (β / (β + 0))`. -/
theorem moment_matched_nb_law_eq_zero {α β r p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hmean : nbMean r p = 0) :
    negativeBinomialMeasure r p = Measure.dirac 0 ∧
      negativeBinomialMeasure α (β / (β + (0 : ℝ≥0))) = Measure.dirac 0 := by
  rw [nbMean_def, div_eq_zero_iff] at hmean
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp (hmean.resolve_right hp0.ne') with rfl | h1mp
    · exact negativeBinomialMeasure_zero hp0 hp1
    · exact (show p = 1 by linarith) ▸
        negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hr
  · rw [NNReal.coe_zero, add_zero, div_self hβ.ne']
    exact negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hα.le

/-- For every nonnegative weight `θ : ℝ≥0`, exact NB mean and variance matching forces
`negativeBinomialMeasure r p = negativeBinomialMeasure α (β / (β + θ))`. -/
theorem moment_matched_nb_law_eq {α β r p : ℝ} {θ : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hmean : nbMean r p = α * (θ : ℝ) / β)
    (hvar : nbVariance r p = α * (θ : ℝ) * (β + θ) / β ^ 2) :
    negativeBinomialMeasure r p = negativeBinomialMeasure α (β / (β + θ)) := by
  rcases eq_or_lt_of_le θ.coe_nonneg with hθ0 | hθ_pos
  · obtain rfl : θ = 0 := NNReal.coe_eq_zero.mp hθ0.symm
    simp only [NNReal.coe_zero, mul_zero, zero_div] at hmean
    have h := moment_matched_nb_law_eq_zero hα hβ hr hp0 hp1 hmean; exact h.1.trans h.2.symm
  · have hmean_pos : 0 < nbMean r p := hmean ▸ div_pos (mul_pos hα hθ_pos) hβ
    have hr_pos : 0 < r := lt_of_le_of_ne hr fun h ↦ by simp [nbMean_def, ← h] at hmean_pos
    have hp1_lt : p < 1 := lt_of_le_of_ne hp1 fun h ↦ by simp [nbMean_def, h] at hmean_pos
    rcases moment_matched_nb_params_eq hα hβ (NNReal.coe_pos.mp hθ_pos)
      hr_pos hp0 hp1_lt hmean hvar with ⟨rfl, rfl⟩; rfl

/-! ### Section 2: Prefix-Max Functional and Supermodularity -/

/-- Running maximum absolute centered partial sum `max_k |∑_{i ≤ k} (x i - μ i)|` on `Fin n`. -/
def prefixAbsMax {n : ℕ} [NeZero n] (μ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ |∑ i ∈ Finset.Iic k, (x i - μ i)|

@[simp]
theorem prefixAbsMax_apply {n : ℕ} [NeZero n] (μ : Fin n → ℝ) (x : Fin n → ℝ) :
    prefixAbsMax μ x = Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin n ↦ |∑ i ∈ Finset.Iic k, (x i - μ i)| := by unfold prefixAbsMax; rfl

theorem prefixAbsMax_nonneg {n : ℕ} [NeZero n] (μ : Fin n → ℝ) (x : Fin n → ℝ) :
    0 ≤ prefixAbsMax μ x := prefixAbsMax_apply μ x ▸ (abs_nonneg _).trans
  (Finset.le_sup' (fun k : Fin n ↦ |∑ i ∈ Finset.Iic k, (x i - μ i)|) (Finset.mem_univ 0))

theorem measurable_prefixAbsMax {n : ℕ} [NeZero n] (μ : Fin n → ℝ) :
    Measurable (prefixAbsMax μ) := (show prefixAbsMax μ = Finset.univ.sup' Finset.univ_nonempty
      fun k (x : Fin n → ℝ) ↦ |∑ i ∈ Finset.Iic k, (x i - μ i)| from by
    ext x; rw [prefixAbsMax_apply, Finset.sup'_apply]) ▸
  Finset.measurable_sup' _ fun k _ ↦ continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).sub measurable_const)

theorem maxAbsPartialSum_eq_prefixAbsMax {Ω : Type*} {n : ℕ} [NeZero n]
    (X : Fin n → Ω → ℕ) (μ : Fin n → ℝ) (ω : Ω) :
    maxAbsPartialSum X μ ω = prefixAbsMax μ (fun i ↦ (X i ω : ℝ)) := by
  rw [maxAbsPartialSum_apply, prefixAbsMax_apply]; simp only [centeredPartialSum_apply]

private lemma sum_Iic_update_update_lt_left {n : ℕ} {i j : Fin n} (μ x : Fin n → ℝ) (a b : ℝ)
    {k : Fin n} (hk : k < j) :
    ∑ r ∈ Finset.Iic k, (Function.update (Function.update x i a) j b r - μ r) =
      ∑ r ∈ Finset.Iic k, (Function.update x i a r - μ r) := Finset.sum_congr rfl fun _ hr ↦ by
  simp [Function.update_of_ne (lt_of_le_of_lt (Finset.mem_Iic.mp hr) hk).ne]

/-- Two-coordinate supermodularity of `prefixAbsMax`: for `i < j`, increasing coordinates `i` and
`j` simultaneously exhibits positive interaction. -/
theorem prefixAbsMax_supermodular_pair {n : ℕ} [NeZero n] (μ : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (x : Fin n → ℝ) : prefixAbsMax μ (Function.update (Function.update x i a₁) j b₀) +
        prefixAbsMax μ (Function.update (Function.update x i a₀) j b₁) ≤
      prefixAbsMax μ (Function.update (Function.update x i a₁) j b₁) +
        prefixAbsMax μ (Function.update (Function.update x i a₀) j b₀) := by
  let K₁ := Finset.univ.filter (· < j); let K₂ := Finset.univ.filter (j ≤ ·)
  have hK₁ : K₁.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩⟩
  have hK₂ : K₂.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  let S (a b : ℝ) (k : Fin n) :=
    ∑ r ∈ Finset.Iic k, (Function.update (Function.update x i a) j b r - μ r)
  let H (a : ℝ) := K₁.sup' hK₁ fun k ↦ |S a b₀ k|
  let d (k : Fin n) := ∑ r ∈ ((Finset.Iic k).erase j).erase i, (x r - μ r) - μ i - μ j
  let Mp := K₂.sup' hK₂ d; let Mm := K₂.sup' hK₂ fun k ↦ -d k
  have hH_const (a b : ℝ) : (K₁.sup' hK₁ fun k ↦ |S a b k|) = H a := Finset.sup'_congr hK₁ rfl
    fun k hk ↦ by simp only [S, sum_Iic_update_update_lt_left μ x a b (Finset.mem_filter.mp hk).2,
      sum_Iic_update_update_lt_left μ x a b₀ (Finset.mem_filter.mp hk).2]
  have hsup_max (f g : Fin n → ℝ) :
      (K₂.sup' hK₂ fun k ↦ max (f k) (g k)) = max (K₂.sup' hK₂ f) (K₂.sup' hK₂ g) :=
    le_antisymm (Finset.sup'_le _ _ fun _ hk ↦ max_le (le_max_of_le_left (Finset.le_sup' f hk))
      (le_max_of_le_right (Finset.le_sup' g hk))) (max_le
        (Finset.sup'_le _ _ fun _ hk ↦ (le_max_left _ _).trans
          (Finset.le_sup' (fun k ↦ max (f k) (g k)) hk))
        (Finset.sup'_le _ _ fun _ hk ↦ (le_max_right _ _).trans
          (Finset.le_sup' (fun k ↦ max (f k) (g k)) hk)))
  have hsup_add (c : ℝ) (f : Fin n → ℝ) : (K₂.sup' hK₂ fun k ↦ c + f k) = c + K₂.sup' hK₂ f :=
    (Finset.apply_sup'_eq_sup'_comp hK₂ (c + ·) (add_max c)).symm
  have hS_ge (a b : ℝ) {k : Fin n} (hk : j ≤ k) : S a b k = (a + b) + d k := by
    have hik : i ∈ (Finset.Iic k).erase j :=
      Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_Iic.mpr (hij.le.trans hk)⟩
    dsimp only [S, d]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr hk), Function.update_self,
      ← Finset.add_sum_erase _ _ hik, Function.update_of_ne hij.ne, Function.update_self,
      show ∑ r ∈ ((Finset.Iic k).erase j).erase i,
          (Function.update (Function.update x i a) j b r - μ r) =
        ∑ r ∈ ((Finset.Iic k).erase j).erase i, (x r - μ r) from Finset.sum_congr rfl
          fun r hr ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hr),
            Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr))]]
    ring
  have hK₂_eq (a b : ℝ) : (K₂.sup' hK₂ fun k ↦ |S a b k|) = max (a + b + Mp) (-(a + b) + Mm) := by
    rw [Finset.sup'_congr hK₂ rfl (g := fun k ↦ max (a + b + d k) (-(a + b) + -d k))
        fun k hk ↦ by rw [hS_ge a b (Finset.mem_filter.mp hk).2, abs_eq_max_neg, neg_add],
      hsup_max, hsup_add, hsup_add]
  have hprefix_eq (a b : ℝ) : prefixAbsMax μ (Function.update (Function.update x i a) j b) =
      max (H a) (max (a + b + Mp) (-(a + b) + Mm)) := by
    rw [prefixAbsMax_apply, ← hH_const a b, ← hK₂_eq a b]
    let f k := |S a b k|; change Finset.univ.sup' Finset.univ_nonempty f = _
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) (max_le
      (Finset.sup'_le _ _ fun _ _ ↦ Finset.le_sup' f (Finset.mem_univ _))
      (Finset.sup'_le _ _ fun _ _ ↦ Finset.le_sup' f (Finset.mem_univ _)))
    rcases lt_or_ge k j with h | h
    · exact le_max_of_le_left (Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
    · exact le_max_of_le_right (Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
  have hH_lip (u v : ℝ) : H u ≤ H v + |u - v| := Finset.sup'_le _ _ fun k hk ↦ by
    have hdiff : S u b₀ k - S v b₀ k = if i ≤ k then u - v else 0 := by
      simp only [S, sum_Iic_update_update_lt_left μ x _ b₀ (Finset.mem_filter.mp hk).2,
        ← Finset.sum_sub_distrib]
      simp_rw [show ∀ r, (Function.update x i u r - μ r) - (Function.update x i v r - μ r) =
          if r = i then u - v else 0 from fun r ↦ by by_cases hr : r = i <;> simp [hr],
        Finset.sum_ite_eq', Finset.mem_Iic]
    rw [show S u b₀ k = S v b₀ k + (if i ≤ k then u - v else 0) by linarith]
    exact (abs_add_le _ _).trans
      (add_le_add (Finset.le_sup' (fun k ↦ |S v b₀ k|) hk) (by split_ifs <;> simp))
  have hh₁ := hH_lip a₁ a₀; rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hh₁
  have hh₀ := hH_lip a₀ a₁; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)] at hh₀
  rw [hprefix_eq a₁ b₀, hprefix_eq a₀ b₁, hprefix_eq a₁ b₁, hprefix_eq a₀ b₀]
  set R₁ := max (H a₁) (max (a₁ + b₁ + Mp) (-(a₁ + b₁) + Mm))
  set R₀ := max (H a₀) (max (a₀ + b₀ + Mp) (-(a₀ + b₀) + Mm))
  have h1a : H a₁ ≤ R₁ := le_max_left _ _; have h0a : H a₀ ≤ R₀ := le_max_left _ _
  have ⟨h1b, h1c⟩ : a₁ + b₁ + Mp ≤ R₁ ∧ -(a₁ + b₁) + Mm ≤ R₁ := max_le_iff.mp (le_max_right _ _)
  have ⟨h0b, h0c⟩ : a₀ + b₀ + Mp ≤ R₀ ∧ -(a₀ + b₀) + Mm ≤ R₀ := max_le_iff.mp (le_max_right _ _)
  simp only [max_add, add_max, max_le_iff]; refine ⟨⟨by linarith, ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, ⟨by linarith, by linarith⟩⟩⟩⟩

/-- Supermodularity of `prefixAbsMax` in a common monotone prefix parameter `a` (for `i < m`)
and a single monotone coordinate parameter `b` (at `i = m`), with fixed tail `z` (`i > m`). -/
theorem prefixAbsMax_monotone_supermodular {n : ℕ} [NeZero n] (μ : Fin n → ℝ)
    (m : Fin n) (g : Fin n → ℝ → ℝ) (hg : ∀ i, Monotone (g i)) (z : Fin n → ℝ)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    prefixAbsMax μ (fun i ↦ if i < m then g i a₁ else if i = m then g m b₀ else z i) +
        prefixAbsMax μ (fun i ↦ if i < m then g i a₀ else if i = m then g m b₁ else z i) ≤
      prefixAbsMax μ (fun i ↦ if i < m then g i a₁ else if i = m then g m b₁ else z i) +
        prefixAbsMax μ (fun i ↦ if i < m then g i a₀ else if i = m then g m b₀ else z i) := by
  let w (k : ℕ) (b : ℝ) (i : Fin n) : ℝ :=
    if i.1 < k then g i a₁ else if i < m then g i a₀ else if i = m then g m b else z i
  have hw0 (b : ℝ) : w 0 b = fun i ↦ if i < m then g i a₀ else if i = m then g m b else z i :=
    funext fun i ↦ by simp [w]
  have hwm (b : ℝ) : w m.1 b = fun i ↦ if i < m then g i a₁ else if i = m then g m b else z i :=
    funext fun i ↦ by simp only [w, Fin.lt_def]; split_ifs <;> rfl
  have hstep : ∀ k ∈ Finset.range m.1,
      prefixAbsMax μ (w (k + 1) b₀) - prefixAbsMax μ (w k b₀) ≤
        prefixAbsMax μ (w (k + 1) b₁) - prefixAbsMax μ (w k b₁) := by
    intro k hk
    have hkm : k < m.1 := Finset.mem_range.mp hk; let ik : Fin n := ⟨k, hkm.trans m.isLt⟩
    have hw_upd (k' : ℕ) (hk' : k' = k ∨ k' = k + 1) (b : ℝ) : w k' b = Function.update
        (Function.update (w k b₀) ik (if k' = k then g ik a₀ else g ik a₁)) m (g m b) := by
      ext i; simp only [w, Function.update_apply]
      by_cases him : i = m
      · rcases hk' with rfl | rfl <;> simp [him, Nat.not_lt.mpr hkm.le, Nat.not_lt.mpr hkm]
      · by_cases hiik : i = ik
        · rcases hk' with rfl | rfl <;> simp [hiik, ik, hiik ▸ him, show ik < m from hkm]
        · have hine : i.1 ≠ k := fun h ↦ hiik (Fin.ext h)
          rcases hk' with rfl | rfl <;>
            [simp [him, hiik]; simp [him, hiik, show i.1 < k + 1 ↔ i.1 < k by omega]]
    have hpair := prefixAbsMax_supermodular_pair μ (show ik < m from hkm) (hg ik ha) (hg m hb)
      (w k b₀)
    have h11 := hw_upd (k + 1) (Or.inr rfl) b₁; have h00 := hw_upd k (Or.inl rfl) b₀
    have h10 := hw_upd (k + 1) (Or.inr rfl) b₀; have h01 := hw_upd k (Or.inl rfl) b₁
    simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte] at h11 h10 h00 h01
    rw [← h11, ← h00, ← h10, ← h01] at hpair; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k ↦ prefixAbsMax μ (w k b₀)) m.1,
    Finset.sum_range_sub (fun k ↦ prefixAbsMax μ (w k b₁)) m.1,
    hw0 b₀, hw0 b₁, hwm b₀, hwm b₁] at hsum; linarith

/-- Supermodularity of the prefix-max functional on natural-valued monotone coordinate sequences.
-/
theorem maxAbsPartialSum_supermodular {n : ℕ} [NeZero n] (μ : Fin n → ℝ)
    (m : Fin n) (g : Fin n → ℝ → ℕ) (hg : ∀ i, Monotone (g i)) (z : Fin n → ℝ)
    {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    prefixAbsMax μ
        (fun i ↦ if i < m then (g i a₁ : ℝ) else if i = m then (g m b₀ : ℝ) else z i) +
      prefixAbsMax μ
        (fun i ↦ if i < m then (g i a₀ : ℝ) else if i = m then (g m b₁ : ℝ) else z i) ≤
      prefixAbsMax μ
        (fun i ↦ if i < m then (g i a₁ : ℝ) else if i = m then (g m b₁ : ℝ) else z i) +
      prefixAbsMax μ
        (fun i ↦ if i < m then (g i a₀ : ℝ) else if i = m then (g m b₀ : ℝ) else z i) :=
  prefixAbsMax_monotone_supermodular μ m (fun i x ↦ (g i x : ℝ))
    (fun i _ _ h ↦ Nat.cast_le.mpr (hg i h)) z ha hb

/-! ### Section 3: Poisson Quantile Coupling & Symmetrization -/

private def piUnitUniform (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ unitUniformMeasure

private lemma piUnitUniform_def (n : ℕ) :
    piUnitUniform n = Measure.pi fun _ : Fin n ↦ unitUniformMeasure := by
  unfold piUnitUniform; rfl

private lemma piUnitUniform_isProbability (n : ℕ) : IsProbabilityMeasure (piUnitUniform n) := by
  rw [piUnitUniform_def]; infer_instance

private def qPoisson {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) (x u : ℝ) : ℝ :=
  ((poissonMeasure (θ i * Real.toNNReal x)).map (Nat.cast : ℕ → ℝ)).quantile u

private lemma qPoisson_def {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) (x u : ℝ) :
    qPoisson θ i x u = ((poissonMeasure (θ i * Real.toNNReal x)).map
      (Nat.cast : ℕ → ℝ)).quantile u := by unfold qPoisson; rfl

private lemma qPoisson_of_notMem_Ioo {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) (x : ℝ) {u : ℝ}
    (hu : u ∉ Set.Ioo (0 : ℝ) 1) : qPoisson θ i x u = 0 := by
  rw [qPoisson_def]
  rcases le_or_gt u 0 with hu0 | hu0
  · exact Measure.quantile_of_nonpos _ hu0
  · rcases lt_or_ge 1 u with hu1 | hu1
    · exact Measure.quantile_of_one_lt _ hu1
    · obtain rfl : u = 1 := le_antisymm hu1 (not_lt.mp fun hlt ↦ hu ⟨hu0, hlt⟩)
      set r := θ i * Real.toNNReal x
      rcases eq_or_lt_of_le (bot_le : 0 ≤ r) with hr0 | hr_pos
      · rw [← hr0]; exact quantile_map_cast_poissonMeasure_zero
      · have hempty : {y : ℝ | 1 ≤ cdf ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) y} = ∅ :=
          eq_empty_of_forall_notMem fun y hy ↦ by
            by_cases h0 : 0 ≤ y
            · rw [mem_ofPred_eq, cdf_map_cast_poissonMeasure r h0] at hy
              exact (sub_lt_self _
                (TauCeti.regularizedGamma_pos (by positivity) hr_pos)).not_ge hy
            · rw [mem_ofPred_eq, cdf_map_cast_poissonMeasure_of_neg r (not_le.mp h0)] at hy
              linarith
        rw [Measure.quantile_def, hempty, sInf_empty]

private lemma qPoisson_nonneg {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) (x u : ℝ) :
    0 ≤ qPoisson θ i x u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [qPoisson_def]
    exact ordConnected_Ici.quantile_mem ((ae_map_iff measurable_from_nat.aemeasurable
      measurableSet_Ici).mpr (ae_of_all _ fun k ↦ Nat.cast_nonneg k)) hu.1 hu.2
  · rw [qPoisson_of_notMem_Ioo θ i x hu]

private lemma measurable_qPoisson {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) :
    Measurable fun q : ℝ × ℝ ↦ qPoisson θ i q.1 q.2 := by
  refine measurable_of_Iic fun c ↦ ?_
  have hcdf : Measurable fun x : ℝ ↦
      cdf ((poissonMeasure (θ i * Real.toNNReal x)).map (Nat.cast : ℕ → ℝ)) c := by
    simp only [cdf_eq_real, Measure.real, Measure.map_apply measurable_from_nat measurableSet_Iic]
    exact ((Measure.measurable_coe (measurable_from_nat measurableSet_Iic)).comp
      (measurable_poissonMeasure.comp (measurable_real_toNNReal.const_mul (θ i)))).ennreal_toReal
  rw [show (fun q : ℝ × ℝ ↦ qPoisson θ i q.1 q.2) ⁻¹' Iic c = ({q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) 1 ∧
        q.2 ≤ cdf ((poissonMeasure (θ i * Real.toNNReal q.1)).map (Nat.cast : ℕ → ℝ)) c}) ∪
      (if (0 : ℝ) ≤ c then Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ else ∅) from by
    ext ⟨x, u⟩; simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [qPoisson_def, Measure.quantile_le_iff _ hu.1 hu.2]; split_ifs <;> simp [hu]
    · rw [qPoisson_of_notMem_Ioo θ i x hu]; split_ifs with hc <;> simp [hu, hc]]
  refine ((measurableSet_Ioo.preimage measurable_snd).inter
    (measurableSet_le measurable_snd (hcdf.comp measurable_fst))).union ?_
  split_ifs <;> [exact measurableSet_Ioo.compl.preimage measurable_snd; exact MeasurableSet.empty]

private lemma measurable_qPoisson_comp {α : Type*} [MeasurableSpace α] {n : ℕ}
    (θ : Fin n → ℝ≥0) (i : Fin n) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ qPoisson θ i (f a) (g a) := by
  convert (measurable_qPoisson θ i).comp (hf.prodMk hg); rfl

private lemma qPoisson_mono_right {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : Monotone (fun x ↦ qPoisson θ i x u) := fun _ _ hx ↦ by
  dsimp only; rw [qPoisson_def, qPoisson_def]; exact quantile_map_cast_poissonMeasure_le
    (mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal hx) (bot_le : 0 ≤ θ i)) hu

private lemma map_qPoisson_unitUniformMeasure {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) (x : ℝ) :
    unitUniformMeasure.map (qPoisson θ i x) =
      (poissonMeasure (θ i * Real.toNNReal x)).map (Nat.cast : ℕ → ℝ) := by
  rw [unitUniformMeasure_eq_Ioo, (funext fun u ↦ qPoisson_def θ i x u : qPoisson θ i x = _)]
  exact Measure.map_quantile_volume_Ioo _

private def gammaProd (α β : ℝ) (n : ℕ) : Measure (ℝ × (Fin n → ℝ)) :=
  (gammaMeasure α β).prod (Measure.pi fun _ : Fin n ↦ gammaMeasure α β)

private lemma gammaProd_isProbability {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (gammaProd α β n) := by
  rw [gammaProd]; have := isProbabilityMeasure_gammaMeasure hα hβ; infer_instance

private lemma nb_theta_isProbability {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ≥0) :
    IsProbabilityMeasure (negativeBinomialMeasure α (β / (β + θ))) :=
  have hp := add_pos_of_pos_of_nonneg hβ θ.coe_nonneg
  isProbabilityMeasure_negativeBinomialMeasure hα.le (div_pos hβ hp)
    ((div_le_one hp).mpr (le_add_of_nonneg_right θ.coe_nonneg))

private lemma hasLaw_qPoisson_prod {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : Fin n → ℝ≥0) (i : Fin n) :
    ((gammaMeasure α β).prod unitUniformMeasure).map (fun q : ℝ × ℝ ↦ qPoisson θ i q.1 q.2) =
      (negativeBinomialMeasure α (β / (β + θ i))).map (Nat.cast : ℕ → ℝ) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ; have hmq := measurable_qPoisson θ i
  have hmp : Measurable fun x : ℝ ↦ poissonMeasure (θ i * Real.toNNReal x) :=
    measurable_poissonMeasure.comp (measurable_real_toNNReal.const_mul (θ i))
  ext s hs; rw [Measure.map_apply hmq hs, Measure.prod_apply (hmq hs),
    Measure.map_apply measurable_from_nat hs,
    ← bind_gammaMeasure_poissonMeasure_mul_toNNReal hα hβ (θ i),
    Measure.bind_apply (measurable_from_nat hs) hmp.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [show unitUniformMeasure (Prod.mk x ⁻¹' (fun q : ℝ × ℝ ↦ qPoisson θ i q.1 q.2) ⁻¹' s) =
      (unitUniformMeasure.map (qPoisson θ i x)) s from (Measure.map_apply
        (measurable_qPoisson_comp θ i measurable_const measurable_id) hs).symm,
    map_qPoisson_unitUniformMeasure, Measure.map_apply measurable_from_nat hs]

private def interpIntegrand {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ)
    (m : ℕ) (u : Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  prefixAbsMax μ fun i ↦ qPoisson θ i (if i.1 < m then p.1 else p.2 i) (u i)

private def interpExpectation {n : ℕ} [NeZero n] (α β : ℝ) (θ : Fin n → ℝ≥0)
    (μ : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∫ z : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)), interpIntegrand θ μ m z.1 z.2
    ∂((piUnitUniform n).prod (gammaProd α β n))

private lemma integrable_prefixAbsMax_of {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {n : ℕ} [NeZero n] (μ : Fin n → ℝ) {f : α → Fin n → ℝ}
    (hf : Measurable f) (hf_nn : ∀ a i, 0 ≤ f a i)
    (hf_int : ∀ i, Integrable (fun a ↦ f a i) ν) :
    Integrable (fun a ↦ prefixAbsMax μ (f a)) ν :=
  (integrable_finsetSum Finset.univ fun i _ ↦ (hf_int i).add (integrable_const |μ i|)).mono'
    ((measurable_prefixAbsMax μ).comp hf).aestronglyMeasurable (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg (prefixAbsMax_nonneg _ _), prefixAbsMax_apply]
      exact Finset.sup'_le _ _ fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ by
          simpa [abs_of_nonneg (hf_nn a i)] using abs_sub (f a i) (μ i)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun i ↦ add_nonneg (hf_nn a i) (abs_nonneg _))))

private lemma integrable_interpIntegrand {n : ℕ} [NeZero n] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ) (m : ℕ) :
    Integrable (fun z : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) ↦ interpIntegrand θ μ m z.1 z.2)
      ((piUnitUniform n).prod (gammaProd α β n)) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ; have := gammaProd_isProbability hα hβ n
  have := piUnitUniform_isProbability n
  refine integrable_prefixAbsMax_of μ (measurable_pi_iff.mpr fun i ↦ by
      by_cases him : i.1 < m <;> simp only [him, ↓reduceIte]
      · exact measurable_qPoisson_comp θ i measurable_snd.fst
          ((measurable_pi_apply i).comp measurable_fst)
      · exact measurable_qPoisson_comp θ i ((measurable_pi_apply i).comp measurable_snd.snd)
          ((measurable_pi_apply i).comp measurable_fst))
    (fun _ _ ↦ qPoisson_nonneg _ _ _ _) fun i ↦ ?_
  have := nb_theta_isProbability hα hβ (θ i)
  have hg_mp : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ if i.1 < m then p.1 else p.2 i)
      (gammaProd α β n) (gammaMeasure α β) := by
    rw [gammaProd]; by_cases him : i.1 < m <;> simp only [him, ↓reduceIte]
    exacts [measurePreserving_fst, (measurePreserving_eval _ i).comp measurePreserving_snd]
  exact ((hg_mp.prod (piUnitUniform_def n ▸ measurePreserving_eval _ i)).comp
    Measure.measurePreserving_swap).integrable_comp_of_integrable
      ((integrable_map_measure aestronglyMeasurable_id
        (measurable_qPoisson θ i).aemeasurable).mp (hasLaw_qPoisson_prod hα hβ θ i ▸
          (memLp_id_map_cast_negativeBinomialMeasure 2).integrable one_le_two))

private lemma measurable_cast_vec {n : ℕ} : Measurable (fun (y : Fin n → ℕ) i ↦ (y i : ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_from_nat.comp (measurable_pi_apply i)

private lemma integral_maxAbsPartialSum_dep {Ω : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] {P : Measure Ω} {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    (hLaw : HasPoissonGammaLaw Λ X α β θ P) (μ : Fin n → ℝ) :
    P[maxAbsPartialSum X μ] = interpExpectation α β θ μ n := by
  have := isProbabilityMeasure_gammaMeasure hα hβ; have := gammaProd_isProbability hα hβ n
  have := piUnitUniform_isProbability n
  have := isProbabilityMeasure_poissonGammaJointMeasure hα hβ θ
  have := isProbabilityMeasure_of_hasPoissonGammaLaw hα hβ hLaw
  have hmeas_p : Measurable (fun p : ℝ × (Fin n → ℕ) ↦ prefixAbsMax μ fun i ↦ (p.2 i : ℝ)) :=
    ((measurable_prefixAbsMax μ).comp measurable_cast_vec).comp measurable_snd
  have hint_joint : Integrable (fun p : ℝ × (Fin n → ℕ) ↦ prefixAbsMax μ fun i ↦ (p.2 i : ℝ))
      (gammaMeasure α β ⊗ₘ poissonProdKernel θ) := poissonGammaJointMeasure_def α β θ ▸
    integrable_prefixAbsMax_of μ (measurable_cast_vec.comp measurable_snd)
      (fun _ _ ↦ Nat.cast_nonneg _) fun i ↦ (memLp_coord_of_hasPoissonGammaLaw hα hβ
        (hasPoissonGammaLaw_canonical hα hβ θ) i).integrable one_le_two
  rw [show maxAbsPartialSum X μ = (fun p : ℝ × (Fin n → ℕ) ↦ prefixAbsMax μ
        fun i ↦ (p.2 i : ℝ)) ∘ (fun ω ↦ (Λ ω, fun i ↦ X i ω)) from
      funext fun ω ↦ maxAbsPartialSum_eq_prefixAbsMax X μ ω,
    ((hasPoissonGammaLaw_def Λ X α β θ P).mp hLaw).integral_comp hmeas_p.aestronglyMeasurable,
    poissonGammaJointMeasure_def, Measure.integral_compProd hint_joint]
  have hinner (x : ℝ) : (∫ y : Fin n → ℕ, prefixAbsMax μ (fun i ↦ (y i : ℝ))
      ∂poissonProdKernel θ x) =
      ∫ u : Fin n → ℝ, prefixAbsMax μ (fun i ↦ qPoisson θ i x (u i)) ∂piUnitUniform n := by
    rw [poissonProdKernel_apply, piUnitUniform_def, ← integral_map
        measurable_cast_vec.aemeasurable (measurable_prefixAbsMax μ).aestronglyMeasurable,
      ← integral_map (measurable_pi_iff.mpr fun i ↦ measurable_qPoisson_comp θ i measurable_const
        (measurable_pi_apply i)).aemeasurable (measurable_prefixAbsMax μ).aestronglyMeasurable]
    congr 1; rw [Measure.pi_map_pi (f := fun i u ↦ qPoisson θ i x u) fun i ↦
        (measurable_qPoisson_comp θ i measurable_const measurable_id).aemeasurable,
      Measure.pi_map_pi (f := fun _ (y : ℕ) ↦ (y : ℝ)) fun _ ↦ measurable_from_nat.aemeasurable]
    congr 1; ext1 i; exact (map_qPoisson_unitUniformMeasure θ i x).symm
  simp_rw [hinner]
  have hmp : MeasurePreserving (fun z : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) ↦ (z.2.1, z.1))
      ((piUnitUniform n).prod (gammaProd α β n)) ((gammaMeasure α β).prod (piUnitUniform n)) := by
    rw [gammaProd]; exact (measurePreserving_fst.prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap
  have hmeas_xu : Measurable fun q : ℝ × (Fin n → ℝ) ↦
      prefixAbsMax μ fun i ↦ qPoisson θ i q.1 (q.2 i) :=
    (measurable_prefixAbsMax μ).comp (measurable_pi_iff.mpr fun i ↦
      measurable_qPoisson_comp θ i measurable_fst ((measurable_pi_apply i).comp measurable_snd))
  have hint_xu := (hmp.integrable_comp hmeas_xu.aestronglyMeasurable).mp (by
    simpa only [Function.comp_def, interpIntegrand, Fin.isLt, ↓reduceIte]
      using integrable_interpIntegrand hα hβ θ μ n)
  rw [← integral_prod _ hint_xu, ← hmp.hasLaw.integral_comp hmeas_xu.aestronglyMeasurable]
  simp only [Function.comp_def, interpExpectation, interpIntegrand, Fin.isLt, ↓reduceIte]

private lemma integral_maxAbsPartialSum_ind {Ω : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (negativeBinomialMeasure α (β / (β + θ i))) P)
    (hind : iIndepFun X P) (μ : Fin n → ℝ) :
    P[maxAbsPartialSum X μ] = interpExpectation α β θ μ 0 := by
  have := isProbabilityMeasure_gammaMeasure hα hβ; have := gammaProd_isProbability hα hβ n
  have := piUnitUniform_isProbability n
  have := fun i ↦ nb_theta_isProbability hα hβ (θ i); have := (hX 0).isProbabilityMeasure
  let piGamma : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gammaMeasure α β
  let qMap : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ qPoisson θ i (z.1 i) (z.2 i)
  have hqMap_meas : Measurable qMap := measurable_pi_iff.mpr fun i ↦
    measurable_qPoisson_comp θ i ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
  have hX_law : HasLaw (fun ω i ↦ X i ω)
      (Measure.pi fun i ↦ negativeBinomialMeasure α (β / (β + θ i))) P :=
    ⟨aemeasurable_pi_iff.mpr fun i ↦ (hX i).aemeasurable, by
      rw [hind.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable]
      congr 1; ext1 i; exact (hX i).map_eq⟩
  have hmap_ind : (piGamma.prod (piUnitUniform n)).map qMap =
      Measure.pi fun i ↦ (negativeBinomialMeasure α (β / (β + θ i))).map (Nat.cast : ℕ → ℝ) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
    rw [show qMap = (fun (f : Fin n → ℝ × ℝ) i ↦ qPoisson θ i (f i).1 (f i).2) ∘ ⇑e.symm from rfl,
      ← Measure.map_map (measurable_pi_iff.mpr fun i ↦ measurable_qPoisson_comp θ i
          (measurable_pi_apply i).fst (measurable_pi_apply i).snd) e.symm.measurable,
      piUnitUniform_def n, (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ ↦ gammaMeasure α β) (fun _ ↦ unitUniformMeasure)).symm.map_eq,
      Measure.pi_map_pi (f := fun i (q : ℝ × ℝ) ↦ qPoisson θ i q.1 q.2)
        fun i ↦ (measurable_qPoisson θ i).aemeasurable]
    congr 1; ext1 i; exact hasLaw_qPoisson_prod hα hβ θ i
  have hmp0 : MeasurePreserving (fun w : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) ↦ (w.2.2, w.1))
      ((piUnitUniform n).prod (gammaProd α β n)) (piGamma.prod (piUnitUniform n)) := by
    rw [gammaProd]; exact (measurePreserving_snd.prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap
  have hmeas_y : Measurable (fun y : Fin n → ℕ ↦ prefixAbsMax μ fun i ↦ (y i : ℝ)) :=
    (measurable_prefixAbsMax μ).comp measurable_cast_vec
  have hmeas_pq : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ prefixAbsMax μ (qMap z) :=
    (measurable_prefixAbsMax μ).comp hqMap_meas
  rw [show maxAbsPartialSum X μ = (fun y : Fin n → ℕ ↦ prefixAbsMax μ fun i ↦ (y i : ℝ)) ∘
        fun ω i ↦ X i ω from funext fun ω ↦ maxAbsPartialSum_eq_prefixAbsMax X μ ω,
    hX_law.integral_comp hmeas_y.aestronglyMeasurable, ← integral_map
      measurable_cast_vec.aemeasurable (measurable_prefixAbsMax μ).aestronglyMeasurable,
    Measure.pi_map_pi (f := fun _ (y : ℕ) ↦ (y : ℝ)) fun _ ↦ measurable_from_nat.aemeasurable,
    ← hmap_ind, integral_map hqMap_meas.aemeasurable
      (measurable_prefixAbsMax μ).aestronglyMeasurable,
    ← hmp0.hasLaw.integral_comp hmeas_pq.aestronglyMeasurable]
  simp only [Function.comp_def, interpExpectation, interpIntegrand, Nat.not_lt_zero, ↓reduceIte,
    qMap]

private def swapCoord {n : ℕ} (m₀ : Fin n) (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (p.2 m₀, Function.update p.2 m₀ p.1)

private lemma measurePreserving_swapCoord {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (m₀ : Fin n) : MeasurePreserving (swapCoord m₀) (gammaProd α β n) (gammaProd α β n) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ; have := gammaProd_isProbability hα hβ n
  let γ := gammaMeasure α β; let piTail := Measure.pi fun _ : {i : Fin n // i ≠ m₀} ↦ γ
  let eSplit : (Fin n → ℝ) ≃ᵐ ℝ × ({i : Fin n // i ≠ m₀} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (· = m₀)).trans
      ((MeasurableEquiv.funUnique {i : Fin n // i = m₀} ℝ).prodCongr (MeasurableEquiv.refl _))
  have hSplit : MeasurePreserving eSplit (Measure.pi fun _ : Fin n ↦ γ) (γ.prod piTail) := by
    have h2 := (measurePreserving_funUnique γ {i : Fin n // i = m₀}).prod
      (MeasurePreserving.id piTail)
    rw [Subsingleton.elim (Unique.fintype : Fintype {i : Fin n // i = m₀})
      (Subtype.fintype fun i : Fin n ↦ i = m₀)] at h2
    exact h2.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ γ) (· = m₀))
  let eA : (ℝ × ℝ) × ({i : Fin n // i ≠ m₀} → ℝ) ≃ᵐ _ := MeasurableEquiv.prodAssoc
  have hcomp : swapCoord m₀ = (Prod.map id ⇑eSplit.symm) ∘
      (⇑eA ∘ Prod.map Prod.swap id ∘ ⇑eA.symm) ∘ (Prod.map id ⇑eSplit) := by
    refine funext fun ⟨x, xVec⟩ ↦ Prod.ext
      (congrArg xVec (default : {i : Fin n // i = m₀}).2.symm) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, Prod.map_apply, id_eq, swapCoord, eSplit, eA,
      MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr, MeasurableEquiv.funUnique,
      MeasurableEquiv.piUnique, MeasurableEquiv.refl]; by_cases hi : i = m₀ <;> simp [hi]
  exact hcomp ▸ ((MeasurePreserving.id γ).prod hSplit.symm).comp
    (((measurePreserving_prodAssoc γ γ piTail).comp (((Measure.measurePreserving_swap
      (μ := γ) (ν := γ)).prod (MeasurePreserving.id piTail)).comp
      (measurePreserving_prodAssoc γ γ piTail).symm)).comp ((MeasurePreserving.id γ).prod hSplit))

private def interpDelta {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ)
    (m₀ : Fin n) (u : Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  (interpIntegrand θ μ (m₀.1 + 1) u p + interpIntegrand θ μ (m₀.1 + 1) u (swapCoord m₀ p)) -
    (interpIntegrand θ μ m₀.1 u p + interpIntegrand θ μ m₀.1 u (swapCoord m₀ p))

private lemma interpDelta_eq_psi {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ)
    (m₀ : Fin n) (u : Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) :
    let ψ := fun a b ↦ prefixAbsMax μ
      (fun i ↦ if i < m₀ then qPoisson θ i a (u i)
        else if i = m₀ then qPoisson θ m₀ b (u m₀) else qPoisson θ i (p.2 i) (u i))
    interpDelta θ μ m₀ u p =
      (ψ p.1 p.1 + ψ (p.2 m₀) (p.2 m₀)) - (ψ p.1 (p.2 m₀) + ψ (p.2 m₀) p.1) := by
  intro ψ
  have heval (k : ℕ) (hk : k = m₀.1 ∨ k = m₀.1 + 1) (q : ℝ × (Fin n → ℝ))
      (hq : ∀ j, m₀ < j → q.2 j = p.2 j) :
      interpIntegrand θ μ k u q = ψ q.1 (if k = m₀.1 then q.2 m₀ else q.1) := by
    simp only [interpIntegrand, ψ]; congr 1; ext i
    rcases lt_trichotomy i m₀ with him | rfl | hgt
    · rcases hk with rfl | rfl <;> simp [him, Nat.lt_succ_of_lt him, Fin.lt_def.mp him]
    · rcases hk with rfl | rfl <;> simp
    · have hnot : ¬ i.1 < k := by rcases hk with rfl | rfl <;> [exact not_lt.mpr hgt.le; omega]
      simp [not_lt.mpr hgt.le, hgt.ne', hnot, hq i hgt]
  have htail j (hj : m₀ < j) : (swapCoord m₀ p).2 j = p.2 j := Function.update_of_ne hj.ne' _ _
  rw [interpDelta, heval _ (Or.inr rfl) p (fun _ _ ↦ rfl),
    heval _ (Or.inr rfl) (swapCoord m₀ p) htail, heval _ (Or.inl rfl) p (fun _ _ ↦ rfl),
    heval _ (Or.inl rfl) (swapCoord m₀ p) htail]; simp [swapCoord]

private lemma interpDelta_nonneg {n : ℕ} [NeZero n] (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ)
    (m₀ : Fin n) {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (p : ℝ × (Fin n → ℝ)) :
    0 ≤ interpDelta θ μ m₀ u p := by
  rw [interpDelta_eq_psi]; dsimp only
  rcases le_total p.1 (p.2 m₀) with hle | hle <;> linarith [prefixAbsMax_monotone_supermodular μ
    m₀ (fun i x ↦ qPoisson θ i x (u i)) (fun i ↦ qPoisson_mono_right θ i (hu i))
    (fun i ↦ qPoisson θ i (p.2 i) (u i)) hle hle]

private lemma ae_prod_mem_Ioo_piUnitUniform {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᵐ z ∂((piUnitUniform n).prod (gammaProd α β n)), ∀ i : Fin n, z.1 i ∈ Ioo (0 : ℝ) 1 :=
  have := gammaProd_isProbability hα hβ n
  have := piUnitUniform_isProbability n
  (measurePreserving_fst (μ := piUnitUniform n) (ν := gammaProd α β n)
    ).quasiMeasurePreserving.ae (ae_all_iff.mpr fun i ↦ (piUnitUniform_def n ▸
      measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
      ae_mem_Ioo_unitUniformMeasure)

private lemma integrable_and_two_mul_interpExpectation_diff {n : ℕ} [NeZero n] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ) (m₀ : Fin n) :
    Integrable (fun z : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)) ↦ interpDelta θ μ m₀ z.1 z.2)
        ((piUnitUniform n).prod (gammaProd α β n)) ∧
      2 * (interpExpectation α β θ μ (m₀.1 + 1) - interpExpectation α β θ μ m₀.1) =
        ∫ z : (Fin n → ℝ) × (ℝ × (Fin n → ℝ)), interpDelta θ μ m₀ z.1 z.2
          ∂((piUnitUniform n).prod (gammaProd α β n)) := by
  have := gammaProd_isProbability hα hβ n; have := piUnitUniform_isProbability n
  let μJ := (piUnitUniform n).prod (gammaProd α β n)
  let F (k : ℕ) (z : (Fin n → ℝ) × (ℝ × (Fin n → ℝ))) := interpIntegrand θ μ k z.1 z.2
  have h1 := integrable_interpIntegrand hα hβ θ μ (m₀.1 + 1)
  have h0 := integrable_interpIntegrand hα hβ θ μ m₀.1
  have hmp := (MeasurePreserving.id (μ := piUnitUniform n)).prod
    (measurePreserving_swapCoord hα hβ m₀)
  have h1s : Integrable (fun z ↦ F (m₀.1 + 1) (Prod.map id (swapCoord m₀) z)) μJ :=
    hmp.integrable_comp_of_integrable h1
  have h0s : Integrable (fun z ↦ F m₀.1 (Prod.map id (swapCoord m₀) z)) μJ :=
    hmp.integrable_comp_of_integrable h0
  have heq k (hk : Integrable (F k) μJ) :
      (∫ z, F k (Prod.map id (swapCoord m₀) z) ∂μJ) = ∫ z, F k z ∂μJ := by
    simpa only [Function.comp_def] using hmp.hasLaw.integral_comp hk.aestronglyMeasurable
  have h1a := h1.add h1s; have h0a := h0.add h0s
  refine ⟨h1a.sub h0a, ?_⟩
  change 2 * (∫ z, F (m₀.1 + 1) z ∂μJ - ∫ z, F m₀.1 z ∂μJ) =
    ∫ z, (F (m₀.1 + 1) + fun w ↦ F (m₀.1 + 1) (Prod.map id (swapCoord m₀) w)) z -
      (F m₀.1 + fun w ↦ F m₀.1 (Prod.map id (swapCoord m₀) w)) z ∂μJ
  rw [integral_sub h1a h0a]; simp only [Pi.add_apply]
  rw [integral_add h1 h1s, integral_add h0 h0s, heq _ h1, heq _ h0]; ring

private lemma interpExpectation_mono {n : ℕ} [NeZero n] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : Fin n → ℝ≥0) (μ : Fin n → ℝ) {m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    interpExpectation α β θ μ m₁ ≤ interpExpectation α β θ μ m₂ := by
  have := gammaProd_isProbability hα hβ n; have := piUnitUniform_isProbability n
  have hstep (m : ℕ) (hm : m < n) :
      interpExpectation α β θ μ m ≤ interpExpectation α β θ μ (m + 1) := by
    linarith [(integrable_and_two_mul_interpExpectation_diff hα hβ θ μ ⟨m, hm⟩).2,
      integral_nonneg_of_ae ((ae_prod_mem_Ioo_piUnitUniform hα hβ).mono fun z hz ↦
        interpDelta_nonneg θ μ ⟨m, hm⟩ hz z.2)]
  revert hm₂; induction hm₁₂ with
  | refl => exact fun _ ↦ le_rfl
  | @step k _ ih => exact fun hk ↦ (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)

/-- Amplification under Gamma mixing (`prop:amplification`, non-strict inequality): for any
dependent Poisson-Gamma mixture `(Λ, Xdep)` and independent Negative Binomial process `Xind` with
matched marginal laws `NB(α, β / (β + θ_i))`, shared Gamma mixing amplifies expected maximum
absolute centered partial sums: `E[max_k |S_k^(indep)|] ≤ E[max_k |S_k^(dep)|]`. -/
theorem amplification_under_gamma_mixing {Ω₁ Ω₂ : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin n → Ω₁ → ℕ} {Xind : Fin n → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    (hLaw : HasPoissonGammaLaw Λ Xdep α β θ P₁)
    (hXind : ∀ i, HasLaw (Xind i) (negativeBinomialMeasure α (β / (β + θ i))) P₂)
    (hind : iIndepFun Xind P₂) : P₂[maxAbsPartialSum Xind (fun i ↦ α * (θ i : ℝ) / β)] ≤
      P₁[maxAbsPartialSum Xdep (fun i ↦ α * (θ i : ℝ) / β)] := by
  let μ : Fin n → ℝ := fun i ↦ α * (θ i : ℝ) / β
  rw [integral_maxAbsPartialSum_ind hα hβ hXind hind μ,
    integral_maxAbsPartialSum_dep hα hβ hLaw μ]
  exact interpExpectation_mono hα hβ θ μ (Nat.zero_le n) le_rfl

/-- Exact moment-matched form of `amplification_under_gamma_mixing` for independent
`NB(r_i, p_i)` coordinates whose means and variances match the Poisson-Gamma marginals. -/
theorem amplification_under_gamma_mixing_of_moments {Ω₁ Ω₂ : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin n → Ω₁ → ℕ} {Xind : Fin n → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    {r p : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (hmean : ∀ i, nbMean (r i) (p i) = α * (θ i : ℝ) / β)
    (hvar : ∀ i, nbVariance (r i) (p i) = α * (θ i : ℝ) * (β + θ i) / β ^ 2)
    (hLaw : HasPoissonGammaLaw Λ Xdep α β θ P₁)
    (hXind : ∀ i, HasLaw (Xind i) (negativeBinomialMeasure (r i) (p i)) P₂)
    (hind : iIndepFun Xind P₂) : P₂[maxAbsPartialSum Xind (fun i ↦ α * (θ i : ℝ) / β)] ≤
      P₁[maxAbsPartialSum Xdep (fun i ↦ α * (θ i : ℝ) / β)] :=
  amplification_under_gamma_mixing hα hβ hLaw (fun i ↦ by
    rw [← moment_matched_nb_law_eq hα hβ (hr i) (hp0 i) (hp1 i) (hmean i) (hvar i)]
    exact hXind i) hind

/-! ### Section 4: Strict Amplification & Sharp Boundary Behavior -/

private lemma exp_neg_mul_le_one {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : Real.exp (-(a * c)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hc))

private lemma qPoisson_eq_zero_of_lt_exp {n : ℕ} (θ : Fin n → ℝ≥0) (i : Fin n) {x Z u : ℝ}
    (hx0 : 0 ≤ x) (hxZ : x ≤ Z) (hZ : 0 ≤ Z) (hu0 : 0 < u)
    (hu_lt : u < Real.exp (-((θ i : ℝ) * Z))) : qPoisson θ i x u = 0 := by
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu0, hu_lt.trans_le (exp_neg_mul_le_one (θ i).coe_nonneg hZ)⟩
  rw [qPoisson_def, quantile_map_cast_poissonMeasure_eq_zero_iff _ hu, NNReal.coe_mul,
    Real.coe_toNNReal x hx0]
  exact hu_lt.le.trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hxZ (θ i).coe_nonneg)))

private lemma exists_large_B_cdf_poisson_lt (M : ℝ) (hM : 0 ≤ M) :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ r : ℝ≥0, Y₀ ≤ (r : ℝ) →
      cdf ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) M < 1 / 2 := by
  have hsum : Tendsto (fun y : ℝ ↦ ∑ k ∈ Finset.range (⌊M⌋₊ + 1),
      Real.exp (-y) * y ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range (⌊M⌋₊ + 1))]
    exact tendsto_finsetSum _ fun k _ ↦ by
      simpa [mul_comm] using
        (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial : ℝ)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    (hsum.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max Y₁ 1, zero_lt_one.trans_le (le_max_right _ _), fun r hr ↦ ?_⟩
  rw [cdf_map_cast_poissonMeasure r hM, ← sum_range_poissonMeasure_real_singleton r ⌊M⌋₊]
  simpa [poissonMeasure_real_singleton, mul_div_assoc] using hY₁ r ((le_max_left _ _).trans hr)

private lemma gammaMeasure_Ioo_pos {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : 0 ≤ a) (hab : a < b) : 0 < gammaMeasure α β (Ioo a b) := by
  rw [pos_iff_ne_zero]; intro hzero
  rw [gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ measurableSet_Ioo] at hzero
  have hnull : volume (Ioo a b) = 0 := measure_mono_null (fun x hx ↦ fun hmem ↦
    (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos hα hβ (ha.trans_lt hx.1))).ne' (hmem hx))
    (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp
      ((lintegral_eq_zero_iff (measurable_gammaPDFReal α β).ennreal_ofReal).mp hzero)))
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith

private lemma prefixAbsMax_single_spike_le {n : ℕ} [NeZero n] (μ : Fin n → ℝ)
    (hμ_nn : ∀ i, 0 ≤ μ i) (iStar : Fin n) {A : ℝ} (hA : 2 * (∑ i : Fin n, μ i) < A) :
    prefixAbsMax μ (fun i ↦ if i = iStar then A else 0) ≤ A - ∑ i ∈ Finset.Iic iStar, μ i := by
  rw [prefixAbsMax_apply]; refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Iic k, μ i := Finset.sum_nonneg fun i _ ↦ hμ_nn i
  have hSk := Finset.sum_le_univ_sum_of_nonneg hμ_nn (s := Finset.Iic k)
  have hSi := Finset.sum_le_univ_sum_of_nonneg hμ_nn (s := Finset.Iic iStar)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_Iic]
  by_cases hmk : iStar ≤ k
  · have hge := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) (Finset.Iic_subset_Iic.mpr hmk)
      fun _ _ _ ↦ hμ_nn _
    simp only [hmk, ↓reduceIte]; rw [abs_of_nonneg (by linarith)]; linarith
  · simp only [hmk, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hsum_nn]; linarith

private lemma interpExpectation_strict_step {n : ℕ} [NeZero n] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (θ : Fin n → ℝ≥0)
    {i₀ m₁ : Fin n} (hi₀m₁ : i₀ < m₁) (hθi₀ : 0 < θ i₀) (hθm₁ : 0 < θ m₁) :
    let μ : Fin n → ℝ := fun i ↦ α * (θ i : ℝ) / β
    interpExpectation α β θ μ m₁.1 < interpExpectation α β θ μ (m₁.1 + 1) := by
  intro μ
  have := isProbabilityMeasure_gammaMeasure hα hβ; have := gammaProd_isProbability hα hβ n
  have := piUnitUniform_isProbability n
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ div_nonneg (mul_nonneg hα.le (θ i).coe_nonneg) hβ.le
  let Sμ : ℝ := ∑ i : Fin n, μ i; let M : ℝ := 2 * Sμ + 1
  let θSum : ℝ := ∑ r : Fin n, (θ r : ℝ); let ε : ℝ := 1 / (8 * (θSum + 1))
  have hθSum_nn : 0 ≤ θSum := Finset.sum_nonneg fun r _ ↦ (θ r).coe_nonneg
  have hε_pos : 0 < ε := by positivity
  have h_exp (r : Fin n) : 3 / 4 < Real.exp (-((θ r : ℝ) * ε)) := by
    have h1 : (θ r : ℝ) ≤ θSum :=
      Finset.single_le_sum (fun j _ ↦ (θ j).coe_nonneg) (Finset.mem_univ r)
    have h2 : θSum * ε < 1 / 8 := by
      simp only [ε, one_div]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    nlinarith [add_one_le_exp (-((θ r : ℝ) * ε))]
  obtain ⟨Y₀, _, hY₀_cdf⟩ := exists_large_B_cdf_poisson_lt M (by positivity)
  let θMin : ℝ := min (θ i₀ : ℝ) (θ m₁ : ℝ)
  have hθMin_pos : 0 < θMin := lt_min hθi₀ hθm₁
  let B : ℝ := max (ε + 1) (Y₀ / θMin + 1)
  have hεB : ε < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB_pos : 0 < B := hε_pos.trans hεB
  have h_cdf {r} (hr : r = i₀ ∨ r = m₁) {b} (hb : b ∈ Ioo B (B + 1)) :
      cdf ((poissonMeasure (θ r * Real.toNNReal b)).map (Nat.cast : ℕ → ℝ)) M < 1 / 2 := by
    refine hY₀_cdf _ ?_
    have hθr : θMin ≤ (θ r : ℝ) := hr.elim (· ▸ min_le_left _ _) (· ▸ min_le_right _ _)
    have hB1 : Y₀ / θMin + 1 ≤ B := le_max_right _ _
    rw [NNReal.coe_mul, Real.coe_toNNReal b (hB_pos.trans hb.1).le]
    exact ((div_lt_iff₀' hθMin_pos).mp (by linarith [hb.1])).le.trans
      (mul_le_mul_of_nonneg_right hθr (hB_pos.trans hb.1).le)
  let Usets : Fin n → Set ℝ := fun i ↦ if i = i₀ ∨ i = m₁ then Ioo (1 / 2) (3 / 4)
    else if i < m₁ then Ioo 0 (Real.exp (-((θ i : ℝ) * (B + 1))))
    else Ioo 0 (Real.exp (-((θ i : ℝ) * ε)))
  let XVecSets : Fin n → Set ℝ := fun j ↦
    if j = m₁ then Ioo B (B + 1) else if m₁ < j then Ioo 0 ε else univ
  let R := Set.univ.pi Usets ×ˢ (Ioo (0 : ℝ) ε ×ˢ Set.univ.pi XVecSets)
  let Pjoint := (piUnitUniform n).prod (gammaProd α β n)
  have hR_meas : MeasurableSet R :=
    (MeasurableSet.univ_pi fun _ ↦ by dsimp [Usets]; split_ifs <;> exact measurableSet_Ioo).prod
      (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ ↦ by
        dsimp [XVecSets]; split_ifs <;> simp [measurableSet_Ioo]))
  have hU_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      0 < unitUniformMeasure (Ioo a b) := by
    rw [unitUniformMeasure_eq_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha hb), Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  have hU_pos (i : Fin n) : 0 < unitUniformMeasure (Usets i) := by
    have hexp c (hc : 0 ≤ c) := hU_Ioo le_rfl (exp_pos (-((θ i : ℝ) * c)))
      (exp_neg_mul_le_one (θ i).coe_nonneg hc)
    dsimp only [Usets]; split_ifs
    exacts [hU_Ioo (by norm_num) (by norm_num) (by norm_num), hexp (B + 1) (by linarith),
      hexp ε hε_pos.le]
  have hXVec_pos (j : Fin n) : 0 < gammaMeasure α β (XVecSets j) := by
    dsimp only [XVecSets]; split_ifs
    exacts [gammaMeasure_Ioo_pos hα hβ hB_pos.le (by linarith),
      gammaMeasure_Ioo_pos hα hβ le_rfl hε_pos, by rw [measure_univ]; exact one_pos]
  have hR_pos_enn : 0 < Pjoint R := by
    simp only [Pjoint, R, gammaProd, piUnitUniform_def, Measure.prod_prod, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hU_pos i).ne')
      (mul_ne_zero (gammaMeasure_Ioo_pos hα hβ le_rfl hε_pos).ne'
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hXVec_pos j).ne')))
  have hΔ_ge : ∀ z ∈ R, 2 * μ i₀ ≤ interpDelta θ μ m₁ z.1 z.2 := by
    rintro ⟨u, p⟩ ⟨hu, hp1, hp2⟩
    have hu_i₀ : u i₀ ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by simpa [Usets] using hu i₀ (mem_univ _)
    have hu_m₁ : u m₁ ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by simpa [Usets] using hu m₁ (mem_univ _)
    have hp2m₁ : p.2 m₁ ∈ Ioo B (B + 1) := by simpa [XVecSets] using hp2 m₁ (mem_univ _)
    have hp12 : p.1 ≠ p.2 m₁ := by linarith [hp1.2, hεB, hp2m₁.1]
    have hA {r} (hr : r = i₀ ∨ r = m₁) (hur : u r ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
        2 * Sμ + 1 < qPoisson θ r (p.2 m₁) (u r) := by
      rw [qPoisson_def, Measure.lt_quantile_iff _ (by linarith [hur.1]) (by linarith [hur.2])]
      exact (h_cdf hr hp2m₁).trans hur.1
    have h0_p1 {r} (hur : u r ∈ Ioo (1 / 2 : ℝ) (3 / 4)) : qPoisson θ r p.1 (u r) = 0 :=
      qPoisson_eq_zero_of_lt_exp θ r hp1.1.le hp1.2.le hε_pos.le (by linarith [hur.1])
        (hur.2.trans (h_exp r))
    rw [interpDelta_eq_psi]; dsimp only
    let g (a b : ℝ) (i : Fin n) : ℝ := if i < m₁ then qPoisson θ i a (u i)
      else if i = m₁ then qPoisson θ m₁ b (u m₁) else qPoisson θ i (p.2 i) (u i)
    set A₀ := qPoisson θ i₀ (p.2 m₁) (u i₀); set A₁ := qPoisson θ m₁ (p.2 m₁) (u m₁)
    have hg_eval a b (ha : a = p.1 ∨ a = p.2 m₁) (hb : b = p.1 ∨ b = p.2 m₁) (i : Fin n) :
        g a b i = (if i = i₀ ∧ a = p.2 m₁ then A₀ else 0) +
          (if i = m₁ ∧ b = p.2 m₁ then A₁ else 0) := by
      rcases lt_trichotomy i m₁ with him | rfl | hmj
      · by_cases hi0 : i = i₀
        · subst hi0; rcases ha with rfl | rfl <;> simp [g, him, hi₀m₁.ne, h0_p1 hu_i₀, A₀, hp12]
        · have hui : u i ∈ Ioo (0 : ℝ) (Real.exp (-((θ i : ℝ) * (B + 1)))) := by
            simpa [Usets, hi0, him.ne, him] using hu i (mem_univ _)
          rcases ha with rfl | rfl <;> simp [g, him, hi0, him.ne,
            qPoisson_eq_zero_of_lt_exp θ i hp1.1.le (by linarith [hp1.2]) (by linarith)
              hui.1 hui.2,
            qPoisson_eq_zero_of_lt_exp θ i (by linarith [hp2m₁.1]) hp2m₁.2.le (by linarith)
              hui.1 hui.2]
      · rcases hb with rfl | rfl <;> simp [g, hi₀m₁.ne', h0_p1 hu_m₁, A₁, hp12]
      · have hui : u i ∈ Ioo (0 : ℝ) (Real.exp (-((θ i : ℝ) * ε))) := by
          simpa [Usets, (hi₀m₁.trans hmj).ne', hmj.ne', not_lt.mpr hmj.le] using hu i (mem_univ _)
        have hpi : p.2 i ∈ Ioo (0 : ℝ) ε := by
          simpa [XVecSets, hmj.ne', hmj] using hp2 i (mem_univ _)
        simp [g, not_lt.mpr hmj.le, hmj.ne', (hi₀m₁.trans hmj).ne',
          qPoisson_eq_zero_of_lt_exp θ i hpi.1.le hpi.2.le hε_pos.le hui.1 hui.2]
    have hsup (k : Fin n) (x : Fin n → ℝ) :
        |∑ i ∈ Finset.Iic k, (x i - μ i)| ≤ prefixAbsMax μ x :=
      prefixAbsMax_apply μ x ▸
        Finset.le_sup' (fun k ↦ |∑ i ∈ Finset.Iic k, (x i - μ i)|) (Finset.mem_univ k)
    have hψaa : Sμ ≤ prefixAbsMax μ (g p.1 p.1) := by
      let kMax : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
      have hs : ∑ i ∈ Finset.Iic kMax, (g p.1 p.1 i - μ i) = -Sμ := by
        simp [funext fun i ↦ hg_eval _ _ (Or.inl rfl) (Or.inl rfl) i, hp12, Sμ, show
          Finset.Iic kMax = Finset.univ from Finset.eq_univ_iff_forall.mpr fun i ↦
            Finset.mem_Iic.mpr (Nat.le_pred_of_lt i.isLt)]
      exact (le_abs_self Sμ).trans (by rw [← abs_neg Sμ, ← hs]; exact hsup kMax _)
    have hψbb : A₀ + A₁ - ∑ i ∈ Finset.Iic m₁, μ i ≤ prefixAbsMax μ (g (p.2 m₁) (p.2 m₁)) :=
      (le_abs_self _).trans ((show ∑ i ∈ Finset.Iic m₁, (g (p.2 m₁) (p.2 m₁) i - μ i) =
        A₀ + A₁ - ∑ i ∈ Finset.Iic m₁, μ i by simp [funext fun i ↦
          hg_eval _ _ (Or.inr rfl) (Or.inr rfl) i, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hi₀m₁.le]) ▸ hsup m₁ _)
    have hψab : prefixAbsMax μ (g p.1 (p.2 m₁)) ≤ A₁ - ∑ i ∈ Finset.Iic m₁, μ i :=
      (show g p.1 (p.2 m₁) = fun i ↦ if i = m₁ then A₁ else 0 from funext fun i ↦ by
        simp [hg_eval _ _ (Or.inl rfl) (Or.inr rfl) i, hp12]) ▸
        prefixAbsMax_single_spike_le μ hμ_nn m₁ (by linarith [hA (Or.inr rfl) hu_m₁])
    have hψba : prefixAbsMax μ (g (p.2 m₁) p.1) ≤ A₀ - ∑ i ∈ Finset.Iic i₀, μ i :=
      (show g (p.2 m₁) p.1 = fun i ↦ if i = i₀ then A₀ else 0 from funext fun i ↦ by
        simp [hg_eval _ _ (Or.inr rfl) (Or.inl rfl) i, hp12]) ▸
        prefixAbsMax_single_spike_le μ hμ_nn i₀ (by linarith [hA (Or.inl rfl) hu_i₀])
    change 2 * μ i₀ ≤ (prefixAbsMax μ (g p.1 p.1) + prefixAbsMax μ (g (p.2 m₁) (p.2 m₁))) -
      (prefixAbsMax μ (g p.1 (p.2 m₁)) + prefixAbsMax μ (g (p.2 m₁) p.1))
    linarith [Finset.single_le_sum (fun i _ ↦ hμ_nn i) (Finset.mem_univ i₀),
      Finset.single_le_sum (fun i _ ↦ hμ_nn i) (Finset.mem_Iic.mpr (le_refl i₀))]
  have ⟨hΔ_int, hdiff⟩ := integrable_and_two_mul_interpExpectation_diff hα hβ θ μ m₁
  have hpos_diff : 0 < ∫ z, interpDelta θ μ m₁ z.1 z.2 ∂Pjoint := calc
    0 < (2 * μ i₀) * Pjoint.real R := mul_pos (mul_pos two_pos (div_pos (mul_pos hα hθi₀) hβ))
        (by rw [measureReal_def]; exact ENNReal.toReal_pos hR_pos_enn.ne' (measure_ne_top _ _))
    _ = ∫ _ in R, (2 * μ i₀) ∂Pjoint := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in R, interpDelta θ μ m₁ z.1 z.2 ∂Pjoint := setIntegral_mono_on
        (integrableOn_const (hs := measure_ne_top Pjoint R)) hΔ_int.integrableOn hR_meas hΔ_ge
    _ ≤ ∫ z, interpDelta θ μ m₁ z.1 z.2 ∂Pjoint := setIntegral_le_integral hΔ_int
        ((ae_prod_mem_Ioo_piUnitUniform hα hβ).mono fun z hz ↦ interpDelta_nonneg θ μ m₁ hz z.2)
  linarith

/-- Strict amplification under Gamma mixing (`prop:amplification`): whenever `i₀ < m₁` are two
coordinates with strictly positive weights `0 < θ i₀` and `0 < θ m₁`, the dependent expected
maximum absolute centered partial sum is strictly larger than the moment-matched independent one.
-/
theorem amplification_under_gamma_mixing_strict {Ω₁ Ω₂ : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin n → Ω₁ → ℕ} {Xind : Fin n → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    {i₀ m₁ : Fin n} (hi₀m₁ : i₀ < m₁) (hθi₀ : 0 < θ i₀) (hθm₁ : 0 < θ m₁)
    (hLaw : HasPoissonGammaLaw Λ Xdep α β θ P₁)
    (hXind : ∀ i, HasLaw (Xind i) (negativeBinomialMeasure α (β / (β + θ i))) P₂)
    (hind : iIndepFun Xind P₂) : P₂[maxAbsPartialSum Xind (fun i ↦ α * (θ i : ℝ) / β)] <
      P₁[maxAbsPartialSum Xdep (fun i ↦ α * (θ i : ℝ) / β)] := by
  let μ : Fin n → ℝ := fun i ↦ α * (θ i : ℝ) / β
  rw [integral_maxAbsPartialSum_ind hα hβ hXind hind μ,
    integral_maxAbsPartialSum_dep hα hβ hLaw μ]
  exact lt_of_le_of_lt (interpExpectation_mono hα hβ θ μ (Nat.zero_le m₁.1) m₁.isLt.le)
    (lt_of_lt_of_le (interpExpectation_strict_step hα hβ θ hi₀m₁ hθi₀ hθm₁)
      (interpExpectation_mono hα hβ θ μ (Nat.succ_le_of_lt m₁.isLt) le_rfl))

/-- Strict amplification whenever `2 ≤ n` and every coordinate weight `θ i` is positive. -/
theorem amplification_under_gamma_mixing_strict_of_pos {Ω₁ Ω₂ : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin n → Ω₁ → ℕ} {Xind : Fin n → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0} (hn : 2 ≤ n) (hθ : ∀ i, 0 < θ i)
    (hLaw : HasPoissonGammaLaw Λ Xdep α β θ P₁)
    (hXind : ∀ i, HasLaw (Xind i) (negativeBinomialMeasure α (β / (β + θ i))) P₂)
    (hind : iIndepFun Xind P₂) : P₂[maxAbsPartialSum Xind (fun i ↦ α * (θ i : ℝ) / β)] <
      P₁[maxAbsPartialSum Xdep (fun i ↦ α * (θ i : ℝ) / β)] :=
  amplification_under_gamma_mixing_strict hα hβ (i₀ := ⟨0, by omega⟩) (m₁ := ⟨1, by omega⟩)
    (Fin.mk_lt_mk.mpr zero_lt_one) (hθ _) (hθ _) hLaw hXind hind

/-- Exact moment-matched form of `amplification_under_gamma_mixing_strict`. -/
theorem amplification_under_gamma_mixing_of_moments_strict {Ω₁ Ω₂ : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin n → Ω₁ → ℕ} {Xind : Fin n → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    {i₀ m₁ : Fin n} (hi₀m₁ : i₀ < m₁) (hθi₀ : 0 < θ i₀) (hθm₁ : 0 < θ m₁)
    {r p : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (hmean : ∀ i, nbMean (r i) (p i) = α * (θ i : ℝ) / β)
    (hvar : ∀ i, nbVariance (r i) (p i) = α * (θ i : ℝ) * (β + θ i) / β ^ 2)
    (hLaw : HasPoissonGammaLaw Λ Xdep α β θ P₁)
    (hXind : ∀ i, HasLaw (Xind i) (negativeBinomialMeasure (r i) (p i)) P₂)
    (hind : iIndepFun Xind P₂) : P₂[maxAbsPartialSum Xind (fun i ↦ α * (θ i : ℝ) / β)] <
      P₁[maxAbsPartialSum Xdep (fun i ↦ α * (θ i : ℝ) / β)] :=
  amplification_under_gamma_mixing_strict hα hβ hi₀m₁ hθi₀ hθm₁ hLaw (fun i ↦ by
    rw [← moment_matched_nb_law_eq hα hβ (hr i) (hp0 i) (hp1 i) (hmean i) (hvar i)]
    exact hXind i) hind

/-- Direct moment-matched amplification inequality expressed via Bochner expectations and
variances of the coordinate count variables. -/
theorem amplification_under_gamma_mixing_of_eq_moments {Ω₁ Ω₂ : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin n → Ω₁ → ℕ} {Xind : Fin n → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {θ : Fin n → ℝ≥0}
    {r p : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (hLaw : HasPoissonGammaLaw Λ Xdep α β θ P₁)
    (hXind : ∀ i, HasLaw (Xind i) (negativeBinomialMeasure (r i) (p i)) P₂)
    (hind : iIndepFun Xind P₂)
    (hmean : ∀ i, P₂[fun ω ↦ (Xind i ω : ℝ)] = P₁[fun ω ↦ (Xdep i ω : ℝ)])
    (hvar : ∀ i, variance (fun ω ↦ (Xind i ω : ℝ)) P₂ =
      variance (fun ω ↦ (Xdep i ω : ℝ)) P₁) :
    P₂[maxAbsPartialSum Xind (fun i ↦ P₂[fun ω ↦ (Xind i ω : ℝ)])] ≤
      P₁[maxAbsPartialSum Xdep (fun i ↦ P₁[fun ω ↦ (Xdep i ω : ℝ)])] := by
  have hμ i := integral_coord_of_hasPoissonGammaLaw hα hβ hLaw i
  rw [show (fun i ↦ P₁[fun ω ↦ (Xdep i ω : ℝ)]) = fun i ↦ α * (θ i : ℝ) / β from funext hμ,
    show (fun i ↦ P₂[fun ω ↦ (Xind i ω : ℝ)]) = fun i ↦ α * (θ i : ℝ) / β from
      funext fun i ↦ (hmean i).trans (hμ i)]
  exact amplification_under_gamma_mixing_of_moments hα hβ hr hp0 hp1
    (fun i ↦ by rw [← nb_expectation_eq (hXind i) (hr i) (hp0 i) (hp1 i), hmean i, hμ i])
    (fun i ↦ by rw [← nb_variance_eq (hXind i) (hr i) (hp0 i) (hp1 i), hvar i,
      variance_coord_of_hasPoissonGammaLaw hα hβ hLaw i]) hLaw hXind hind

private lemma collapse_theta_one_zero {Ω : Type*} (α β : ℝ) (Y : Fin 2 → Ω → ℕ)
    (ω : Ω) (h1 : Y 1 ω = 0) :
    maxAbsPartialSum Y (fun i ↦ α * ((![1, 0] : Fin 2 → ℝ≥0) i : ℝ) / β) ω =
      |(Y 0 ω : ℝ) - α / β| := by
  let μ : Fin 2 → ℝ := fun i ↦ α * ((![1, 0] : Fin 2 → ℝ≥0) i : ℝ) / β
  have hk (k : Fin 2) : |centeredPartialSum Y μ k ω| = |(Y 0 ω : ℝ) - α / β| := by
    fin_cases k <;> simp [centeredPartialSum_apply, show Finset.Iic (0 : Fin 2) = {0} from rfl,
      show Finset.Iic (1 : Fin 2) = {0, 1} from by decide, h1, μ]
  rw [maxAbsPartialSum_apply]
  exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ (hk k).le) ((hk 0).symm.le.trans
    (Finset.le_sup' (fun k ↦ |centeredPartialSum Y μ k ω|) (Finset.mem_univ 0)))

/-- Sharpness witness for `prop:amplification`: when `n = 2` and `θ = ![1, 0]`, the weights
`θ 0 ≠ θ 1` are not all equal, yet equality holds because the second coordinate vanishes almost
surely in both models. -/
theorem amplification_eq_at_theta_one_zero {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Λ : Ω₁ → ℝ} {Xdep : Fin 2 → Ω₁ → ℕ} {Xind : Fin 2 → Ω₂ → ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ Xdep α β ![1, 0] P₁)
    (hXind : ∀ i, HasLaw (Xind i)
      (negativeBinomialMeasure α (β / (β + (![1, 0] : Fin 2 → ℝ≥0) i))) P₂) :
    P₂[maxAbsPartialSum Xind (fun i ↦ α * ((![1, 0] : Fin 2 → ℝ≥0) i : ℝ) / β)] =
      P₁[maxAbsPartialSum Xdep (fun i ↦ α * ((![1, 0] : Fin 2 → ℝ≥0) i : ℝ) / β)] := by
  have hd : negativeBinomialMeasure α (β / (β + ((![1, 0] : Fin 2 → ℝ≥0) 1 : ℝ))) =
      Measure.dirac 0 := by
    simp [div_self hβ.ne', negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hα.le]
  have hLaw1 : HasLaw (Xdep 1) (Measure.dirac 0) P₁ :=
    hd ▸ hasLaw_coord_of_hasPoissonGammaLaw hα hβ hLaw 1
  have hXind1 : HasLaw (Xind 1) (Measure.dirac 0) P₂ := hd ▸ hXind 1
  have h1 := integral_congr_ae
    (hXind1.ae_eq_of_dirac.mono fun _ ↦ collapse_theta_one_zero α β Xind _)
  have h2 := integral_congr_ae
    (hLaw1.ae_eq_of_dirac.mono fun _ ↦ collapse_theta_one_zero α β Xdep _)
  rw [h1, h2]
  have hmeas : Measurable fun k : ℕ ↦ |(k : ℝ) - α / β| :=
    continuous_abs.measurable.comp (measurable_from_nat.sub measurable_const)
  rw [((hasLaw_map hmeas.aemeasurable).fun_comp (hXind 0)).integral_eq,
    ((hasLaw_map hmeas.aemeasurable).fun_comp
      (hasLaw_coord_of_hasPoissonGammaLaw hα hβ hLaw 0)).integral_eq]

end Papers.arxiv_2602_18184

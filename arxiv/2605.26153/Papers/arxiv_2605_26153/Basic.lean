module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo, Chanatip
   Sujsuntinukul, "Convergence criteria for Frullani-type integrals involving differences of
   cosines", arXiv:2605.26153 (v2), https://arxiv.org/abs/2605.26153. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Foundations and Preliminary Integration Lemmas for Cosine-Difference Frullani Integrals

This module defines improper integrals on `(0, ∞)`, the cosine-difference and sine-difference
Frullani-type integrands `f_{p, q}[α, β]` and `h_{p, q}[α, β]`, and proves the basic symmetry
relations together with the preliminary improper-integral identities of Section 2.

## Main declarations

- `Papers.arxiv_2605_26153.HasImproperIntegralIoi`: bilateral improper integral on `(0, ∞)`
  defined via `Tendsto (fun p ↦ ∫ x in p.1..p.2, g x) (𝓝[>] 0 ×ˢ atTop) (𝓝 I)`.
- `Papers.arxiv_2605_26153.cosDiffIntegrand`, `Papers.arxiv_2605_26153.cosDiffIntegral`:
  the integrand `f_{p, q}[α, β](x) = (cos (α x) - cos (β x)) ^ p / x ^ q` and its improper
  integral `𝓘_{p, q}(α, β)`.
- `Papers.arxiv_2605_26153.sinDiffIntegrand`, `Papers.arxiv_2605_26153.sinDiffIntegral`:
  the integrand `h_{p, q}[α, β](x) = (sin (α x) - sin (β x)) ^ p / x ^ q` and its improper
  integral `𝓚_{p, q}(α, β)`.
- `Papers.arxiv_2605_26153.hasImproperIntegralIoi_cos_sub_cos_div` and
  `Papers.arxiv_2605_26153.hasImproperIntegralIoi_sin_div`: Lemma 2.1 (`basic1`).
- `Papers.arxiv_2605_26153.hasImproperIntegralIoi_div_pow_eq_iteratedDeriv`: Lemma 2.2 (`l4`).

## Source correspondence

- `main.tex` (`arXiv:2605.26153v2`), Equation (1.2) (`main`),
  Lemma 2.1 (`basic1`), Lemma 2.2 (`l4`), and Section 6 (`sec6`).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Papers.arxiv_2605_26153

/-! ### Improper integrals on `(0, ∞)` -/

/-- Bilateral improper integral of `g : ℝ → ℝ` on `(0, ∞)`: `∫ x in ε..R, g x` converges to `I`
as `(ε, R) → (0⁺, +∞)` along `(𝓝[>] 0) ×ˢ atTop`. -/
def HasImproperIntegralIoi (g : ℝ → ℝ) (I : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x) (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 I)

/-- Existence of a finite bilateral improper integral of `g : ℝ → ℝ` on `(0, ∞)`. -/
def ImproperIntegrableIoi (g : ℝ → ℝ) : Prop :=
  ∃ I : ℝ, HasImproperIntegralIoi g I

/-- The value of the improper integral of `g` on `(0, ∞)` when it converges. -/
noncomputable def improperIntegralIoi (g : ℝ → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ) ×ˢ atTop) (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x)

lemma HasImproperIntegralIoi.unique {g : ℝ → ℝ} {I₁ I₂ : ℝ}
    (h₁ : HasImproperIntegralIoi g I₁) (h₂ : HasImproperIntegralIoi g I₂) : I₁ = I₂ :=
  tendsto_nhds_unique h₁ h₂

lemma HasImproperIntegralIoi.improperIntegrableIoi {g : ℝ → ℝ} {I : ℝ}
    (h : HasImproperIntegralIoi g I) : ImproperIntegrableIoi g :=
  ⟨I, h⟩

lemma HasImproperIntegralIoi.improperIntegralIoi_eq {g : ℝ → ℝ} {I : ℝ}
    (h : HasImproperIntegralIoi g I) : improperIntegralIoi g = I :=
  h.limUnder_eq

lemma hasImproperIntegralIoi_zero : HasImproperIntegralIoi (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  simp [HasImproperIntegralIoi]

lemma HasImproperIntegralIoi.const_mul {g : ℝ → ℝ} {I : ℝ} (c : ℝ)
    (h : HasImproperIntegralIoi g I) : HasImproperIntegralIoi (fun x ↦ c * g x) (c * I) := by
  simpa only [HasImproperIntegralIoi, intervalIntegral.integral_const_mul] using
    Filter.Tendsto.const_mul c h

lemma HasImproperIntegralIoi.neg {g : ℝ → ℝ} {I : ℝ}
    (h : HasImproperIntegralIoi g I) : HasImproperIntegralIoi (fun x ↦ -g x) (-I) := by
  simpa only [HasImproperIntegralIoi, intervalIntegral.integral_neg] using Filter.Tendsto.neg h

lemma HasImproperIntegralIoi.congr {g₁ g₂ : ℝ → ℝ} {I : ℝ}
    (h : HasImproperIntegralIoi g₁ I) (heq : ∀ x ∈ Ioi (0 : ℝ), g₁ x = g₂ x) :
    HasImproperIntegralIoi g₂ I := by
  refine h.congr' ?_
  filter_upwards [prod_mem_prod (eventually_nhdsWithin_of_forall fun _ hx ↦ hx)
    (eventually_atTop.2 ⟨1, fun _ hx ↦ zero_lt_one.trans_le hx⟩)] with p hp
  refine intervalIntegral.integral_congr fun x hx ↦ heq x ?_
  exact lt_of_lt_of_le (lt_min hp.1 hp.2) hx.1

private lemma eventually_uIcc_subset_Ioi :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, uIcc p.1 p.2 ⊆ Ioi 0 := by
  filter_upwards [prod_mem_prod (eventually_nhdsWithin_of_forall fun _ hx ↦ hx)
    (eventually_atTop.2 ⟨1, fun _ hx ↦ zero_lt_one.trans_le hx⟩)] with p hp
  simp at hp
  simp [uIcc, Icc_subset_Ioi_iff, hp.1, hp.2]

lemma HasImproperIntegralIoi.add {g₁ g₂ : ℝ → ℝ} {I₁ I₂ : ℝ}
    (hloc₁ : LocallyIntegrableOn g₁ (Ioi 0)) (hloc₂ : LocallyIntegrableOn g₂ (Ioi 0))
    (h₁ : HasImproperIntegralIoi g₁ I₁) (h₂ : HasImproperIntegralIoi g₂ I₂) :
    HasImproperIntegralIoi (fun x ↦ g₁ x + g₂ x) (I₁ + I₂) := by
  refine (Filter.Tendsto.add h₁ h₂).congr' ?_
  filter_upwards [eventually_uIcc_subset_Ioi] with p hsub
  have hi₁ : IntervalIntegrable g₁ volume p.1 p.2 :=
    intervalIntegrable_iff.mpr
      ((hloc₁.integrableOn_compact_subset hsub isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hi₂ : IntervalIntegrable g₂ volume p.1 p.2 :=
    intervalIntegrable_iff.mpr
      ((hloc₂.integrableOn_compact_subset hsub isCompact_uIcc).mono_set uIoc_subset_uIcc)
  exact (intervalIntegral.integral_add hi₁ hi₂).symm

lemma HasImproperIntegralIoi.sub {g₁ g₂ : ℝ → ℝ} {I₁ I₂ : ℝ}
    (hloc₁ : LocallyIntegrableOn g₁ (Ioi 0)) (hloc₂ : LocallyIntegrableOn g₂ (Ioi 0))
    (h₁ : HasImproperIntegralIoi g₁ I₁) (h₂ : HasImproperIntegralIoi g₂ I₂) :
    HasImproperIntegralIoi (fun x ↦ g₁ x - g₂ x) (I₁ - I₂) := by
  have hadd := h₁.add hloc₁ hloc₂.neg h₂.neg
  simpa only [sub_eq_add_neg, Pi.neg_apply] using hadd

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {a b : ℝ} (hi : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, g i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have h1 := hi k (Finset.mem_insert_self k s)
    obtain ⟨h2, heq⟩ := ih fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')
    exact ⟨h1.add h2, by rw [intervalIntegral.integral_add h1 h2, heq]⟩

lemma hasImproperIntegralIoi_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {I : ι → ℝ}
    (hloc : ∀ i ∈ s, LocallyIntegrableOn (g i) (Ioi 0))
    (h : ∀ i ∈ s, HasImproperIntegralIoi (g i) (I i)) :
    HasImproperIntegralIoi (fun x ↦ ∑ i ∈ s, g i x) (∑ i ∈ s, I i) := by
  classical
  have ht : Tendsto (fun p : ℝ × ℝ ↦ ∑ i ∈ s, ∫ x in p.1..p.2, g i x)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (∑ i ∈ s, I i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact Filter.Tendsto.add (h a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hloc i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
  refine ht.congr' ?_
  filter_upwards [eventually_uIcc_subset_Ioi] with p hsub
  have hi : ∀ i ∈ s, IntervalIntegrable (g i) volume p.1 p.2 := fun i hi ↦
    intervalIntegrable_iff.mpr
      (((hloc i hi).integrableOn_compact_subset hsub isCompact_uIcc).mono_set uIoc_subset_uIcc)
  exact (intervalIntegrable_finset_sum_aux s hi).2.symm

lemma HasImproperIntegralIoi.comp_mul_pos {g : ℝ → ℝ} {I c : ℝ} (hc : 0 < c)
    (h : HasImproperIntegralIoi g I) :
    HasImproperIntegralIoi (fun x ↦ g (c * x)) (c⁻¹ * I) := by
  have h1 : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have hcont : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := c)).mul
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (eventually_nhdsWithin_of_forall fun _ hx ↦ mul_pos hc hx)
  have h2 : Tendsto (fun R : ℝ ↦ c * R) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
  have hcomp : Tendsto (fun p : ℝ × ℝ ↦ ∫ u in (c * p.1)..(c * p.2), g u)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 I) :=
    h.comp (h1.prodMap h2)
  have hscale : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g (c * x)) =
      fun p : ℝ × ℝ ↦ c⁻¹ * ∫ u in (c * p.1)..(c * p.2), g u := by
    ext p
    rw [intervalIntegral.integral_comp_mul_left g hc.ne', smul_eq_mul]
  rw [HasImproperIntegralIoi, hscale]
  exact Filter.Tendsto.const_mul c⁻¹ hcomp

private lemma tendsto_integral_zero_left_of_integrableOn {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioc (0 : ℝ) 1)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε, g x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let g₁ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator g
  have hint₁ : IntegrableOn g₁ (Ioi (0 : ℝ)) := by
    rw [MeasureTheory.integrableOn_indicator_iff
        (measurableSet_Ioc (a := (0 : ℝ)) (b := (1 : ℝ))).nullMeasurableSet,
      inter_eq_left.2 Ioc_subset_Ioi_self]
    exact hint
  have hcont : Tendsto (fun ε : ℝ ↦ ∫ x in Ioi ε, g₁ x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ), g₁ x)) :=
    (IntegrableOn.continuousWithinAt_Ici_primitive_Ioi hint₁).mono_left
      (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
  have hsub : (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..ε, g x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ (∫ x in Ioi (0 : ℝ), g₁ x) - ∫ x in Ioi ε, g₁ x := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε₀ hε₁
    have heq : ∫ x in (0 : ℝ)..ε, g x = ∫ x in (0 : ℝ)..ε, g₁ x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le hε₀.le] at hx
      have hxmem : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hε₁.le⟩
      simp [g₁, hxmem]
    have hunion : Ioc (0 : ℝ) ε ∪ Ioi ε = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hε₀.le
    have hdisj : Disjoint (Ioc (0 : ℝ) ε) (Ioi ε) :=
      Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ not_lt.2 hx₁.2 hx₂
    have hsplit_int : ∫ x in Ioi (0 : ℝ), g₁ x =
        (∫ x in Ioc (0 : ℝ) ε, g₁ x) + ∫ x in Ioi ε, g₁ x := by
      rw [← hunion]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hint₁.mono_set Ioc_subset_Ioi_self) (hint₁.mono_set (Ioi_subset_Ioi hε₀.le))
    rw [heq, intervalIntegral.integral_of_le hε₀.le, hsplit_int, add_sub_cancel_right]
  rw [tendsto_congr' hsub]
  convert (tendsto_const_nhds (x := ∫ x in Ioi (0 : ℝ), g₁ x)).sub hcont using 1
  simp

lemma IntegrableOn.hasImproperIntegralIoi {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioi (0 : ℝ))) :
    HasImproperIntegralIoi g (∫ x in Ioi (0 : ℝ), g x) := by
  have h0 := tendsto_integral_zero_left_of_integrableOn (hint.mono_set Ioc_subset_Ioi_self)
  have htop : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, g x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), g x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hsplit : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ atTop]
      fun p ↦ (∫ x in (0 : ℝ)..p.2, g x) - ∫ x in (0 : ℝ)..p.1, g x := by
    filter_upwards [prod_mem_prod
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))
      (eventually_atTop.2 ⟨1, fun _ hx ↦ hx⟩)] with p hp
    have hp1 : 0 < p.1 := hp.1.1
    have hp1_lt : p.1 < 1 := hp.1.2
    have hp2 : 1 ≤ p.2 := hp.2
    have hle12 : p.1 ≤ p.2 := by linarith
    have hi1 : IntervalIntegrable g volume 0 p.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp1.le).mpr
        (hint.mono_set Ioc_subset_Ioi_self)
    have hi2 : IntervalIntegrable g volume p.1 p.2 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle12).mpr
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hp1.le)))
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  rw [HasImproperIntegralIoi, tendsto_congr' hsplit,
    show (∫ x in Ioi (0 : ℝ), g x) = (∫ x in Ioi (0 : ℝ), g x) - 0 from (sub_zero _).symm]
  exact (htop.comp tendsto_snd).sub (h0.comp tendsto_fst)

lemma hasImproperIntegralIoi_iff_tendsto_atTop {g : ℝ → ℝ} {I : ℝ}
    (hloc : LocallyIntegrableOn g (Ioi (0 : ℝ))) (hint0 : IntegrableOn g (Ioc (0 : ℝ) 1)) :
    HasImproperIntegralIoi g I ↔ Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, g x) atTop (𝓝 I) := by
  have h0 := tendsto_integral_zero_left_of_integrableOn hint0
  have hsplit : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ atTop]
      fun p ↦ (∫ x in (0 : ℝ)..p.2, g x) - ∫ x in (0 : ℝ)..p.1, g x := by
    filter_upwards [prod_mem_prod
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))
      (eventually_atTop.2 ⟨1, fun _ hx ↦ hx⟩)] with p hp
    have hp1 : 0 < p.1 := hp.1.1
    have hp2 : 0 < p.2 := zero_lt_one.trans_le hp.2
    have hi1 : IntervalIntegrable g volume 0 p.1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp1.le).mpr
        (hint0.mono_set (Ioc_subset_Ioc_right hp.1.2.le))
    have hsub : uIcc p.1 p.2 ⊆ Ioi 0 := by
      simp [uIcc, Icc_subset_Ioi_iff, hp1, hp2]
    have hi2 : IntervalIntegrable g volume p.1 p.2 :=
      intervalIntegrable_iff.mpr
        ((hloc.integrableOn_compact_subset hsub isCompact_uIcc).mono_set uIoc_subset_uIcc)
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  constructor
  · intro h
    rw [HasImproperIntegralIoi, tendsto_congr' hsplit] at h
    have h_add := h.add (h0.comp tendsto_fst)
    have hsimp : ∀ p : ℝ × ℝ,
        ((∫ x in (0 : ℝ)..p.2, g x) - ∫ x in (0 : ℝ)..p.1, g x) +
          ((fun ε ↦ ∫ x in (0 : ℝ)..ε, g x) ∘ Prod.fst) p =
          ∫ x in (0 : ℝ)..p.2, g x := fun p ↦ by
      simp [sub_add_cancel]
    simp_rw [hsimp, add_zero] at h_add
    rw [Filter.tendsto_def] at h_add ⊢
    intro U hU
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp (h_add U hU)
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨ε, hε⟩ := Filter.nonempty_of_mem hV
    exact Filter.mem_of_superset hW fun R hR ↦ hVW (mk_mem_prod hε hR)
  · intro htop
    rw [HasImproperIntegralIoi, tendsto_congr' hsplit,
      show I = I - 0 from (sub_zero I).symm]
    exact (htop.comp tendsto_snd).sub (h0.comp tendsto_fst)

lemma hasImproperIntegralIoi_iff_tendsto_nhdsWithin {g : ℝ → ℝ} {I : ℝ}
    (hloc : LocallyIntegrableOn g (Ioi (0 : ℝ))) (hint1 : IntegrableOn g (Ioi (1 : ℝ))) :
    HasImproperIntegralIoi g I ↔
      Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, g x) (𝓝[>] (0 : ℝ))
        (𝓝 (I - ∫ x in Ioi (1 : ℝ), g x)) := by
  have htop : Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R, g x) atTop (𝓝 (∫ x in Ioi (1 : ℝ), g x)) :=
    intervalIntegral_tendsto_integral_Ioi 1 hint1 tendsto_id
  have hsplit : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ atTop]
      fun p ↦ (∫ x in p.1..1, g x) + ∫ x in (1 : ℝ)..p.2, g x := by
    filter_upwards [prod_mem_prod
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))
      (eventually_atTop.2 ⟨1, fun _ hx ↦ hx⟩)] with p hp
    have hp1 : 0 < p.1 := hp.1.1
    have hp2 : 1 ≤ p.2 := hp.2
    have hsub1 : uIcc p.1 1 ⊆ Ioi 0 := by
      simp [uIcc, Icc_subset_Ioi_iff, hp1]
    have hi1 : IntervalIntegrable g volume p.1 1 :=
      intervalIntegrable_iff.mpr
        ((hloc.integrableOn_compact_subset hsub1 isCompact_uIcc).mono_set uIoc_subset_uIcc)
    have hi2 : IntervalIntegrable g volume 1 p.2 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp2).mpr
        (hint1.mono_set Ioc_subset_Ioi_self)
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  constructor
  · intro h
    rw [HasImproperIntegralIoi, tendsto_congr' hsplit] at h
    have h_sub := h.sub (htop.comp tendsto_snd)
    have hsimp : ∀ p : ℝ × ℝ,
        ((∫ x in p.1..1, g x) + ∫ x in (1 : ℝ)..p.2, g x) -
          ((fun R ↦ ∫ x in (1 : ℝ)..R, g x) ∘ Prod.snd) p =
          ∫ x in p.1..1, g x := fun p ↦ by
      simp [add_sub_cancel_right]
    simp_rw [hsimp] at h_sub
    rw [Filter.tendsto_def] at h_sub ⊢
    intro U hU
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp (h_sub U hU)
    obtain ⟨R, hR⟩ := Filter.nonempty_of_mem hW
    exact Filter.mem_of_superset hV fun ε hε ↦ hVW (mk_mem_prod hε hR)
  · intro h0
    have hsum : I = (I - ∫ x in Ioi (1 : ℝ), g x) + ∫ x in Ioi (1 : ℝ), g x :=
      (sub_add_cancel _ _).symm
    rw [HasImproperIntegralIoi, tendsto_congr' hsplit, hsum]
    exact (h0.comp tendsto_fst).add (htop.comp tendsto_snd)

/-! ### Frullani-type integrands `f_{p, q}[α, β]` and `h_{p, q}[α, β]` -/

/-- The cosine-difference integrand `f_{p, q}[α, β](x) = (cos (α x) - cos (β x)) ^ p / x ^ q`. -/
noncomputable def cosDiffIntegrand (p q : ℕ) (α β x : ℝ) : ℝ :=
  (Real.cos (α * x) - Real.cos (β * x)) ^ p / x ^ q

/-- Statement that `𝓘_{p, q}(α, β) = ∫_0^∞ f_{p, q}[α, β](x) dx` converges to `I`. -/
def HasCosDiffIntegral (p q : ℕ) (α β I : ℝ) : Prop :=
  HasImproperIntegralIoi (cosDiffIntegrand p q α β) I

/-- Statement that `𝓘_{p, q}(α, β)` converges to a finite real value. -/
def CosDiffConverges (p q : ℕ) (α β : ℝ) : Prop :=
  ImproperIntegrableIoi (cosDiffIntegrand p q α β)

/-- Value of the improper integral `𝓘_{p, q}(α, β) = ∫_0^∞ f_{p, q}[α, β](x) dx`. -/
noncomputable def cosDiffIntegral (p q : ℕ) (α β : ℝ) : ℝ :=
  improperIntegralIoi (cosDiffIntegrand p q α β)

/-- The sine-difference integrand `h_{p, q}[α, β](x) = (sin (α x) - sin (β x)) ^ p / x ^ q`. -/
noncomputable def sinDiffIntegrand (p q : ℕ) (α β x : ℝ) : ℝ :=
  (Real.sin (α * x) - Real.sin (β * x)) ^ p / x ^ q

/-- Statement that `𝓚_{p, q}(α, β) = ∫_0^∞ h_{p, q}[α, β](x) dx` converges to `I`. -/
def HasSinDiffIntegral (p q : ℕ) (α β I : ℝ) : Prop :=
  HasImproperIntegralIoi (sinDiffIntegrand p q α β) I

/-- Statement that `𝓚_{p, q}(α, β)` converges to a finite real value. -/
def SinDiffConverges (p q : ℕ) (α β : ℝ) : Prop :=
  ImproperIntegrableIoi (sinDiffIntegrand p q α β)

/-- Value of the improper integral `𝓚_{p, q}(α, β) = ∫_0^∞ h_{p, q}[α, β](x) dx`. -/
noncomputable def sinDiffIntegral (p q : ℕ) (α β : ℝ) : ℝ :=
  improperIntegralIoi (sinDiffIntegrand p q α β)

lemma ImproperIntegrableIoi_def (g : ℝ → ℝ) :
    ImproperIntegrableIoi g ↔ ∃ I : ℝ, HasImproperIntegralIoi g I := Iff.rfl

lemma CosDiffConverges_def (p q : ℕ) (α β : ℝ) :
    CosDiffConverges p q α β ↔ ImproperIntegrableIoi (cosDiffIntegrand p q α β) := Iff.rfl

lemma SinDiffConverges_def (p q : ℕ) (α β : ℝ) :
    SinDiffConverges p q α β ↔ ImproperIntegrableIoi (sinDiffIntegrand p q α β) := Iff.rfl

lemma cosDiffIntegrand_def (p q : ℕ) (α β x : ℝ) :
    cosDiffIntegrand p q α β x = (Real.cos (α * x) - Real.cos (β * x)) ^ p / x ^ q :=
  rfl

lemma sinDiffIntegrand_def (p q : ℕ) (α β x : ℝ) :
    sinDiffIntegrand p q α β x = (Real.sin (α * x) - Real.sin (β * x)) ^ p / x ^ q :=
  rfl

lemma continuousOn_cosDiffIntegrand (p q : ℕ) (α β : ℝ) :
    ContinuousOn (cosDiffIntegrand p q α β) (Ioi (0 : ℝ)) := by
  unfold cosDiffIntegrand
  fun_prop (disch := intro x hx; exact pow_ne_zero q (ne_of_gt hx))

lemma continuousOn_sinDiffIntegrand (p q : ℕ) (α β : ℝ) :
    ContinuousOn (sinDiffIntegrand p q α β) (Ioi (0 : ℝ)) := by
  unfold sinDiffIntegrand
  fun_prop (disch := intro x hx; exact pow_ne_zero q (ne_of_gt hx))

lemma locallyIntegrableOn_cosDiffIntegrand (p q : ℕ) (α β : ℝ) :
    LocallyIntegrableOn (cosDiffIntegrand p q α β) (Ioi (0 : ℝ)) :=
  (continuousOn_cosDiffIntegrand p q α β).locallyIntegrableOn measurableSet_Ioi

lemma locallyIntegrableOn_sinDiffIntegrand (p q : ℕ) (α β : ℝ) :
    LocallyIntegrableOn (sinDiffIntegrand p q α β) (Ioi (0 : ℝ)) :=
  (continuousOn_sinDiffIntegrand p q α β).locallyIntegrableOn measurableSet_Ioi

lemma cosDiffIntegrand_neg_left (p q : ℕ) (α β x : ℝ) :
    cosDiffIntegrand p q (-α) β x = cosDiffIntegrand p q α β x := by
  simp [cosDiffIntegrand, neg_mul]

lemma cosDiffIntegrand_neg_right (p q : ℕ) (α β x : ℝ) :
    cosDiffIntegrand p q α (-β) x = cosDiffIntegrand p q α β x := by
  simp [cosDiffIntegrand, neg_mul]

lemma cosDiffIntegrand_abs (p q : ℕ) (α β x : ℝ) :
    cosDiffIntegrand p q |α| |β| x = cosDiffIntegrand p q α β x := by
  rcases le_total 0 α with hα | hα <;> rcases le_total 0 β with hβ | hβ
  · simp [abs_of_nonneg hα, abs_of_nonneg hβ]
  · simp [abs_of_nonneg hα, abs_of_nonpos hβ, cosDiffIntegrand_neg_right]
  · simp [abs_of_nonpos hα, abs_of_nonneg hβ, cosDiffIntegrand_neg_left]
  · simp [abs_of_nonpos hα, abs_of_nonpos hβ, cosDiffIntegrand_neg_left, cosDiffIntegrand_neg_right]

lemma cosDiffIntegrand_swap (p q : ℕ) (α β x : ℝ) :
    cosDiffIntegrand p q β α x = (-1 : ℝ) ^ p * cosDiffIntegrand p q α β x := by
  simp only [cosDiffIntegrand]
  rw [← neg_sub (Real.cos (α * x)) (Real.cos (β * x)), neg_pow, mul_div_assoc]

lemma cosDiffIntegrand_comp_mul (p q : ℕ) (α β c x : ℝ) (hc : c ≠ 0) :
    cosDiffIntegrand p q (α * c) (β * c) x = c ^ q * cosDiffIntegrand p q α β (c * x) := by
  simp only [cosDiffIntegrand, mul_pow, mul_assoc]
  field_simp

lemma sinDiffIntegrand_swap (p q : ℕ) (α β x : ℝ) :
    sinDiffIntegrand p q β α x = (-1 : ℝ) ^ p * sinDiffIntegrand p q α β x := by
  simp only [sinDiffIntegrand]
  rw [← neg_sub (Real.sin (α * x)) (Real.sin (β * x)), neg_pow, mul_div_assoc]

lemma sinDiffIntegrand_neg (p q : ℕ) (α β x : ℝ) :
    sinDiffIntegrand p q (-α) (-β) x = (-1 : ℝ) ^ p * sinDiffIntegrand p q α β x := by
  simp only [sinDiffIntegrand, neg_mul, Real.sin_neg]
  rw [show -Real.sin (α * x) - -Real.sin (β * x) = -(Real.sin (α * x) - Real.sin (β * x)) by ring,
    neg_pow, mul_div_assoc]

lemma sinDiffIntegrand_comp_mul (p q : ℕ) (α β c x : ℝ) (hc : c ≠ 0) :
    sinDiffIntegrand p q (α * c) (β * c) x = c ^ q * sinDiffIntegrand p q α β (c * x) := by
  simp only [sinDiffIntegrand, mul_pow, mul_assoc]
  field_simp

lemma cosDiffConverges_iff_div_abs {p q : ℕ} {α β : ℝ} (hβ : β ≠ 0) :
    CosDiffConverges p q α β ↔ CosDiffConverges p q (|α / β|) 1 := by
  have hβpos : 0 < |β| := abs_pos.2 hβ
  have heq : cosDiffIntegrand p q α β =
      fun x ↦ |β| ^ q * cosDiffIntegrand p q (|α / β|) 1 (|β| * x) := by
    ext x
    have h1 := cosDiffIntegrand_comp_mul p q (|α / β|) 1 |β| x hβpos.ne'
    have hdiv : |α / β| * |β| = |α| := by
      rw [← abs_mul, div_mul_cancel₀ _ hβ]
    rw [hdiv, one_mul] at h1
    rw [← cosDiffIntegrand_abs p q α β x, h1]
  constructor
  · rintro ⟨I, h⟩
    refine ⟨|β| ^ (1 - (q : ℤ)) * I, ?_⟩
    have h1 : HasImproperIntegralIoi
        (fun x ↦ |β| ^ q * cosDiffIntegrand p q (|α / β|) 1 (|β| * x)) I := by
      simpa only [← heq] using h
    have h2 : HasImproperIntegralIoi
        (fun x ↦ cosDiffIntegrand p q (|α / β|) 1 (|β| * x)) ((|β| ^ q)⁻¹ * I) := by
      refine (h1.const_mul (|β| ^ q)⁻¹).congr fun x _ ↦ ?_
      have hpow_ne : |β| ^ q ≠ 0 := pow_ne_zero q hβpos.ne'
      field_simp
    have h3 := h2.comp_mul_pos (inv_pos.2 hβpos)
    have h4 : (fun x ↦ cosDiffIntegrand p q (|α / β|) 1 (|β| * (|β|⁻¹ * x))) =
        cosDiffIntegrand p q (|α / β|) 1 := by
      ext x; rw [← mul_assoc, mul_inv_cancel₀ hβpos.ne', one_mul]
    rw [h4, inv_inv] at h3
    convert h3 using 1
    rw [zpow_sub₀ hβpos.ne', zpow_one, zpow_natCast]
    ring
  · rintro ⟨I, h⟩
    refine ⟨|β| ^ q * (|β|⁻¹ * I), ?_⟩
    have h1 := (h.comp_mul_pos hβpos).const_mul (|β| ^ q)
    simpa only [← heq] using h1

lemma sinDiffConverges_iff_div {p q : ℕ} {α β : ℝ} (hβ : β ≠ 0) :
    SinDiffConverges p q α β ↔ SinDiffConverges p q (α / β) 1 := by
  have hβpos : 0 < |β| := abs_pos.2 hβ
  let sgnPow : ℝ := if 0 < β then 1 else (-1 : ℝ) ^ p
  have hsgn_ne : sgnPow ≠ 0 := by
    dsimp [sgnPow]
    split_ifs <;> simp
  have heq : sinDiffIntegrand p q α β =
      fun x ↦ sgnPow * |β| ^ q * sinDiffIntegrand p q (α / β) 1 (|β| * x) := by
    ext x
    dsimp [sgnPow]
    rcases lt_or_gt_of_ne hβ with hβneg | hβpos'
    · rw [ite_eq_right_iff.2 fun h ↦ absurd hβneg (not_lt.2 h.le), abs_of_neg hβneg]
      have h1 := sinDiffIntegrand_comp_mul p q (α / β) 1 (-β) x (neg_ne_zero.2 hβ)
      have hdiv : α / β * -β = -α := by field_simp
      rw [hdiv, one_mul, sinDiffIntegrand_neg] at h1
      calc sinDiffIntegrand p q α β x
        _ = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ p * sinDiffIntegrand p q α β x) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        _ = (-1 : ℝ) ^ p * ((-β) ^ q * sinDiffIntegrand p q (α / β) 1 (-β * x)) := by
            rw [h1]
        _ = (-1 : ℝ) ^ p * (-β) ^ q * sinDiffIntegrand p q (α / β) 1 (-β * x) := by
            ring
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hβpos' h, abs_of_pos hβpos', one_mul]
      have h1 := sinDiffIntegrand_comp_mul p q (α / β) 1 β x hβ
      rw [div_mul_cancel₀ _ hβ, one_mul] at h1
      exact h1
  constructor
  · rintro ⟨I, h⟩
    refine ⟨|β| * (sgnPow * |β| ^ q)⁻¹ * I, ?_⟩
    have h1 : HasImproperIntegralIoi
        (fun x ↦ sgnPow * |β| ^ q * sinDiffIntegrand p q (α / β) 1 (|β| * x)) I := by
      simpa only [← heq] using h
    have h2 : HasImproperIntegralIoi
        (fun x ↦ sinDiffIntegrand p q (α / β) 1 (|β| * x)) ((sgnPow * |β| ^ q)⁻¹ * I) := by
      refine (h1.const_mul (sgnPow * |β| ^ q)⁻¹).congr fun x _ ↦ ?_
      have hpow_ne : |β| ^ q ≠ 0 := pow_ne_zero q hβpos.ne'
      field_simp
    have h3 := h2.comp_mul_pos (inv_pos.2 hβpos)
    have h4 : (fun x ↦ sinDiffIntegrand p q (α / β) 1 (|β| * (|β|⁻¹ * x))) =
        sinDiffIntegrand p q (α / β) 1 := by
      ext x; rw [← mul_assoc, mul_inv_cancel₀ hβpos.ne', one_mul]
    rw [h4, inv_inv] at h3
    convert h3 using 1
    ring
  · rintro ⟨I, h⟩
    refine ⟨sgnPow * |β| ^ q * (|β|⁻¹ * I), ?_⟩
    have h1 := (h.comp_mul_pos hβpos).const_mul (sgnPow * |β| ^ q)
    simpa only [← heq] using h1

/-! ### Lemma 2.1 (`basic1`): Basic Frullani and Dirichlet improper integrals -/

private lemma integral_inv_sq_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ x in u..v, (x ^ 2)⁻¹ = u⁻¹ - v⁻¹ := by
  have hsub : uIcc u v ⊆ Ioi 0 := by simp [uIcc, Icc_subset_Ioi_iff, hu, hv]
  have hd : ∀ x ∈ uIcc u v, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    convert (hasDerivAt_inv (ne_of_gt (hsub hx))).neg using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume u v := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (ne_of_gt (hsub hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma tendsto_integral_inv_mul_cos_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun r : ℝ ↦ ∫ x in (a * r)..(b * r), x⁻¹ * Real.cos x) atTop (𝓝 0) := by
  have hm : 0 < min a b := lt_min ha hb
  have hibp : ∀ᶠ r : ℝ in atTop,
      ∫ x in (a * r)..(b * r), x⁻¹ * Real.cos x =
        ((b * r)⁻¹ * Real.sin (b * r) - (a * r)⁻¹ * Real.sin (a * r)) -
          ∫ x in (a * r)..(b * r), -(x ^ 2)⁻¹ * Real.sin x := by
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hr ↦ zero_lt_one.trans_le hr⟩] with r hr
    have har : 0 < a * r := mul_pos ha hr
    have hbr : 0 < b * r := mul_pos hb hr
    have hsub : uIcc (a * r) (b * r) ⊆ Ioi 0 := by
      simp [uIcc, Icc_subset_Ioi_iff, har, hbr]
    have hu : ∀ x ∈ uIcc (a * r) (b * r), HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x :=
      fun x hx ↦ hasDerivAt_inv (ne_of_gt (hsub hx))
    have hv : ∀ x ∈ uIcc (a * r) (b * r), HasDerivAt Real.sin (Real.cos x) x :=
      fun x _ ↦ Real.hasDerivAt_sin x
    have hu_int : IntervalIntegrable (fun x : ℝ ↦ -(x ^ 2)⁻¹) volume (a * r) (b * r) := by
      apply ContinuousOn.intervalIntegrable
      exact ((continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (ne_of_gt (hsub hx))).neg
    have hv_int : IntervalIntegrable Real.cos volume (a * r) (b * r) :=
      Real.continuous_cos.intervalIntegrable _ _
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
  have hbd1 : Tendsto (fun r : ℝ ↦ (b * r)⁻¹ * Real.sin (b * r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hb Filter.tendsto_id))
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hr ↦ zero_lt_one.trans_le hr⟩] with r hr
    have hbr : 0 < b * r := mul_pos hb hr
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hbr]
    calc (b * r)⁻¹ * |Real.sin (b * r)|
      _ ≤ (b * r)⁻¹ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = (b * r)⁻¹ := mul_one _
  have hbd2 : Tendsto (fun r : ℝ ↦ (a * r)⁻¹ * Real.sin (a * r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id))
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hr ↦ zero_lt_one.trans_le hr⟩] with r hr
    have har : 0 < a * r := mul_pos ha hr
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos har]
    calc (a * r)⁻¹ * |Real.sin (a * r)|
      _ ≤ (a * r)⁻¹ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = (a * r)⁻¹ := mul_one _
  have hbd3 : Tendsto (fun r : ℝ ↦ ∫ x in (a * r)..(b * r), -(x ^ 2)⁻¹ * Real.sin x)
      atTop (𝓝 0) := by
    have hlim_m : Tendsto (fun r : ℝ ↦ (min a b * r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hm Filter.tendsto_id)
    refine squeeze_zero_norm' ?_ hlim_m
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hr ↦ zero_lt_one.trans_le hr⟩] with r hr
    have har : 0 < a * r := mul_pos ha hr
    have hbr : 0 < b * r := mul_pos hb hr
    have hsub : uIcc (a * r) (b * r) ⊆ Ioi 0 := by
      simp [uIcc, Icc_subset_Ioi_iff, har, hbr]
    calc ‖∫ x in (a * r)..(b * r), -(x ^ 2)⁻¹ * Real.sin x‖
      _ ≤ |∫ x in (a * r)..(b * r), (x ^ 2)⁻¹| := by
          refine intervalIntegral.norm_integral_le_abs_of_norm_le
            ((ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ ?_) ?_
          · rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.2 (sq_nonneg x))]
            exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg x)) (Real.abs_sin_le_one x)
          · apply ContinuousOn.intervalIntegrable
            exact (continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (ne_of_gt (hsub hx))
      _ = |(a * r)⁻¹ - (b * r)⁻¹| := by rw [integral_inv_sq_eq har hbr]
      _ ≤ (min a b * r)⁻¹ := by
          rcases le_total a b with hab | hab
          · have hle : (b * r)⁻¹ ≤ (a * r)⁻¹ :=
              inv_anti₀ har (mul_le_mul_of_nonneg_right hab hr.le)
            rw [abs_of_nonneg (sub_nonneg.2 hle), min_eq_left hab]
            linarith [inv_nonneg.2 hbr.le]
          · have hle : (a * r)⁻¹ ≤ (b * r)⁻¹ :=
              inv_anti₀ hbr (mul_le_mul_of_nonneg_right hab hr.le)
            rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub, min_eq_right hab]
            linarith [inv_nonneg.2 har.le]
  rw [tendsto_congr' hibp, show (0 : ℝ) = (0 - 0) - 0 by norm_num]
  exact (hbd1.sub hbd2).sub hbd3

/-- **Lemma 2.1 (`basic1`), Part 1**: For `α, β ≠ 0`,
`∫_0^∞ (cos (α x) - cos (β x)) / x dx = log |β / α|`. -/
theorem hasImproperIntegralIoi_cos_sub_cos_div {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    HasImproperIntegralIoi (fun x ↦ (Real.cos (α * x) - Real.cos (β * x)) / x)
      (Real.log |β / α|) := by
  have ha : 0 < |α| := abs_pos.2 hα
  have hb : 0 < |β| := abs_pos.2 hβ
  have hf_loc : LocallyIntegrableOn Real.cos (Ioi (0 : ℝ)) :=
    Real.continuous_cos.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hL : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← Real.cos_zero]
    exact (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 := Frullani.tendsto_integral_inv_smul_nhdsWithin hf_loc ha hb hL
  simp only [smul_eq_mul, mul_one] at h0
  have htop := tendsto_integral_inv_mul_cos_atTop ha hb
  let u : ℝ → ℝ := fun x ↦ x⁻¹ * Real.cos x
  have hint : ∀ {p q : ℝ}, 0 < p → 0 < q → IntervalIntegrable u volume p q :=
    fun hp hq ↦ Frullani.intervalIntegrable_inv_smul hf_loc hp hq
  have hsplit : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, (Real.cos (α * x) - Real.cos (β * x)) / x) =ᶠ[
      𝓝[>] (0 : ℝ) ×ˢ atTop]
      fun p ↦ (∫ x in (|α| * p.1)..(|β| * p.1), u x) -
        ∫ x in (|α| * p.2)..(|β| * p.2), u x := by
    filter_upwards [prod_mem_prod (eventually_nhdsWithin_of_forall fun _ hx ↦ hx)
      (eventually_atTop.2 ⟨1, fun _ hx ↦ zero_lt_one.trans_le hx⟩)] with p hp
    have hcos_eq : ∀ x : ℝ, (Real.cos (α * x) - Real.cos (β * x)) / x =
        x⁻¹ • Real.cos (|α| * x) - x⁻¹ • Real.cos (|β| * x) := by
      intro x
      rw [smul_eq_mul, smul_eq_mul]
      have hc1 : Real.cos (|α| * x) = Real.cos (α * x) := by
        rcases le_total 0 α with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, neg_mul]
      have hc2 : Real.cos (|β| * x) = Real.cos (β * x) := by
        rcases le_total 0 β with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h, neg_mul]
      rw [hc1, hc2]; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ hcos_eq x,
      intervalIntegral.integral_sub
        (Frullani.intervalIntegrable_inv_smul_comp_mul hf_loc hp.1 hp.2 ha)
        (Frullani.intervalIntegrable_inv_smul_comp_mul hf_loc hp.1 hp.2 hb),
      Frullani.integral_comp_mul_inv_smul ha.ne',
      Frullani.integral_comp_mul_inv_smul hb.ne']
    exact intervalIntegral.integral_interval_sub_interval_comm
      (hint (mul_pos ha hp.1) (mul_pos ha hp.2))
      (hint (mul_pos hb hp.1) (mul_pos hb hp.2))
      (hint (mul_pos ha hp.1) (mul_pos hb hp.1))
  rw [HasImproperIntegralIoi, tendsto_congr' hsplit, abs_div,
    show Real.log (|β| / |α|) = Real.log (|β| / |α|) - 0 from (sub_zero _).symm]
  exact (h0.comp tendsto_fst).sub (htop.comp tendsto_snd)

/-- **Lemma 2.1 (`basic1`), Part 2 (positive frequency)**: For `γ > 0`,
`∫_0^∞ sin (γ x) / x dx = π / 2`. -/
theorem hasImproperIntegralIoi_sin_div_of_pos {γ : ℝ} (hγ : 0 < γ) :
    HasImproperIntegralIoi (fun x ↦ Real.sin (γ * x) / x) (Real.pi / 2) := by
  have hloc : LocallyIntegrableOn (fun x ↦ Real.sin (γ * x) / x) (Ioi (0 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    fun_prop (disch := intro x hx; exact ne_of_gt hx)
  have hint0 : IntegrableOn (fun x ↦ Real.sin (γ * x) / x) (Ioc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun x ↦ γ * Real.sinc (γ * x)) (Icc (0 : ℝ) 1) := by fun_prop
    refine hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.congr_fun ?_ measurableSet_Ioc
    intro x hx
    dsimp only
    rw [Real.sinc_of_ne_zero (mul_ne_zero hγ.ne' (ne_of_gt hx.1))]
    field_simp
  rw [hasImproperIntegralIoi_iff_tendsto_atTop hloc hint0]
  exact TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hγ

/-- **Lemma 2.1 (`basic1`), Part 2**: For every `γ : ℝ`,
`∫_0^∞ sin (γ x) / x dx = (π / 2) * Real.sign γ`. -/
theorem hasImproperIntegralIoi_sin_div (γ : ℝ) :
    HasImproperIntegralIoi (fun x ↦ Real.sin (γ * x) / x) (Real.pi / 2 * Real.sign γ) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · rw [Real.sign_of_neg hγ, mul_neg_one]
    have hpos := hasImproperIntegralIoi_sin_div_of_pos (neg_pos.2 hγ)
    refine hpos.neg.congr fun x _ ↦ ?_
    simp [neg_mul, neg_div]
  · simpa using hasImproperIntegralIoi_zero
  · rw [Real.sign_of_pos hγ, mul_one]
    exact hasImproperIntegralIoi_sin_div_of_pos hγ

/-! ### Lemma 2.2 (`l4`): Repeated integration by parts at `x = 0` -/

private lemma bound_of_zero_order {g : ℝ → ℝ} {d : ℕ}
    (hsmooth : ContDiff ℝ (d + 1 : ℕ) g) (hzero : ∀ m ≤ d, iteratedDeriv m g 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ M * x ^ (d + 1) := by
  have hcd : ContDiffOn ℝ (d + 1) g (Icc (0 : ℝ) 1) := hsmooth.contDiffOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hsmooth.continuous_iteratedDeriv (d + 1) le_rfl).continuousOn)
  refine ⟨max C 0 / (d.factorial : ℝ), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.1.le
  have hrem := taylor_mean_remainder_bound (a := 0) (b := x) (x := x)
    (n := d) (C := max C 0)
    (hcd.mono (Icc_subset_Icc_right hx.2))
    (right_mem_Icc.2 hx0)
    (fun y hy ↦ ?_)
  · have hpoly : taylorWithinEval g d (Icc 0 x) 0 x = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m ≤ d := Finset.mem_range_succ_iff.1 hm
      have hiter : iteratedDerivWithin m g (Icc 0 x) 0 = iteratedDeriv m g 0 :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx.1)
          ((hsmooth.of_le (Nat.cast_le.2 (Nat.le_succ_of_le hm_le))).contDiffAt)
          (left_mem_Icc.2 hx0)
      rw [hiter, hzero m hm_le, smul_zero]
    rw [hpoly, sub_zero, Real.norm_eq_abs, sub_zero] at hrem
    calc |g x|
      _ ≤ max C 0 * x ^ (d + 1) / (d.factorial : ℝ) := hrem
      _ = max C 0 / (d.factorial : ℝ) * x ^ (d + 1) := by ring
  · have hiter_y : iteratedDerivWithin (d + 1) g (Icc 0 x) y = iteratedDeriv (d + 1) g y :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx.1)
        (hsmooth.contDiffAt) hy
    rw [hiter_y, Real.norm_eq_abs]
    exact (hC y ⟨hy.1, hy.2.trans hx.2⟩).trans (le_max_left C 0)

private lemma hasImproperIntegralIoi_div_pow_aux :
    ∀ (d : ℕ) (g : ℝ → ℝ) (I : ℝ),
      (∀ m ≤ d + 1, Differentiable ℝ (iteratedDeriv m g)) →
      (∀ m ≤ d, iteratedDeriv m g 0 = 0) →
      (∀ m < d, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv m g x| ≤ C) →
      HasImproperIntegralIoi (fun x ↦ iteratedDeriv d g x / x) I →
      HasImproperIntegralIoi (fun x ↦ g x / x ^ (d + 1)) (I / (d.factorial : ℝ))
  | 0, g, I, _, _, _, hint => by
    simpa using hint
  | d + 1, g, I, hdiff, hzero, hbound, hint => by
    obtain ⟨C₀, hC₀⟩ := hbound 0 (Nat.zero_lt_succ d)
    simp only [iteratedDeriv_zero] at hC₀
    have hsmooth : ContDiff ℝ (d + 1 + 1 : ℕ) g := by
      simpa [Nat.cast_add, Nat.cast_one] using
        contDiff_of_differentiable_iteratedDeriv (n := d + 1 + 1)
          fun m hm ↦ hdiff m (Nat.cast_le.1 hm)
    obtain ⟨M, hM_nonneg, hM⟩ := bound_of_zero_order hsmooth hzero
    have hdiff' : ∀ m ≤ d + 1, Differentiable ℝ (iteratedDeriv m (deriv g)) := by
      intro m hm
      rw [← iteratedDeriv_succ']
      exact hdiff (m + 1) (Nat.succ_le_succ hm)
    have hzero' : ∀ m ≤ d, iteratedDeriv m (deriv g) 0 = 0 := by
      intro m hm
      rw [← iteratedDeriv_succ']
      exact hzero (m + 1) (Nat.succ_le_succ hm)
    have hbound' : ∀ m < d, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv m (deriv g) x| ≤ C := by
      intro m hm
      obtain ⟨C, hC⟩ := hbound (m + 1) (Nat.succ_lt_succ hm)
      refine ⟨C, fun x ↦ ?_⟩
      rw [← iteratedDeriv_succ']
      exact hC x
    have hint' : HasImproperIntegralIoi (fun x ↦ iteratedDeriv d (deriv g) x / x) I := by
      refine hint.congr fun x _ ↦ ?_
      rw [← iteratedDeriv_succ']
    have ih := hasImproperIntegralIoi_div_pow_aux d (deriv g) I hdiff' hzero' hbound' hint'
    have hbd_top : Tendsto (fun R : ℝ ↦ -(g R / ((d + 1 : ℝ) * R ^ (d + 1)))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun R : ℝ ↦ |C₀| / ((d + 1 : ℝ) * R ^ (d + 1))) atTop (𝓝 0) := by
        have hpow : Tendsto (fun R : ℝ ↦ R ^ (d + 1)) atTop atTop :=
          tendsto_pow_atTop (Nat.succ_ne_zero d)
        have hmul : Tendsto (fun R : ℝ ↦ (d + 1 : ℝ) * R ^ (d + 1)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) hpow
        simpa using tendsto_const_nhds.div_atTop hmul
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_atTop.2 ⟨1, fun _ hr ↦ zero_lt_one.trans_le hr⟩] with R hR
      rw [Real.norm_eq_abs, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < (d + 1 : ℝ) * R ^ (d + 1))]
      exact div_le_div_of_nonneg_right ((hC₀ R).trans (le_abs_self C₀)) (by positivity)
    have hbd_zero : Tendsto (fun ε : ℝ ↦ g ε / ((d + 1 : ℝ) * ε ^ (d + 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim : Tendsto (fun ε : ℝ ↦ M / (d + 1 : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := M / (d + 1 : ℝ))).mul hid
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε₀ hε₁
      have hεpos : 0 < ε := hε₀
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < (d + 1 : ℝ) * ε ^ (d + 1))]
      have hpow_eq : ε ^ (d + 2) = ε ^ (d + 1) * ε := by ring
      calc |g ε| / ((d + 1 : ℝ) * ε ^ (d + 1))
        _ ≤ (M * ε ^ (d + 2)) / ((d + 1 : ℝ) * ε ^ (d + 1)) :=
            div_le_div_of_nonneg_right (hM ε ⟨hε₀, hε₁.le⟩) (by positivity)
        _ = M / (d + 1 : ℝ) * ε := by
            rw [hpow_eq]
            have hne : ε ^ (d + 1) ≠ 0 := pow_ne_zero _ hεpos.ne'
            field_simp
    have hibp : (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, g x / x ^ (d + 2)) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ atTop]
        fun p ↦ (-(g p.2 / ((d + 1 : ℝ) * p.2 ^ (d + 1))) +
          g p.1 / ((d + 1 : ℝ) * p.1 ^ (d + 1))) +
          (d + 1 : ℝ)⁻¹ * ∫ x in p.1..p.2, deriv g x / x ^ (d + 1) := by
      filter_upwards [eventually_uIcc_subset_Ioi] with p hsub
      have hu : ∀ x ∈ uIcc p.1 p.2, HasDerivAt g (deriv g x) x := by
        intro x _
        have hd0 := hdiff 0 (Nat.zero_le (d + 1 + 1)) x
        rw [iteratedDeriv_zero] at hd0
        exact hd0.hasDerivAt
      have hv : ∀ x ∈ uIcc p.1 p.2,
          HasDerivAt (fun t : ℝ ↦ -((d + 1 : ℝ) * t ^ (d + 1))⁻¹) ((x ^ (d + 2))⁻¹) x := by
        intro x hx
        have hxpos : 0 < x := hsub hx
        have hpow : HasDerivAt (fun t : ℝ ↦ (d + 1 : ℝ) * t ^ (d + 1))
            ((d + 1 : ℝ) * ((d + 1 : ℝ) * x ^ d)) x := by
          simpa [Nat.cast_add, Nat.cast_one] using
            (hasDerivAt_pow (d + 1) x).const_mul (d + 1 : ℝ)
        have hinv := (hpow.inv (by positivity : (d + 1 : ℝ) * x ^ (d + 1) ≠ 0)).neg
        convert hinv using 1
        have hne : x ≠ 0 := hxpos.ne'
        field_simp
        ring
      have hu_int : IntervalIntegrable (deriv g) volume p.1 p.2 :=
        ((hdiff 1 (Nat.le_add_left 1 (d + 1))).continuous.congr
          fun x ↦ congrFun iteratedDeriv_one x).intervalIntegrable _ _
      have hv_int : IntervalIntegrable (fun x : ℝ ↦ (x ^ (d + 2))⁻¹) volume p.1 p.2 := by
        apply ContinuousOn.intervalIntegrable
        exact (continuousOn_pow (d + 2)).inv₀ fun x hx ↦ pow_ne_zero (d + 2) (ne_of_gt (hsub hx))
      have heq1 : ∫ x in p.1..p.2, g x / x ^ (d + 2) =
          ∫ x in p.1..p.2, g x * (x ^ (d + 2))⁻¹ := by
        refine intervalIntegral.integral_congr fun x _ ↦ div_eq_mul_inv _ _
      rw [heq1, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int]
      have heq2 : ∫ x in p.1..p.2, deriv g x * -((d + 1 : ℝ) * x ^ (d + 1))⁻¹ =
          -((d + 1 : ℝ)⁻¹ * ∫ x in p.1..p.2, deriv g x / x ^ (d + 1)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [mul_inv, div_eq_mul_inv]
        ring
      rw [heq2]
      ring
    have hlim_fact : (I / ((d + 1).factorial : ℝ)) =
        (0 + 0) + (d + 1 : ℝ)⁻¹ * (I / (d.factorial : ℝ)) := by
      rw [zero_add, zero_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have ih_mul : Tendsto (fun p : ℝ × ℝ ↦ (d + 1 : ℝ)⁻¹ * ∫ x in p.1..p.2, deriv g x / x ^ (d + 1))
        (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((d + 1 : ℝ)⁻¹ * (I / (d.factorial : ℝ)))) :=
      Filter.Tendsto.const_mul (d + 1 : ℝ)⁻¹ ih
    rw [HasImproperIntegralIoi, tendsto_congr' hibp, hlim_fact]
    exact ((hbd_top.comp tendsto_snd).add (hbd_zero.comp tendsto_fst)).add ih_mul

/-- **Lemma 2.2 (`l4`)**: If `f : ℝ → ℝ` is smooth with a zero of order `k` at `x = 0`,
`1 ≤ l ≤ k`, `f^{(m)}` is bounded on `ℝ` for `m + 2 ≤ l`, and `∫_0^∞ f^{(l-1)}(x) / x dx = I`,
then `∫_0^∞ f(x) / x^l dx = I / (l - 1)!`. -/
theorem hasImproperIntegralIoi_div_pow_eq_iteratedDeriv {f : ℝ → ℝ} {k l : ℕ} {I : ℝ}
    (hl₁ : 1 ≤ l) (hlk : l ≤ k)
    (hsmooth : ContDiff ℝ ⊤ f)
    (hzero : ∀ m < k, iteratedDeriv m f 0 = 0)
    (hbound : ∀ m : ℕ, m + 2 ≤ l → ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv m f x| ≤ C)
    (hint : HasImproperIntegralIoi (fun x ↦ iteratedDeriv (l - 1) f x / x) I) :
    HasImproperIntegralIoi (fun x ↦ f x / x ^ l) (I / ((l - 1).factorial : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hl₁)
  simp only [Nat.succ_sub_one] at hint ⊢
  have hdiff : ∀ m ≤ d + 1, Differentiable ℝ (iteratedDeriv m f) :=
    fun m _ ↦ hsmooth.differentiable_iteratedDeriv m (by simp)
  have hzero' : ∀ m ≤ d, iteratedDeriv m f 0 = 0 :=
    fun m hm ↦ hzero m (lt_of_le_of_lt hm hlk)
  have hbound' : ∀ m < d, ∃ C : ℝ, ∀ x : ℝ, |iteratedDeriv m f x| ≤ C := by
    intro m hm
    have hm' : m + 2 ≤ d + 1 := by omega
    exact hbound m hm'
  exact hasImproperIntegralIoi_div_pow_aux d f I hdiff hzero' hbound' hint

end Papers.arxiv_2605_26153

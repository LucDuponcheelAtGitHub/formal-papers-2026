module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2604_00226.CorruptedCalculus
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.CorruptedOptimality

/-!
# Counterexample to Joint Fréchet Differentiability Under Separate Partial Differentiability

This module constructs an explicit `L²` counterexample showing that Assumption 4.4 of Antil,
Bustos, Carney, and Venegas (`arXiv:2604.00226v2`)
does not imply joint Fréchet differentiability of the auxiliary functional `Φ̂_ε^δ`
(`smoothedCorruptedAuxObj`) on the product space `Z × ℝ × L^q(Ξ) × L^{q'}(Ξ; Ξ)`.

## Main declarations

* `not_differentiableAt_smoothedCorruptedAuxObj_of_differentiabilityAssump` (in
  `Papers.«arxiv-2604.00226»`): explicit counterexample on `(ℝ, Measure.dirac 0)` with
  `q = q' = p = 2`, `s ξ z = (ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)`,
  `g u = √(1 + (u + 1) ^ 2) - √2`, `f₀ z = z ^ 2`, `H (t, tb) = ‖t‖ ^ 2 + ‖tb‖ ^ 2`, and
  `ζ = chenMangasarianKernel` satisfying all standing assumptions and `DifferentiabilityAssump`,
  while `smoothedCorruptedAuxObj` fails to be jointly Fréchet differentiable at `(0, 0, 0, 0)`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 4.4 and Lemma 4.1:
  `not_differentiableAt_smoothedCorruptedAuxObj_of_differentiabilityAssump`
  (in `Papers.«arxiv-2604.00226»`).

## Source notes

* In `arXiv:2604.00226v2`, Lemma 4.1 states that
  `\wh\Phi_\veps^\delta` is Fréchet differentiable on `Z × ℝ × T × 𝐓` under
  Assumption 4.4. However, items (4)–(5) of Assumption 4.4
  assume only separate partial Fréchet differentiability of `s` with respect to the perturbation
  variable `ψ` (for fixed `z ∈ Z_ad`) and with respect to `z` (for fixed `ψ`), which guarantees
  existence of the four partial Fréchet derivatives (`CorruptedCalculus.hasFDerivAt_auxObj_*`)
  and suffices for the coordinate-wise first-order optimality conditions (`CorruptedOptimality`),
  but does not ensure joint Fréchet differentiability on the product space. The counterexample
  `not_differentiableAt_smoothedCorruptedAuxObj_of_differentiabilityAssump` demonstrates this
  distinction on `(ℝ, Measure.dirac 0)` with `s(ξ, z) = ξ z² / (ξ² + z²)`, where the partial
  derivatives at `(0, 0, 0, 0)` along the `z` and `tb` axes vanish while the directional
  derivative along the diagonal ray `(r, 0, 0, r • 1)` is strictly positive.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

section SeparateDifferentiabilityCounterexample

private lemma memLp_dirac_two (f : ℝ → ℝ) : MemLp f 2 (Measure.dirac (0 : ℝ)) := by
  refine (memLp_const (f 0)).ae_eq ?_
  rw [Filter.EventuallyEq, ae_dirac_eq]
  simp

private lemma stateLp_dirac_eq (f : ℝ → ℝ) :
    stateLp (Measure.dirac (0 : ℝ)) 2 f = Lp.constL 2 (Measure.dirac (0 : ℝ)) ℝ (f 0) := by
  refine Lp.ext ?_
  have h1 := stateLp_ae_eq (memLp_dirac_two f)
  have h2 := Lp.coeFn_const 2 (Measure.dirac (0 : ℝ)) (f 0)
  rw [Filter.EventuallyEq, ae_dirac_eq] at h1 h2 ⊢
  exact h1.trans h2.symm

private lemma qoiLp_dirac_eq (g : ℝ → ℝ) (u : Lp ℝ 2 (Measure.dirac (0 : ℝ))) :
    qoiLp (Measure.dirac (0 : ℝ)) (p := 2) 2 g u =
      Lp.constL 2 (Measure.dirac (0 : ℝ)) ℝ (g (u 0)) := by
  refine Lp.ext ?_
  have h1 := qoiLp_ae_eq (memLp_dirac_two (fun ξ ↦ g (u ξ)))
  have h2 := Lp.coeFn_const 2 (Measure.dirac (0 : ℝ)) (g (u 0))
  rw [Filter.EventuallyEq, ae_dirac_eq] at h1 h2 ⊢
  exact h1.trans h2.symm

private lemma isWeakSeqLowerSemicontinuous_coe_of_continuous_real {h : ℝ → ℝ} (hh : Continuous h) :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (h x : EReal)) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro u v hv
  have hv' : Tendsto v atTop (𝓝 u) := tendsto_toWeakSpace_real_iff.mp hv
  have hlim : Tendsto (fun n ↦ (h (v n) : EReal)) atTop (𝓝 (h u : EReal)) :=
    ((EReal.continuous_coe_iff.mpr continuous_id).tendsto (h u)).comp ((hh.tendsto u).comp hv')
  rw [hlim.liminf_eq]

private lemma smoothingDeriv_chenMangasarian_zero_pos :
    0 < smoothingDeriv chenMangasarianKernel 1 0 := by
  have hζ := smoothingKernelAssump_chenMangasarian
  rw [smoothingDeriv_eq_integral_Iic zero_lt_one, zero_div]
  let c : ℝ := 1 / (1 + Real.exp 1) ^ 2
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hlo : ∀ u ∈ Icc (-1 : ℝ) 0, c ≤ chenMangasarianKernel u := fun u hu ↦ by
    rw [chenMangasarianKernel_def]
    have hneg_nn : 0 ≤ -u := neg_nonneg.mpr hu.2
    have hneg_le : -u ≤ 1 := by linarith [hu.1]
    have hexp_ge : 1 ≤ Real.exp (-u) := Real.one_le_exp hneg_nn
    have hexp_le : Real.exp (-u) ≤ Real.exp 1 := Real.exp_le_exp.mpr hneg_le
    have hden_pos : 0 < (1 + Real.exp (-u)) ^ 2 := by positivity
    have hden_le : (1 + Real.exp (-u)) ^ 2 ≤ (1 + Real.exp 1) ^ 2 := by
      have h1 : 0 ≤ 1 + Real.exp (-u) := by positivity
      exact pow_le_pow_left₀ h1 (by linarith) 2
    calc
      c = 1 / (1 + Real.exp 1) ^ 2 := rfl
      _ ≤ 1 / (1 + Real.exp (-u)) ^ 2 := one_div_le_one_div_of_le hden_pos hden_le
      _ ≤ Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 :=
        div_le_div_of_nonneg_right hexp_ge hden_pos.le
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Icc (-1 : ℝ) 0) := by
    have hfin : (volume.restrict (Icc (-1 : ℝ) 0)) univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact measure_Icc_lt_top
    have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 0)) := ⟨hfin⟩
    exact integrable_const c
  have h1 : (∫ _ in Icc (-1 : ℝ) 0, c) ≤ ∫ u in Icc (-1 : ℝ) 0, chenMangasarianKernel u :=
    setIntegral_mono_on hint_c hζ.integrable.integrableOn measurableSet_Icc hlo
  have h2 : (∫ u in Icc (-1 : ℝ) 0, chenMangasarianKernel u) ≤
      ∫ u in Iic (0 : ℝ), chenMangasarianKernel u :=
    setIntegral_mono_set hζ.integrable.integrableOn (Eventually.of_forall hζ.nonneg)
      (Eventually.of_forall (fun _ hu ↦ hu.2))
  have hc_int : (∫ _ in Icc (-1 : ℝ) 0, c) = c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_neg_eq_add, zero_add,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  linarith

private lemma abs_counterexampleQoi_le (u : ℝ) :
    |Real.sqrt (1 + (u + 1) ^ 2) - Real.sqrt 2| ≤ |u| := by
  let a : ℝ := Real.sqrt (1 + (u + 1) ^ 2)
  let b : ℝ := Real.sqrt 2
  have ha_ge : |u + 1| ≤ a := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u + 1)])
  have hb_ge : (1 : ℝ) ≤ b := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ b := Real.sqrt_le_sqrt (by norm_num)
  have hab_pos : 0 < a + b := by
    have h0 : 0 ≤ |u + 1| := abs_nonneg _
    linarith
  have hprod : (a - b) * (a + b) = u * (u + 2) := by
    have ha_sq : a ^ 2 = 1 + (u + 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have habs_prod : |a - b| * (a + b) = |u| * |u + 2| := by
    rw [← abs_of_pos hab_pos, ← abs_mul, hprod, abs_mul]
  have hu2_le : |u + 2| ≤ a + b := by
    calc
      |u + 2| = |(u + 1) + 1| := by ring_nf
      _ ≤ |u + 1| + |1| := abs_add_le (u + 1) 1
      _ = |u + 1| + 1 := by rw [abs_one]
      _ ≤ a + b := by linarith
  have hmul : |a - b| * (a + b) ≤ |u| * (a + b) := by
    rw [habs_prod]
    exact mul_le_mul_of_nonneg_left hu2_le (abs_nonneg u)
  exact le_of_mul_le_mul_right hmul hab_pos

private lemma hasDerivAt_counterexampleQoi (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + (x + 1) ^ 2) - Real.sqrt 2)
      ((u + 1) / Real.sqrt (1 + (u + 1) ^ 2)) u := by
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 + (x + 1) ^ 2) (2 * (u + 1)) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 u := (hasDerivAt_id u).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 2) (2 * (u + 1) ^ (2 - 1) * 1) u := h1.pow 2
    convert h2.const_add (1 : ℝ) using 1
    ring
  have hne : 1 + (u + 1) ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + (x + 1) ^ 2))
      (1 / (2 * Real.sqrt (1 + (u + 1) ^ 2)) * (2 * (u + 1))) u :=
    (Real.hasDerivAt_sqrt hne).comp u hinner
  convert hsqrt.sub_const (Real.sqrt 2) using 1
  have hsq_ne : Real.sqrt (1 + (u + 1) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq_ne]

private lemma abs_counterexampleState_le (ξ z : ℝ) :
    |(ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)| ≤ |ξ| := by
  by_cases hden : ξ ^ 2 + z ^ 2 = 0
  · rw [hden, div_zero, abs_zero]
    exact abs_nonneg ξ
  · have hden_pos : 0 < ξ ^ 2 + z ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hle : z ^ 2 ≤ ξ ^ 2 + z ^ 2 := le_add_of_nonneg_left (sq_nonneg ξ)
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg ξ)

private lemma continuous_counterexampleState :
    Continuous (fun p : ℝ × ℝ ↦ (p.1 * p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = (0, 0)
  · subst hp
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    rw [dist_eq_norm] at hq ⊢
    change ‖q - 0‖ < ε at hq
    rw [sub_zero] at hq
    simp only [sub_zero, zero_mul, zero_pow two_ne_zero, add_zero, div_zero, Real.norm_eq_abs]
    have hq1 : |q.1| < ε := by
      have h1 : ‖q.1‖ ≤ ‖q‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
      rw [Real.norm_eq_abs] at h1
      exact h1.trans_lt hq
    exact (abs_counterexampleState_le q.1 q.2).trans_lt hq1
  · have hden_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
      intro h0
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp (Prod.ext h1 h2)
    exact ((continuous_fst.mul (continuous_snd.pow 2)).continuousAt).div
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt) hden_ne

private lemma differentiable_counterexampleState_fst (z : ℝ) :
    Differentiable ℝ (fun ξ : ℝ ↦ (ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)) := by
  by_cases hz : z = 0
  · subst hz
    have hfun : (fun ξ : ℝ ↦ (ξ * (0 : ℝ) ^ 2) / (ξ ^ 2 + (0 : ℝ) ^ 2)) = fun _ ↦ 0 := by
      ext ξ; simp
    rw [hfun]
    exact differentiable_const 0
  · refine (differentiable_id.mul_const (z ^ 2)).div ((differentiable_pow 2).add_const (z ^ 2))
      fun ξ ↦ ?_
    have hz_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    linarith [sq_nonneg ξ]

private lemma differentiable_counterexampleState_snd (ξ : ℝ) :
    Differentiable ℝ (fun z : ℝ ↦ (ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hfun : (fun z : ℝ ↦ ((0 : ℝ) * z ^ 2) / ((0 : ℝ) ^ 2 + z ^ 2)) = fun _ ↦ 0 := by
      ext z; simp
    rw [hfun]
    exact differentiable_const 0
  · refine ((differentiable_pow 2).const_mul ξ).div ((differentiable_pow 2).const_add (ξ ^ 2))
      fun z ↦ ?_
    have hξ_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
    linarith [sq_nonneg z]

private lemma penaltyAssump_norm_sq_prod {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    PenaltyAssump (fun p : X × Y ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  have hsq_le : ∀ p : X × Y, ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := fun p ↦ by
    rw [Prod.norm_def]
    rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [sq_nonneg ‖p.2‖]
    · rw [h]; linarith [sq_nonneg ‖p.1‖]
  refine
    { nonneg := fun p ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      map_zero := by simp
      weakLsc := by
        rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
        intro p u hu
        obtain ⟨hu1, hu2⟩ := tendsto_toWeakSpace_prod_iff.mp hu
        have h1 := (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
          (penaltyAssump_norm_sq (X := X)).weakLsc) hu1
        have h2 := (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
          (penaltyAssump_norm_sq (X := Y)).weakLsc) hu2
        have hadd : ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 : ℝ) : EReal) ≤
            liminf (fun n ↦ ((‖(u n).1‖ ^ 2 : ℝ) : EReal)) atTop +
              liminf (fun n ↦ ((‖(u n).2‖ ^ 2 : ℝ) : EReal)) atTop := by
          rw [EReal.coe_add]
          exact add_le_add h1 h2
        exact hadd.trans (EReal.le_liminf_add.trans_eq (by
          simp only [EReal.coe_add, Pi.add_def]))
      coercive := TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one (p := 2) (by norm_num)
        (β := 0) fun p ↦ EReal.coe_le_coe_iff.mpr (by
          rw [one_mul, sub_zero, Real.rpow_two]
          exact hsq_le p)
      tendsto_zero_of_tendsto_zero := fun u hu ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hsq : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ hsq_le (u n)) hu
        have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt }

private lemma hasDerivAt_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
  simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v

/-- **Counterexample to joint Fréchet differentiability under separate partial differentiability**:
on the Dirac probability space `(ℝ, Measure.dirac 0)` with `q = q' = p = 2`, `S_set = Z_ad = V =
univ`, `ζ = chenMangasarianKernel`, `δ = 1`, `κ = 2`, `θ = 1`, `ρ_ε = 1`, `η_ε = 0`, `f₀ z = z ^ 2`,
`g u = √(1 + (u + 1) ^ 2) - √2`, `s ξ z = (ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)`, and
`H (t, tb) = ‖t‖ ^ 2 + ‖tb‖ ^ 2`, all standing assumptions (measure change, smoothing kernel,
admissible set, coercivity, lower bound on `g`, solution map continuity, objective assumptions,
linear growth, penalty assumptions, perturbation membership, and `DifferentiabilityAssump`) hold
simultaneously, yet `smoothedCorruptedAuxObj` is not jointly Fréchet differentiable at
`(0, 0, 0, 0)` on `ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ`. -/
theorem not_differentiableAt_smoothedCorruptedAuxObj_of_differentiabilityAssump : (
    let μ : Measure ℝ := Measure.dirac 0
    let S_set : Set ℝ := univ
    let Z_ad : Set ℝ := univ
    let V : Set ℝ := univ
    let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    let ρ_ε : Lp ℝ 2 μ := oneLp
    let η_ε : Lp ℝ 2 μ := 0
    let f₀ : ℝ → ℝ := fun z ↦ z ^ 2
    let f₀_ereal : ℝ → EReal := fun z ↦ (f₀ z : EReal)
    let g : ℝ → ℝ := fun u ↦ Real.sqrt (1 + (u + 1) ^ 2) - Real.sqrt 2
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ (ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)
    let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
    IsProbabilityMeasure μ ∧
      MeasureChangeAssump μ μ ∧
      MeasurableSet S_set ∧
      μ S_set < ⊤ ∧
      SmoothingKernelAssump chenMangasarianKernel ∧
      IsClosed Z_ad ∧ Convex ℝ Z_ad ∧ Z_ad.Nonempty ∧
      TauCeti.IsNormCoercive f₀_ereal ∧
      TauCeti.IsNormCoerciveOn f₀_ereal Z_ad ∧
      (∃ c : ℝ, ∀ u : ℝ, c ≤ g u) ∧
      SolutionMapAssump s ∧
      ObjectiveAssump f₀_ereal (fun u ↦ (g u : EReal)) ∧
      GrowthAssump g s ∧
      PenaltyAssump H ∧
      ρ_ε ∈ probDensitySubSet μ 2 S_set ∧
      ρ_ε ∈ probDensityLpSubSet μ 2 S_set ∧
      η_ε ∈ corruptionMapSubSet μ 2 S_set ∧
      DifferentiabilityAssump μ 2 2 2 H f₀ g s η_ε Z_ad V ∧
      (0 : ℝ) ∈ Z_ad ∧
      ¬ DifferentiableAt ℝ
        (fun x : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦
          smoothedCorruptedAuxObj μ 2 2 S_set chenMangasarianKernel 1 2 1 f₀ g s ρ_ε η_ε H
            x.1 x.2.1 x.2.2.1 x.2.2.2)
        (0, 0, 0, 0)) := by
  dsimp only
  let μ : Measure ℝ := Measure.dirac 0
  let S_set : Set ℝ := univ
  let Z_ad : Set ℝ := univ
  let V : Set ℝ := univ
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let ρ_ε : Lp ℝ 2 μ := oneLp
  let η_ε : Lp ℝ 2 μ := 0
  let f₀ : ℝ → ℝ := fun z ↦ z ^ 2
  let f₀_ereal : ℝ → EReal := fun z ↦ (f₀ z : EReal)
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (1 + (u + 1) ^ 2) - Real.sqrt 2
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ (ξ * z ^ 2) / (ξ ^ 2 + z ^ 2)
  let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  have hζ := smoothingKernelAssump_chenMangasarian
  have honeLp_ae : (oneLp : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1 :=
    MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have honeLp_zero : (oneLp : ℝ → ℝ) 0 = 1 := by
    have h := honeLp_ae
    rw [Filter.EventuallyEq, ae_dirac_eq] at h
    exact h
  have hnorm_dirac : ∀ f : Lp ℝ 2 μ, ‖f‖ = |f 0| := fun f ↦ by
    rw [Lp.norm_def, eLpNorm_dirac (f : ℝ → ℝ) 0 two_ne_zero, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have honeLp_norm : ‖oneLp‖ = 1 := by
    rw [hnorm_dirac, honeLp_zero, abs_one]
  have hsmul_zero : ∀ (c : ℝ) (a : Lp ℝ 2 μ), ((c • a : Lp ℝ 2 μ) : ℝ → ℝ) 0 = c * a 0 :=
    fun c a ↦ by
      have h := Lp.coeFn_smul c a
      rw [Filter.EventuallyEq, ae_dirac_eq] at h
      exact h
  have hzero_zero : ((0 : Lp ℝ 2 μ) : ℝ → ℝ) 0 = 0 := by
    have h := Lp.coeFn_zero ℝ 2 μ
    rw [Filter.EventuallyEq, ae_dirac_eq] at h
    exact h
  have hadd_zero : ∀ a b : Lp ℝ 2 μ, ((a + b : Lp ℝ 2 μ) : ℝ → ℝ) 0 = a 0 + b 0 := fun a b ↦ by
    have h := Lp.coeFn_add a b
    rw [Filter.EventuallyEq, ae_dirac_eq] at h
    exact h
  let evalZeroCLM : Lp ℝ 2 μ →L[ℝ] ℝ :=
    Set.setIntegralLp (𝕜 := ℝ) (p := 2) univ (measure_lt_top μ univ)
  have hevalZero : ∀ u : Lp ℝ 2 μ, evalZeroCLM u = u 0 := fun u ↦ by
    simp [evalZeroCLM, μ]
  have hμ : MeasureChangeAssump μ μ := ⟨inferInstance, Measure.AbsolutelyContinuous.rfl⟩
  have hSfin : μ S_set < ⊤ := by simp [μ, S_set]
  have hf₀_coerc : TauCeti.IsNormCoercive f₀_ereal :=
    TauCeti.isNormCoercive_of_rpow_norm_le zero_lt_one (p := 2) (by norm_num) (β := 0) fun z ↦
      EReal.coe_le_coe_iff.mpr (by
        rw [one_mul, sub_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs])
  have hg_bdd : ∃ c : ℝ, ∀ u : ℝ, c ≤ g u := ⟨1 - Real.sqrt 2, fun u ↦ by
    dsimp [g]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (u + 1) ^ 2) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (u + 1) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (u + 1)])
    linarith⟩
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun z ↦
        (continuous_counterexampleState.comp (continuous_id.prodMk continuous_const)).measurable
      weak_tendsto := fun hξ hz ↦ by
        have hz' := tendsto_toWeakSpace_real_iff.mp hz
        have hpair := hξ.prodMk_nhds hz'
        exact tendsto_toWeakSpace_real_iff.mpr
          ((continuous_counterexampleState.continuousAt.tendsto).comp hpair) }
  have hdiff_g_real : Differentiable ℝ g := fun u ↦
    (hasDerivAt_counterexampleQoi u).differentiableAt
  have hfg : ObjectiveAssump f₀_ereal (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      weakLsc_f₀ := isWeakSeqLowerSemicontinuous_coe_of_continuous_real (continuous_pow 2)
      weakLsc_g := isWeakSeqLowerSemicontinuous_coe_of_continuous_real hdiff_g_real.continuous }
  have hgrowth : GrowthAssump g s :=
    ⟨fun _ ↦ 1, fun _ _ ↦ zero_le_one, fun ξ z ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (abs_counterexampleQoi_le (s ξ z)).trans (abs_counterexampleState_le ξ z)⟩
  have hH : PenaltyAssump H := penaltyAssump_norm_sq_prod
  have hρ_sub : ρ_ε ∈ probDensitySubSet μ 2 S_set := by
    rw [mem_probDensitySubSet_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [honeLp_ae] with ξ hξ
      rw [Pi.zero_apply, hξ]
      exact zero_le_one
    · exact (memLp_const (1 : ℝ)).ae_eq honeLp_ae.symm
    · simp [S_set, Filter.EventuallyEq]
    · exact integrableOn_univ.mpr ((integrable_const (1 : ℝ)).congr honeLp_ae.symm)
    · rw [setIntegral_univ, integral_dirac, honeLp_zero]
  have hρ_lp : ρ_ε ∈ probDensityLpSubSet μ 2 S_set :=
    probDensitySubSet_subset_probDensityLpSubSet hρ_sub
  have hη_sub : η_ε ∈ corruptionMapSubSet μ 2 S_set := by
    rw [mem_corruptionMapSubSet_iff]
    simp [S_set, Filter.EventuallyEq]
  have hdiff_assump : DifferentiabilityAssump μ 2 2 2 H f₀ g s η_ε Z_ad V :=
    { diff_H := differentiable_norm_sq_prod_lp μ
      memLp_s := fun _ {_} _ ↦ memLp_dirac_two _
      open_V := isOpen_univ
      subset_V := Subset.rfl
      diffOn_f₀ := (differentiable_pow 2).differentiableOn
      diff_s_tb := fun tb {z} _ ↦ by
        have hfun : (fun tb' : Lp ℝ 2 μ ↦ stateLp μ 2 (fun ξ ↦ s ((η_ε + tb') ξ) z)) =
            fun tb' ↦ Lp.constL 2 μ ℝ (s (evalZeroCLM tb') z) := by
          funext tb'
          rw [stateLp_dirac_eq, zero_add, hevalZero]
        rw [hfun]
        exact ((Lp.constL 2 μ ℝ).differentiable.comp
          ((differentiable_counterexampleState_fst z).comp evalZeroCLM.differentiable)) tb
      diff_s_z := fun tb {z} _ ↦ by
        have hfun : (fun z' : ℝ ↦ stateLp μ 2 (fun ξ ↦ s ((η_ε + tb) ξ) z')) =
            fun z' ↦ Lp.constL 2 μ ℝ (s ((η_ε + tb) 0) z') := by
          funext z'
          exact stateLp_dirac_eq (fun ξ ↦ s ((η_ε + tb) ξ) z')
        rw [hfun]
        exact ((Lp.constL 2 μ ℝ).differentiable.comp
          (differentiable_counterexampleState_snd ((η_ε + tb) 0))) z
      memLp_g := fun _ ↦ memLp_dirac_two _
      diff_g := by
        have hfun : qoiLp μ (p := 2) 2 g = fun u ↦ Lp.constL 2 μ ℝ (g (evalZeroCLM u)) := by
          funext u
          rw [qoiLp_dirac_eq, hevalZero]
        rw [hfun]
        exact (Lp.constL 2 μ ℝ).differentiable.comp (hdiff_g_real.comp evalZeroCLM.differentiable) }
  have hnot_diff : ¬ DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦
        smoothedCorruptedAuxObj μ 2 2 S_set chenMangasarianKernel 1 2 1 f₀ g s ρ_ε η_ε H
          x.1 x.2.1 x.2.2.1 x.2.2.2)
      (0, 0, 0, 0) := by
    let F : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun x ↦
      smoothedCorruptedAuxObj μ 2 2 S_set chenMangasarianKernel 1 2 1 f₀ g s ρ_ε η_ε H
        x.1 x.2.1 x.2.2.1 x.2.2.2
    have hF_eval : ∀ (z γ : ℝ) (t tb : Lp ℝ 2 μ),
        F (z, γ, t, tb) =
          z ^ 2 + γ +
            2 * (smoothPosPart chenMangasarianKernel 1 (g (s (tb 0) z) - γ) * (1 + t 0)) +
            (‖t‖ ^ 2 + ‖tb‖ ^ 2) := fun z γ t tb ↦ by
      dsimp only [F]
      rw [smoothedCorruptedAuxObj_def, setIntegral_univ, integral_dirac, zero_add,
        hadd_zero oneLp t, honeLp_zero, one_mul]
    have hg0 : g 0 = 0 := by
      dsimp [g]
      norm_num
    let vz : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ := (1, 0, 0, 0)
    let vtb : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ := (0, 0, 0, oneLp)
    let vdiag : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ := (1, 0, 0, oneLp)
    have hF_z : ∀ r : ℝ,
        F (r • vz) = r ^ 2 + 2 * smoothPosPart chenMangasarianKernel 1 0 := fun r ↦ by
      change F (r * 1, r * 0, r • (0 : Lp ℝ 2 μ), r • (0 : Lp ℝ 2 μ)) = _
      rw [mul_one, mul_zero, smul_zero, hF_eval, hzero_zero, norm_zero, zero_pow two_ne_zero]
      have hs0 : s 0 r = 0 := by dsimp [s]; simp
      rw [hs0, hg0, sub_zero]
      ring
    have hF_tb : ∀ r : ℝ,
        F (r • vtb) = 2 * smoothPosPart chenMangasarianKernel 1 0 + r ^ 2 := fun r ↦ by
      change F (r * 0, r * 0, r • (0 : Lp ℝ 2 μ), r • oneLp) = _
      rw [mul_zero, smul_zero, hF_eval, hzero_zero, norm_zero, zero_pow two_ne_zero, norm_smul,
        honeLp_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have hs0 : s ((r • oneLp : Lp ℝ 2 μ) 0) 0 = 0 := by dsimp [s]; simp
      rw [hs0, hg0, sub_zero]
      ring
    have hF_diag : ∀ r : ℝ,
        F (r • vdiag) =
          r ^ 2 + 2 * smoothPosPart chenMangasarianKernel 1 (g (r / 2)) + r ^ 2 := fun r ↦ by
      change F (r * 1, r * 0, r • (0 : Lp ℝ 2 μ), r • oneLp) = _
      rw [mul_one, mul_zero, smul_zero, hF_eval, hzero_zero, norm_zero, zero_pow two_ne_zero,
        norm_smul, honeLp_norm, mul_one, Real.norm_eq_abs, sq_abs, hsmul_zero, honeLp_zero,
        mul_one]
      have hs_diag : s r r = r / 2 := by
        dsimp [s]
        by_cases hr : r = 0
        · subst hr; simp
        · have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
          field_simp [hr2]
          ring
      rw [hs_diag, sub_zero]
      ring
    intro hdiff
    obtain ⟨L, hL⟩ := hdiff
    have hL0 : HasFDerivAt F L (0 : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ) := hL
    have hray : ∀ v : ℝ × ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ,
        HasDerivAt (fun r : ℝ ↦ F (r • v)) (L v) 0 := fun v ↦ by
      have hLv : HasFDerivAt F L ((0 : ℝ) • v) := by simpa only [zero_smul] using hL0
      exact hLv.comp_hasDerivAt (0 : ℝ) (hasDerivAt_smul_zero v)
    have hd_z1 : HasDerivAt (fun r : ℝ ↦ F (r • vz)) (L vz) 0 := hray vz
    have hd_z2 : HasDerivAt (fun r : ℝ ↦ F (r • vz)) 0 0 := by
      simp_rw [hF_z]
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
      simpa using hsq.add_const (2 * smoothPosPart chenMangasarianKernel 1 0)
    have hLz : L vz = 0 := hd_z1.unique hd_z2
    have hd_tb1 : HasDerivAt (fun r : ℝ ↦ F (r • vtb)) (L vtb) 0 := hray vtb
    have hd_tb2 : HasDerivAt (fun r : ℝ ↦ F (r • vtb)) 0 0 := by
      simp_rw [hF_tb]
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
      simpa using hsq.const_add (2 * smoothPosPart chenMangasarianKernel 1 0)
    have hLtb : L vtb = 0 := hd_tb1.unique hd_tb2
    have hd_diag1 : HasDerivAt (fun r : ℝ ↦ F (r • vdiag)) (L vdiag) 0 := hray vdiag
    have hLdiag : L vdiag = 0 := by
      have hsum : vdiag = vz + vtb := by
        dsimp [vdiag, vz, vtb]
        simp
      rw [hsum, map_add, hLz, hLtb, add_zero]
    have hd_diag2 : HasDerivAt (fun r : ℝ ↦ F (r • vdiag))
        (smoothingDeriv chenMangasarianKernel 1 0 / Real.sqrt 2) 0 := by
      simp_rw [hF_diag]
      have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2 : ℝ) 0 :=
        (hasDerivAt_id (0 : ℝ)).div_const 2
      have hdg0 : HasDerivAt g (1 / Real.sqrt 2) 0 := by
        convert hasDerivAt_counterexampleQoi 0 using 1
        norm_num
      have hdg0' : HasDerivAt g (1 / Real.sqrt 2) ((0 : ℝ) / 2) := by
        simpa only [zero_div] using hdg0
      have hdg_half : HasDerivAt (fun r : ℝ ↦ g (r / 2)) ((1 / Real.sqrt 2) * (1 / 2)) 0 := by
        simpa only [Function.comp_def] using hdg0'.comp (0 : ℝ) hhalf
      have hsm0 : HasDerivAt (smoothPosPart chenMangasarianKernel 1)
          (smoothingDeriv chenMangasarianKernel 1 0) (g ((0 : ℝ) / 2)) := by
        simpa only [zero_div, hg0] using hasDerivAt_smoothPosPart hζ zero_lt_one 0
      have hsm_comp : HasDerivAt (fun r : ℝ ↦ smoothPosPart chenMangasarianKernel 1 (g (r / 2)))
          (smoothingDeriv chenMangasarianKernel 1 0 * ((1 / Real.sqrt 2) * (1 / 2))) 0 := by
        simpa only [Function.comp_def] using hsm0.comp (0 : ℝ) hdg_half
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have htot := (hsq.add (hsm_comp.const_mul 2)).add hsq
      convert htot using 1
      ring
    have heq_zero : smoothingDeriv chenMangasarianKernel 1 0 / Real.sqrt 2 = 0 :=
      (hd_diag2.unique hd_diag1).trans hLdiag
    have hpos : 0 < smoothingDeriv chenMangasarianKernel 1 0 / Real.sqrt 2 :=
      div_pos smoothingDeriv_chenMangasarian_zero_pos (Real.sqrt_pos.mpr (by norm_num))
    exact hpos.ne' heq_zero
  exact ⟨inferInstance, hμ, MeasurableSet.univ, hSfin, hζ, isClosed_univ, convex_univ,
    univ_nonempty, hf₀_coerc, hf₀_coerc.isNormCoerciveOn Z_ad, hg_bdd, hs, hfg, hgrowth, hH,
    hρ_sub, hρ_lp, hη_sub, hdiff_assump, mem_univ 0, hnot_diff⟩

end SeparateDifferentiabilityCounterexample

end Papers.arxiv_2604_00226

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A multiplicity theorem for
   a class of nonlocal elliptic equations involving even nonlinearities", arXiv:2607.17969,
   https://arxiv.org/abs/2607.17969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Analysis.Variational.Ekeland
public import Papers.arxiv_2607_17969.Nemytskii

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Differentiability of `J` and `\Phi`, Weak Solutions, and Palais--Smale Condition

This module establishes continuous Fréchet differentiability (`C^1`) and sequential weak
continuity of the Nemytskii potential and Euler--Lagrange energy functionals `J` and `\Phi`,
identifies weak solutions of `(P)` with critical points of `\Phi`, and proves Zeidler's
Palais--Smale compactness condition for `\Psi(u) = \frac{1}{2}\|u\|^2 - J(u)` in
Biagio Ricceri, *"A multiplicity theorem for a class of nonlocal elliptic equations involving
even nonlinearities"* (`arXiv:2607.17969`).

## Main declarations

* `hasFDerivAt_nemytskiiPotential`, `contDiff_nemytskiiPotential`,
  `tendsto_nemytskiiPotential_of_weaklyConvergent`, `bddAbove_nemytskiiPotential_closedBall`:
  continuous Fréchet differentiability (`C^1`), sequential weak continuity, and boundedness on
  balls for the Nemytskii potential `u \mapsto \int_\Omega F(x, u(x))\,dx`.
* `hasFDerivAt_energyJ`, `contDiff_energyJ`, `tendsto_energyJ_of_weaklyConvergent`,
  `tendsto_fderiv_energyJ_of_weaklyConvergent`, `hasFDerivAt_energyPhi`, `contDiff_energyPhi`,
  `isWeakSolution_iff_fderiv_energyPhi_eq_zero`: `C^1` regularity, sequential weak continuity of
  `J` and `DJ`, and equivalence between weak solutions of `(P)` and critical points of `\Phi`.
* `isWeakSeqLowerSemicontinuous_half_norm_sq_sub`, `isPalaisSmale_half_norm_sq_sub`: sequential
  weak lower semicontinuity and Zeidler's Palais--Smale compactness criterion for
  `\Psi(u) = \frac{1}{2}\|u\|^2 - J(u)`.

## Source correspondence

* `even.tex` lines 48–55: regularity (`C^1`) and sequential weak continuity of `J`, and
  identification of weak solutions of `(P)` with critical points of `\Phi`.
* `even.tex` line 179: sequential weak lower semicontinuity and Palais--Smale condition for
  `P(\cdot, \lambda) - \varphi(\cdot)` via Zeidler, *Nonlinear Functional Analysis and its
  Applications*, Vol. III, Example 38.25.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17969

open MeasureTheory TopologicalSpace Filter
open scoped InnerProductSpace ENNReal NNReal Topology BoundedContinuousFunction

section EnergyPS

variable {n : ℕ} [NeZero n] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
variable [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]

private lemma continuous_nemytskiiDeriv
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f) :
    Continuous (nemytskiiDeriv (Omega := Omega) hf) := by
  refine continuous_iff_seqContinuous.mpr fun uSeq u hu ↦ ?_
  exact tendsto_nemytskiiDeriv_of_weaklyConvergent hf
    (((toWeakSpaceCLM ℝ (DirichletH10 Omega)).continuous.tendsto u).comp hu)

private lemma hasDerivAt_line_nemytskiiPotential
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u v : DirichletH10 Omega) :
    HasDerivAt (fun t : ℝ ↦ nemytskiiPotential f (u + t • v)) (nemytskiiDeriv hf u v) 0 := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  have hdiff_eq : ∀ t : ℝ,
      nemytskiiPotential f (u + t • v) - nemytskiiPotential f u =
        ∫ s in (0 : ℝ)..t, nemytskiiDeriv hf (u + s • v) v := by
    intro t
    have hftc_ae : ∀ᵐ x ∂μ,
        primitive f x (DirichletH10.valLp (u + t • v) x) -
          primitive f x (DirichletH10.valLp u x) =
        ∫ s in (0 : ℝ)..t, f x (DirichletH10.valLp u x + s * DirichletH10.valLp v x) *
          DirichletH10.valLp v x := by
      have hae_cont : ∀ᵐ x ∂μ, Continuous (f x) :=
        ((isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn).2
      have hae_utv : ∀ᵐ x ∂μ,
          DirichletH10.valLp (u + t • v) x =
            DirichletH10.valLp u x + t * DirichletH10.valLp v x :=
        valLp_add_smul_ae u t v
      filter_upwards [hae_cont, hae_utv] with x hcont hx_utv
      rw [hx_utv]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt
            (fun r : ℝ ↦ primitive f x (DirichletH10.valLp u x + r * DirichletH10.valLp v x))
            (f x (DirichletH10.valLp u x + s * DirichletH10.valLp v x) *
              DirichletH10.valLp v x) s := by
        intro s _
        have hlin : HasDerivAt (fun r : ℝ ↦ DirichletH10.valLp u x + r * DirichletH10.valLp v x)
            (DirichletH10.valLp v x) s := by
          simpa using ((hasDerivAt_id s).mul_const (DirichletH10.valLp v x)).const_add
            (DirichletH10.valLp u x)
        exact (hasDerivAt_primitive hcont _).comp s hlin
      have hint : IntervalIntegrable
          (fun r : ℝ ↦ f x (DirichletH10.valLp u x + r * DirichletH10.valLp v x) *
            DirichletH10.valLp v x) volume 0 t :=
        ((hcont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
          continuous_const).intervalIntegrable 0 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
    have hpot_sub : nemytskiiPotential f (u + t • v) - nemytskiiPotential f u =
        ∫ x in Omega,
          (primitive f x (DirichletH10.valLp (u + t • v) x) -
            primitive f x (DirichletH10.valLp u x)) := by
      rw [nemytskiiPotential_def, nemytskiiPotential_def,
        ← integral_sub (integrableOn_primitive_valLp hf (u + t • v))
          (integrableOn_primitive_valLp hf u)]
    rw [hpot_sub, integral_congr_ae hftc_ae]
    let ν : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) t)
    have hν_fin : IsFiniteMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
      f x (DirichletH10.valLp u x + s * DirichletH10.valLp v x) * DirichletH10.valLp v x
    have hG_meas : AEStronglyMeasurable (Function.uncurry G) (ν.prod μ) := by
      have hw_meas : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            DirichletH10.valLp u p.1 + p.2 * DirichletH10.valLp v p.1) (μ.prod ν) :=
        (Lp.aestronglyMeasurable (DirichletH10.valLp u)).comp_fst.add
          (measurable_snd.aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (DirichletH10.valLp v)).comp_fst)
      exact (Measure.measurePreserving_swap.aestronglyMeasurable_comp_iff
        MeasurableEquiv.prodComm.measurableEmbedding).mpr
        ((aestronglyMeasurable_prod_comp hf.isCaratheodoryOn hw_meas).mul
          (Lp.aestronglyMeasurable (DirichletH10.valLp v)).comp_fst)
    have hG_slice : ∀ s : ℝ, Integrable (G s) μ := fun s ↦
      (integrableOn_mul_valLp hf (u + s • v) v).congr
        ((valLp_add_smul_ae u s v).mono fun x hx ↦ by dsimp only [G]; rw [hx])
    have hdom_unif : ∃ domX : EuclideanSpace ℝ (Fin n) → ℝ,
        Integrable domX μ ∧ ∀ s ∈ Set.uIoc (0 : ℝ) t, ∀ᵐ x ∂μ, ‖G s x‖ ≤ domX x := by
      by_cases hn2 : 2 ≤ n
      · obtain ⟨_, q, C, hq0, hqn, _, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
        have hint_u := integrable_valLp_rpow_q1 hq0 hn2 hqn u
        have hint_v := integrable_valLp_rpow_q1 hq0 hn2 hqn v
        have hint_v1 : Integrable (fun x ↦ |DirichletH10.valLp v x|) μ :=
          ((Lp.memLp (DirichletH10.valLp v)).integrable one_le_two).norm
        let K_t : ℝ := (2 * max 1 |t|) ^ q
        have hKt_nn : 0 ≤ K_t := Real.rpow_nonneg (by positivity) _
        refine ⟨fun x ↦ C * |DirichletH10.valLp v x| +
            (C * K_t) * ((|DirichletH10.valLp u x| ^ (q + 1) + |DirichletH10.valLp v x| ^ (q + 1)) +
              (|DirichletH10.valLp v x| ^ (q + 1) + |DirichletH10.valLp v x| ^ (q + 1))),
          (hint_v1.const_mul C).add
            (((hint_u.add hint_v).add (hint_v.add hint_v)).const_mul (C * K_t)), ?_⟩
        intro s hs
        have hs_le : |s| ≤ max 1 |t| := by
          rw [Set.mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1.le]; exact h2.trans ((le_abs_self t).trans (le_max_right _ _))
          · rw [abs_of_nonpos h2]; linarith [neg_le_abs t, le_max_right (1 : ℝ) |t|]
        filter_upwards [hbound] with x hbx
        rw [Real.norm_eq_abs]; dsimp only [G]; rw [abs_mul]
        have harg_le : |DirichletH10.valLp u x + s * DirichletH10.valLp v x| ≤
            (2 * max 1 |t|) * max |DirichletH10.valLp u x| |DirichletH10.valLp v x| := by
          have h1 : |DirichletH10.valLp u x + s * DirichletH10.valLp v x| ≤
              |DirichletH10.valLp u x| + |s| * |DirichletH10.valLp v x| := by
            rw [← abs_mul]; exact abs_add_le _ _
          have h2 := mul_le_mul (le_max_left 1 |t|)
            (le_max_left |DirichletH10.valLp u x| |DirichletH10.valLp v x|)
            (abs_nonneg _) (by positivity : 0 ≤ max 1 |t|)
          have h3 := mul_le_mul hs_le
            (le_max_right |DirichletH10.valLp u x| |DirichletH10.valLp v x|)
            (abs_nonneg _) (by positivity : 0 ≤ max 1 |t|)
          linarith
        have harg_rpow : |DirichletH10.valLp u x + s * DirichletH10.valLp v x| ^ q ≤
            K_t * (|DirichletH10.valLp u x| ^ q + |DirichletH10.valLp v x| ^ q) := by
          refine (Real.rpow_le_rpow (abs_nonneg _) harg_le hq0.le).trans ?_
          dsimp [K_t]; rw [Real.mul_rpow (by positivity) (le_max_of_le_left (abs_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ hKt_nn
          rcases le_total |DirichletH10.valLp u x| |DirichletH10.valLp v x| with huv | huv
          · rw [max_eq_right huv]
            linarith [Real.rpow_nonneg (abs_nonneg (DirichletH10.valLp u x)) q]
          · rw [max_eq_left huv]
            linarith [Real.rpow_nonneg (abs_nonneg (DirichletH10.valLp v x)) q]
        have h1 : |f x (DirichletH10.valLp u x + s * DirichletH10.valLp v x)| *
            |DirichletH10.valLp v x| ≤
            (C * (1 + K_t * (|DirichletH10.valLp u x| ^ q + |DirichletH10.valLp v x| ^ q))) *
              |DirichletH10.valLp v x| := by
          refine mul_le_mul_of_nonneg_right ((hbx _).trans ?_) (abs_nonneg _)
          gcongr
        refine h1.trans ?_
        rw [show (C * (1 + K_t * (|DirichletH10.valLp u x| ^ q + |DirichletH10.valLp v x| ^ q))) *
            |DirichletH10.valLp v x| = C * |DirichletH10.valLp v x| +
            (C * K_t) * (|DirichletH10.valLp u x| ^ q * |DirichletH10.valLp v x| +
              |DirichletH10.valLp v x| ^ q * |DirichletH10.valLp v x|) by ring]
        gcongr
        · exact rpow_mul_le_young hq0 (abs_nonneg _) (abs_nonneg _)
        · exact rpow_mul_le_young hq0 (abs_nonneg _) (abs_nonneg _)
      · have hn_ne : n ≠ 0 := NeZero.ne n
        have hn1 : n = 1 := by omega
        subst hn1
        obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
        obtain ⟨C_inf, _, hmorrey⟩ := DirichletH10.morreySupBound (Omega := Omega)
        let r : ℝ := C_inf * (‖u‖ + |t| * ‖v‖) + 1
        obtain ⟨h, hh_int, hh_bound⟩ := hprof r (by positivity)
        refine ⟨fun x ↦ (C_inf * ‖v‖) * h x, hh_int.const_mul (C_inf * ‖v‖), fun s hs ↦ ?_⟩
        have hs_le : |s| ≤ |t| := by
          rw [Set.mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1.le]; exact h2.trans (le_abs_self t)
          · rw [abs_of_nonpos h2]; linarith [neg_le_abs t]
        filter_upwards [hmorrey u, hmorrey v, hh_bound] with x hux hvx hbx
        rw [Real.norm_eq_abs]; dsimp only [G]; rw [abs_mul, mul_comm (C_inf * ‖v‖)]
        have harg_le : |DirichletH10.valLp u x + s * DirichletH10.valLp v x| ≤ r := by
          have h1 : |DirichletH10.valLp u x + s * DirichletH10.valLp v x| ≤
              |DirichletH10.valLp u x| + |s| * |DirichletH10.valLp v x| := by
            rw [← abs_mul]; exact abs_add_le _ _
          have h2 : |s| * |DirichletH10.valLp v x| ≤ |t| * (C_inf * ‖v‖) :=
            mul_le_mul hs_le hvx (abs_nonneg _) (abs_nonneg _)
          dsimp [r]; linarith
        have hh_nn : 0 ≤ h x := (abs_nonneg _).trans (hbx 0 (by rw [abs_zero]; positivity))
        exact mul_le_mul (hbx _ harg_le) hvx (abs_nonneg _) hh_nn
    obtain ⟨domX, hdomX_int, hdomX_bound⟩ := hdom_unif
    have hG_int : Integrable (Function.uncurry G) (ν.prod μ) := by
      refine (MeasureTheory.integrable_prod_iff hG_meas).mpr
        ⟨Filter.Eventually.of_forall hG_slice, ?_⟩
      refine (integrable_const (∫ x in Omega, domX x)).mono' hG_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [Function.uncurry_apply_pair]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact integral_mono_ae (hG_slice s).norm hdomX_int (hdomX_bound s hs)
    rw [← MeasureTheory.intervalIntegral_integral_swap hG_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change ∫ y in Omega, G s y = nemytskiiDeriv hf (u + s • v) v
    rw [nemytskiiDeriv_apply]; dsimp only [G]
    exact integral_congr_ae ((valLp_add_smul_ae u s v).mono fun x hx ↦ by dsimp only; rw [hx])
  have hcont_line : Continuous (fun s : ℝ ↦ nemytskiiDeriv hf (u + s • v) v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (continuous_nemytskiiDeriv hf)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, nemytskiiDeriv hf (u + s • v) v)
      (nemytskiiDeriv hf (u + (0 : ℝ) • v) v) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hcont_line.intervalIntegrable 0 0)
      (hcont_line.stronglyMeasurableAtFilter _ _) hcont_line.continuousAt
  rw [zero_smul, add_zero] at hderiv0
  have hfun_eq : (fun t : ℝ ↦ nemytskiiPotential f (u + t • v)) =
      fun t : ℝ ↦ nemytskiiPotential f u + ∫ s in (0 : ℝ)..t, nemytskiiDeriv hf (u + s • v) v := by
    ext t; linarith [hdiff_eq t]
  rw [hfun_eq]; simpa using hderiv0.const_add (nemytskiiPotential f u)

/-- The Nemytskii potential `u \mapsto \int_\Omega F(x, u(x))\,dx` is Fréchet differentiable at
every `u \in H^1_0(\Omega)` with derivative `nemytskiiDeriv hf u` (`even.tex` line 53). -/
theorem hasFDerivAt_nemytskiiPotential
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u : DirichletH10 Omega) :
    HasFDerivAt (nemytskiiPotential f) (nemytskiiDeriv hf u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_nemytskiiDeriv hf).continuousAt (x := u)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : DirichletH10 Omega) hδ_pos] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  by_cases hv0 : v = 0
  · subst hv0; simp [map_zero]
  · let ψ : ℝ → ℝ := fun t ↦ nemytskiiPotential f (u + t • v) - t * nemytskiiDeriv hf u v
    have hψ_deriv : ∀ t : ℝ,
        HasDerivAt ψ ((nemytskiiDeriv hf (u + t • v) - nemytskiiDeriv hf u) v) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ nemytskiiPotential f (u + (t + s) • v))
          (nemytskiiDeriv hf (u + t • v) v) 0 :=
        (hasDerivAt_line_nemytskiiPotential hf (u + t • v) v).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp only [add_smul, add_assoc])
      have hsub_t : HasDerivAt (fun r : ℝ ↦ r + (-t)) 1 t := by
        simpa using (hasDerivAt_id t).add_const (-t)
      have h10 : HasDerivAt (fun s : ℝ ↦ nemytskiiPotential f (u + (t + s) • v))
          (nemytskiiDeriv hf (u + t • v) v) (t + (-t)) := by rwa [add_neg_cancel]
      have h1_comp : HasDerivAt (fun r : ℝ ↦ nemytskiiPotential f (u + (t + (r + (-t))) • v))
          (nemytskiiDeriv hf (u + t • v) v) t := by
        simpa only [Function.comp_def, mul_one] using h10.comp t hsub_t
      have h1' : HasDerivAt (fun r : ℝ ↦ nemytskiiPotential f (u + r • v))
          (nemytskiiDeriv hf (u + t • v) v) t :=
        h1_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by congr 2; abel)
      have h2 : HasDerivAt (fun r : ℝ ↦ r * nemytskiiDeriv hf u v) (nemytskiiDeriv hf u v) t := by
        simpa using (hasDerivAt_id t).mul_const (nemytskiiDeriv hf u v)
      exact (h1'.sub h2).congr_deriv (by simp [sub_apply])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t ↦ (nemytskiiDeriv hf (u + t • v) - nemytskiiDeriv hf u) v)
      zero_lt_one (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn
      fun t _ ↦ hψ_deriv t
    have hslope : (ψ 1 - ψ 0) / (1 - 0) =
        nemytskiiPotential f (u + v) - nemytskiiPotential f u - nemytskiiDeriv hf u v := by
      simp only [ψ, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, div_one,
        sub_right_comm]
    rw [hslope] at hξ_eq
    have hξ_dist : dist (u + ξ • v) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hξ_mem.1]
      exact (mul_le_mul_of_nonneg_right hξ_mem.2.le (norm_nonneg v)).trans_lt
        (by rwa [one_mul])
    have hop_lt : ‖nemytskiiDeriv hf (u + ξ • v) - nemytskiiDeriv hf u‖ < ε := by
      simpa only [dist_eq_norm] using hδ hξ_dist
    rw [Real.norm_eq_abs, ← Real.norm_eq_abs, ← hξ_eq]
    exact ((nemytskiiDeriv hf (u + ξ • v) - nemytskiiDeriv hf u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hop_lt.le (norm_nonneg v))

/-- The Nemytskii potential `u \mapsto \int_\Omega F(x, u(x))\,dx` is continuously Fréchet
differentiable (`C^1`) on `H^1_0(\Omega)` (`even.tex` line 53). -/
theorem contDiff_nemytskiiPotential
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f) :
    ContDiff ℝ 1 (nemytskiiPotential (Omega := Omega) f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_nemytskiiPotential hf u).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (nemytskiiPotential (Omega := Omega) f) = nemytskiiDeriv hf := by
    funext u; exact (hasFDerivAt_nemytskiiPotential hf u).fderiv
  rw [hfderiv_eq]; exact continuous_nemytskiiDeriv hf

/-- Sequential weak continuity of the Nemytskii potential `u \mapsto \int_\Omega F(x, u(x))\,dx`
for `f \in \mathcal{A}` (`even.tex` line 53). -/
theorem tendsto_nemytskiiPotential_of_weaklyConvergent
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    Tendsto (fun k ↦ nemytskiiPotential f (uSeq k)) atTop (𝓝 (nemytskiiPotential f u)) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  by_cases hn2 : 2 ≤ n
  · obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
    obtain ⟨_, hp_ne_top, hpq⟩ := subcritical_q_add_one hq0 hn2 hqn
    let p : ℝ≥0∞ := ENNReal.ofReal (q + 1)
    have hp_ne_zero : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hp_toReal : p.toReal = q + 1 := ENNReal.toReal_ofReal (by linarith)
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, G, hG_int, hval_lim, hval_dom⟩ :=
      subseq_valLp_tendsto_ae_dominated hp_toReal hp_ne_zero hp_ne_top hpq hw ns hns
    refine ⟨ms, ?_⟩
    let domFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 * C * (1 + |G x| ^ (q + 1))
    let term : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦
      primitive f x (DirichletH10.valLp (uSeq (ns (ms m))) x)
    have hterm_dom : ∀ m : ℕ, ∀ᵐ x ∂μ, ‖term m x‖ ≤ domFn x := fun m ↦ by
      filter_upwards [hbound, hval_dom m] with x hbx hGx
      rw [Real.norm_eq_abs]; refine (abs_primitive_le_of_rpow_bound hq0 hC hbx _).trans ?_
      dsimp [domFn]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.rpow_le_rpow (abs_nonneg _)
          (hGx.trans (le_abs_self _)) (by linarith)) 1) (by positivity)
    have hterm_pt : ∀ᵐ x ∂μ,
        Tendsto (fun m ↦ term m x) atTop (𝓝 (primitive f x (DirichletH10.valLp u x))) := by
      filter_upwards [((isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn).2, hval_lim]
        with x hcont hlim
      exact ((continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_primitive hcont t).continuousAt).tendsto _).comp hlim
    simpa only [nemytskiiPotential_def, term] using
      tendsto_integral_of_dominated_convergence domFn
        (fun _ ↦ aestronglyMeasurable_primitive_comp hf.isCaratheodoryOn
          (Lp.aestronglyMeasurable _))
        (((integrable_const (1 : ℝ)).add hG_int).const_mul (2 * C)) hterm_dom hterm_pt
  · have hn_ne : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
    obtain ⟨M, _, hseq_bdd, _, hval_lim⟩ := morrey1D_weaklyConvergent_bound_and_ae_tendsto hw
    let r : ℝ := M + 1
    obtain ⟨h, hh_int, hh_bound⟩ := hprof r (by positivity)
    let term : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun k x ↦
      primitive f x (DirichletH10.valLp (uSeq k) x)
    have hterm_dom : ∀ k : ℕ, ∀ᵐ x ∂μ, ‖term k x‖ ≤ r * h x := fun k ↦ by
      filter_upwards [hseq_bdd k, hh_bound] with x hxk hbx
      rw [Real.norm_eq_abs]
      exact abs_primitive_le_of_local_bound (by positivity) hbx (hxk.trans (by dsimp [r]; linarith))
    have hterm_pt : ∀ᵐ x ∂μ,
        Tendsto (fun k ↦ term k x) atTop (𝓝 (primitive f x (DirichletH10.valLp u x))) := by
      filter_upwards [((isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn).2, hval_lim]
        with x hcont hlim
      exact ((continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_primitive hcont t).continuousAt).tendsto _).comp hlim
    simpa only [nemytskiiPotential_def, term] using
      tendsto_integral_of_dominated_convergence (fun x ↦ r * h x)
        (fun _ ↦ aestronglyMeasurable_primitive_comp hf.isCaratheodoryOn
          (Lp.aestronglyMeasurable _))
        (hh_int.const_mul r) hterm_dom hterm_pt

/-- For `f \in \mathcal{A}`, the Nemytskii potential `u \mapsto \int_\Omega F(x, u(x))\,dx` is
bounded above on every closed ball in `H^1_0(\Omega)`. -/
theorem bddAbove_nemytskiiPotential_closedBall
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f) (r : ℝ) :
    BddAbove ((nemytskiiPotential (Omega := Omega) f) '' Metric.closedBall 0 r) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  by_cases hn2 : 2 ≤ n
  · obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
    obtain ⟨_, hp_ne_top, hpq⟩ := subcritical_q_add_one hq0 hn2 hqn
    let p : ℝ≥0∞ := ENNReal.ofReal (q + 1)
    let T := DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq
    have hp_ne_zero : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hp_toReal : p.toReal = q + 1 := ENNReal.toReal_ofReal (by linarith)
    let R₀ : ℝ := max r 0
    refine ⟨2 * C * ((volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal +
      (‖T‖ * R₀) ^ (q + 1)), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hu_le : ‖u‖ ≤ R₀ := hu.trans (le_max_left _ _)
    have hint_rpow := integrable_valLp_rpow_q1 hq0 hn2 hqn u
    calc
      nemytskiiPotential f u ≤ ∫ x in Omega, |primitive f x (DirichletH10.valLp u x)| := by
          rw [nemytskiiPotential_def]
          exact (le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ primitive f x (DirichletH10.valLp u x)))
      _ ≤ ∫ x in Omega, 2 * C * (1 + |DirichletH10.valLp u x| ^ (q + 1)) := by
          refine integral_mono_ae (integrableOn_primitive_valLp hf u).abs
            (((integrable_const (1 : ℝ)).add hint_rpow).const_mul (2 * C)) ?_
          filter_upwards [hbound] with x hbx; exact abs_primitive_le_of_rpow_bound hq0 hC hbx _
      _ ≤ 2 * C * ((volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal +
            (‖T‖ * R₀) ^ (q + 1)) := by
          rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_rpow]
          simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real,
            Measure.restrict_apply_univ]
          gcongr
          exact (integral_valLp_rpow_q1_le hq0 hp_toReal hp_ne_zero hp_ne_top hpq u).trans
            (by gcongr)
  · have hn_ne : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
    obtain ⟨C_inf, hC_inf_nn, hmorrey⟩ := DirichletH10.morreySupBound (Omega := Omega)
    let R₀ : ℝ := C_inf * max r 0 + 1
    obtain ⟨h, hh_int, hh_bound⟩ := hprof R₀ (by positivity)
    refine ⟨R₀ * ∫ x in Omega, h x, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hu_le : ‖u‖ ≤ max r 0 := hu.trans (le_max_left _ _)
    calc
      nemytskiiPotential f u ≤ ∫ x in Omega, |primitive f x (DirichletH10.valLp u x)| := by
          rw [nemytskiiPotential_def]
          exact (le_abs_self _).trans (by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ primitive f x (DirichletH10.valLp u x)))
      _ ≤ R₀ * ∫ x in Omega, h x := by
          rw [← integral_const_mul]
          refine integral_mono_ae (integrableOn_primitive_valLp hf u).abs
            (hh_int.const_mul R₀) ?_
          filter_upwards [hmorrey u, hh_bound] with x hux hbx
          have h1 : C_inf * ‖u‖ ≤ C_inf * max r 0 := mul_le_mul_of_nonneg_left hu_le hC_inf_nn
          exact abs_primitive_le_of_local_bound (by positivity) hbx (by dsimp [R₀]; linarith)

/-! ### Euler--Lagrange functionals `J` and `\Phi`: regularity and critical points -/

private lemma energyJ_eq_nemytskii
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    energyJ Omega Q f g =
      fun u ↦ primitiveScalar Q (nemytskiiPotential f u) + nemytskiiPotential g u := by
  ext u; rw [energyJ_def, nemytskiiPotential_def, nemytskiiPotential_def]

/-- Fréchet differentiability of `J(u) = \tilde{Q}(\int_\Omega F(x, u(x))\,dx) +
\int_\Omega G(x, u(x))\,dx` for continuous `Q` and `f, g \in \mathcal{A}` (`even.tex` line 53). -/
theorem hasFDerivAt_energyJ
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g)
    (u : DirichletH10 Omega) :
    HasFDerivAt (energyJ Omega Q f g)
      (Q (nemytskiiPotential f u) • nemytskiiDeriv hf u + nemytskiiDeriv hg u) u := by
  rw [energyJ_eq_nemytskii]
  exact ((hasDerivAt_primitiveScalar hQ (nemytskiiPotential f u)).comp_hasFDerivAt u
    (hasFDerivAt_nemytskiiPotential hf u)).add (hasFDerivAt_nemytskiiPotential hg u)

/-- Continuous Fréchet differentiability (`C^1`) of the nonlinear functional `J`
(`even.tex` line 53). -/
theorem contDiff_energyJ
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g) :
    ContDiff ℝ 1 (energyJ Omega Q f g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_energyJ hQ hf hg u).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (energyJ Omega Q f g) =
      fun u ↦ Q (nemytskiiPotential f u) • nemytskiiDeriv hf u + nemytskiiDeriv hg u := by
    funext u; exact (hasFDerivAt_energyJ hQ hf hg u).fderiv
  rw [hfderiv_eq]
  exact ((hQ.comp (contDiff_nemytskiiPotential hf).continuous).smul
    (continuous_nemytskiiDeriv hf)).add (continuous_nemytskiiDeriv hg)

/-- Sequential weak continuity of `J` (`even.tex` line 53). -/
theorem tendsto_energyJ_of_weaklyConvergent
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    Tendsto (fun k ↦ energyJ Omega Q f g (uSeq k)) atTop (𝓝 (energyJ Omega Q f g u)) := by
  simp_rw [energyJ_eq_nemytskii]
  have hQ_prim_cont : Continuous (primitiveScalar Q) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitiveScalar hQ t).continuousAt
  exact (hQ_prim_cont.continuousAt.tendsto.comp
    (tendsto_nemytskiiPotential_of_weaklyConvergent hf hw)).add
    (tendsto_nemytskiiPotential_of_weaklyConvergent hg hw)

/-- Sequential weak-to-norm continuity of the Fréchet derivative `DJ`. -/
theorem tendsto_fderiv_energyJ_of_weaklyConvergent
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    Tendsto (fun k ↦ fderiv ℝ (energyJ Omega Q f g) (uSeq k)) atTop
      (𝓝 (fderiv ℝ (energyJ Omega Q f g) u)) := by
  have hfderiv_eq : ∀ w : DirichletH10 Omega,
      fderiv ℝ (energyJ Omega Q f g) w =
        Q (nemytskiiPotential f w) • nemytskiiDeriv hf w + nemytskiiDeriv hg w := fun w ↦
    (hasFDerivAt_energyJ hQ hf hg w).fderiv
  simp_rw [hfderiv_eq]
  exact ((hQ.continuousAt.tendsto.comp
    (tendsto_nemytskiiPotential_of_weaklyConvergent hf hw)).smul
    (tendsto_nemytskiiDeriv_of_weaklyConvergent hf hw)).add
    (tendsto_nemytskiiDeriv_of_weaklyConvergent hg hw)

private lemma hasFDerivAt_half_norm_sq (u : DirichletH10 Omega) :
    HasFDerivAt (fun w : DirichletH10 Omega ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ (DirichletH10 Omega) u) u := by
  have hnorm : HasFDerivAt (fun w : DirichletH10 Omega ↦ ‖w‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ u) u := by simpa using (hasFDerivAt_id u).norm_sq
  have hhalf := hnorm.const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ u) =
      (InnerProductSpace.toDual ℝ (DirichletH10 Omega) u : DirichletH10 Omega →L[ℝ] ℝ) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rwa [heq] at hhalf

private lemma contDiff_half_norm_sq :
    ContDiff ℝ 1 (fun w : DirichletH10 Omega ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ (hasFDerivAt_half_norm_sq w).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (fun w : DirichletH10 Omega ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
      fun w ↦ (InnerProductSpace.toDual ℝ (DirichletH10 Omega) w :
        DirichletH10 Omega →L[ℝ] ℝ) := by
    funext w; exact (hasFDerivAt_half_norm_sq w).fderiv
  rw [hfderiv_eq]; exact (InnerProductSpace.toDual ℝ (DirichletH10 Omega)).continuous

private lemma energyPhi_eq_sub
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    energyPhi Omega Q f g = fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - energyJ Omega Q f g w := by
  ext w; rw [energyPhi_def]

/-- Fréchet differentiability of the Euler--Lagrange functional
`\Phi(u) = \frac{1}{2}\|u\|^2 - J(u)` at every `u \in H^1_0(\Omega)` (`even.tex` line 54). -/
theorem hasFDerivAt_energyPhi
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g)
    (u : DirichletH10 Omega) :
    HasFDerivAt (energyPhi Omega Q f g)
      ((InnerProductSpace.toDual ℝ (DirichletH10 Omega) u : DirichletH10 Omega →L[ℝ] ℝ) -
        (Q (nemytskiiPotential f u) • nemytskiiDeriv hf u + nemytskiiDeriv hg u)) u := by
  rw [energyPhi_eq_sub]; exact (hasFDerivAt_half_norm_sq u).sub (hasFDerivAt_energyJ hQ hf hg u)

/-- Continuous Fréchet differentiability (`C^1`) of the Euler--Lagrange functional `\Phi`. -/
theorem contDiff_energyPhi
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g) :
    ContDiff ℝ 1 (energyPhi Omega Q f g) := by
  rw [energyPhi_eq_sub]; exact contDiff_half_norm_sq.sub (contDiff_energyJ hQ hf hg)

/-- Equivalence between weak solutions of `(P)` and critical points of the Euler--Lagrange
functional `\Phi` in `H^1_0(\Omega)` (`even.tex` lines 53–54). -/
theorem isWeakSolution_iff_fderiv_energyPhi_eq_zero
    {Q : ℝ → ℝ} (hQ : Continuous Q)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : InClassA n Omega f) (hg : InClassA n Omega g)
    (u : DirichletH10 Omega) :
    IsWeakSolution Omega Q f g u ↔ fderiv ℝ (energyPhi Omega Q f g) u = 0 := by
  rw [isWeakSolution_iff_inner, (hasFDerivAt_energyPhi hQ hf hg u).fderiv,
    ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, zero_apply,
    InnerProductSpace.toDual_apply_apply, nemytskiiDeriv_apply, nemytskiiPotential_def,
    smul_eq_mul, sub_eq_zero,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    DirichletH10.norm_def, DirichletH10.toW1p0_add, Submodule.coe_add,
    TauCeti.W1p.gradient_add]

/-! ### Sequential weak lower semicontinuity and Palais--Smale criterion -/

/-- If `J : H^1_0(\Omega) \to \mathbb{R}` is sequentially weakly continuous, then
`\Psi(u) = \frac{1}{2}\|u\|^2 - J(u)` is sequentially weakly lower semicontinuous
(`even.tex` line 179). -/
theorem isWeakSeqLowerSemicontinuous_half_norm_sq_sub
    {J : DirichletH10 Omega → ℝ}
    (hJ : ∀ ⦃uSeq : ℕ → DirichletH10 Omega⦄ ⦃u : DirichletH10 Omega⦄,
      Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u)) →
      Tendsto (fun k ↦ J (uSeq k)) atTop (𝓝 (J u))) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : DirichletH10 Omega ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 - J u : ℝ) : EReal)) := by
  have hnorm2 : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : DirichletH10 Omega ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal)) := by
    have h1 := (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := DirichletH10 Omega)
      (p := 2) (by norm_num)).const_mul (c := 1 / 2) (by norm_num)
    refine TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun {u} {uSeq} hw ↦ ?_
    simpa only [Real.rpow_two, EReal.coe_mul, EReal.coe_div, EReal.coe_one,
      EReal.coe_natCast] using TauCeti.isWeakSeqLowerSemicontinuous_iff.mp h1 hw
  have hnegJ : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : DirichletH10 Omega ↦ ((-J u : ℝ) : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun {u} {uSeq} hw ↦
      le_of_eq ((continuous_coe_real_ereal.tendsto (-J u)).comp (hJ hw).neg).liminf_eq.symm
  refine TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun {u} {uSeq} hw ↦ ?_
  simpa only [sub_eq_add_neg, EReal.coe_add] using
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp (hnorm2.add hnegJ) hw

/-- **Zeidler's Palais--Smale criterion** (Zeidler, Vol. III, Example 38.25; `even.tex` line 179):
if `J \in C^1(H^1_0(\Omega); \mathbb{R})` has sequentially weakly-to-norm continuous Fréchet
derivative `DJ` and `\Psi(u) = \frac{1}{2}\|u\|^2 - J(u)` is norm-coercive, then `\Psi`
satisfies the Palais--Smale condition on `H^1_0(\Omega)`. -/
theorem isPalaisSmale_half_norm_sq_sub
    {J : DirichletH10 Omega → ℝ}
    (hJ_diff : ContDiff ℝ 1 J)
    (hcoerc : TauCeti.IsNormCoercive
      (fun u : DirichletH10 Omega ↦ (((1 / 2 : ℝ) * ‖u‖ ^ 2 - J u : ℝ) : EReal)))
    (hJ_deriv_weak : ∀ ⦃uSeq : ℕ → DirichletH10 Omega⦄ ⦃u : DirichletH10 Omega⦄,
      Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u)) →
      Tendsto (fun k ↦ fderiv ℝ J (uSeq k)) atTop (𝓝 (fderiv ℝ J u))) :
    TauCeti.IsPalaisSmale (fun u : DirichletH10 Omega ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - J u) := by
  let Ψ : DirichletH10 Omega → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - J u
  rw [TauCeti.isPalaisSmale_iff]; intro c
  rw [TauCeti.isPalaisSmaleAt_iff]; intro uSeq hps
  obtain ⟨hΨ_lim, hΨ_deriv⟩ := TauCeti.isPalaisSmaleSeqAt_iff.mp hps
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hΨ_lim).2 (c + 1) (by linarith))
  have htail_bdd : Bornology.IsBounded ((fun k ↦ uSeq (k + N)) '' Set.univ) := by
    refine (TauCeti.isNormCoercive_iff.mp hcoerc (c + 1)).subset ?_
    rintro _ ⟨k, _, rfl⟩
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
    exact (hN (k + N) (Nat.le_add_left N k)).le
  have hrange_bdd : Bornology.IsBounded (Set.range uSeq) := by
    refine (((Finset.range N).finite_toSet.image uSeq).isBounded.union htail_bdd).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Or.inl (Set.mem_image_of_mem uSeq (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)))
    · exact Or.inr ⟨k - N, Set.mem_univ _, by simp [Nat.sub_add_cancel (Nat.not_lt.mp hk)]⟩
  have hcomp_weak : IsCompact
      (closure (toWeakSpace ℝ (DirichletH10 Omega) '' Set.range uSeq)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hrange_bdd
  obtain ⟨u₀, σ, hσ_mono, hweak_sub⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp_weak) uSeq (fun k ↦ Set.mem_range_self k)
  refine ⟨u₀, σ, hσ_mono, ?_⟩
  have hfderiv_Ψ : ∀ w : DirichletH10 Omega,
      fderiv ℝ Ψ w =
        (InnerProductSpace.toDual ℝ (DirichletH10 Omega) w : DirichletH10 Omega →L[ℝ] ℝ) -
          fderiv ℝ J w := fun w ↦
    ((hasFDerivAt_half_norm_sq w).sub ((hJ_diff.differentiable one_ne_zero w).hasFDerivAt)).fderiv
  have hΨ_deriv_sub : Tendsto (fun k ↦ fderiv ℝ Ψ (uSeq (σ k))) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr hΨ_deriv).comp hσ_mono.tendsto_atTop
  have hdual_lim : Tendsto
      (fun k ↦ (InnerProductSpace.toDual ℝ (DirichletH10 Omega) (uSeq (σ k)) :
        DirichletH10 Omega →L[ℝ] ℝ)) atTop (𝓝 (fderiv ℝ J u₀)) := by
    have heq : (fun k ↦ (InnerProductSpace.toDual ℝ (DirichletH10 Omega) (uSeq (σ k)) :
        DirichletH10 Omega →L[ℝ] ℝ)) =
        fun k ↦ fderiv ℝ Ψ (uSeq (σ k)) + fderiv ℝ J (uSeq (σ k)) := by
      ext k v; rw [hfderiv_Ψ (uSeq (σ k))]; simp
    rw [heq]; simpa using hΨ_deriv_sub.add (hJ_deriv_weak hweak_sub)
  let w₀ : DirichletH10 Omega :=
    (InnerProductSpace.toDual ℝ (DirichletH10 Omega)).symm (fderiv ℝ J u₀)
  have hnorm_lim : Tendsto (uSeq ∘ σ) atTop (𝓝 w₀) := by
    simpa [Function.comp_def, w₀] using
      ((InnerProductSpace.toDual ℝ (DirichletH10 Omega)).symm.continuous.tendsto
        (fderiv ℝ J u₀)).comp hdual_lim
  have hw₀_eq : w₀ = u₀ := (toWeakSpace ℝ (DirichletH10 Omega)).injective
    (tendsto_nhds_unique
      (((toWeakSpaceCLM ℝ (DirichletH10 Omega)).continuous.tendsto w₀).comp hnorm_lim) hweak_sub)
  rwa [hw₀_eq] at hnorm_lim

end EnergyPS

end Papers.arxiv_2607_17969

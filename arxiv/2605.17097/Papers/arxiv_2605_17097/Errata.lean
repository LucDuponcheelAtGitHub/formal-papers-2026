module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Belli, Rafael López, "Gauss
   curvature solitons on invariant surfaces in the homogeneous space Sol", arXiv:2605.17097,
   https://arxiv.org/abs/2605.17097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17097.InvariantCurvature
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertW
import Papers.arxiv_2605_17097.F1InvariantF2Extrinsic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Counterexamples to Mathematical Errata in `arXiv:2605.17097`

This module constructs explicit compiling counterexamples on `TauCeti.Sol` to three mathematical
errata in Belli–López (`arXiv:2605.17097`):

* **Erratum 1 (Theorem 5.7, last sentence)**: The paper asserts that every non-horizontal
  `F₁`-invariant intrinsic `F₂`-soliton determined by `s = e^{-C} Ei(z + C) + A` has one branch
  asymptotic to `z = -C` and the other diverging to `+∞`. We construct two maximal counterexamples
  whose height stays strictly bounded above and terminates at a finite arc-length vertical
  tangency:
  - `erratum_thm57_negative_branch`: the negative branch `z ∈ (-W₀(1), 0)` for `C = 0, A = 0` on
    `Iio (Ei (-W₀(1)))`, asymptotic to `z = 0` as `s → -∞`, strictly negative everywhere, and
    reaching a non-extendable vertical tangency `θ → -π/2` at finite arc length.
  - `erratum_thm57_C_gt_one`: the branch `z ∈ (-2, z_max)` for `C = 2, A = 0` on
    `Iio (e^{-2} Ei (z_max + 2))` where `(z_max + 2) e^{-z_max} = 1` with `z_max ∈ (-2, -1)`,
    asymptotic to `z = -2` as `s → -∞`, strictly below `z_max < -1`, and reaching a
    non-extendable vertical tangency `θ → π/2` at finite arc length.
* **Erratum 2 (Theorem 6.4(2), second sentence)**: The paper asserts that every generating curve
  of an `F₁`-invariant extrinsic `F₃`-soliton other than the vertical line `y = 0` is a graph over
  the `y`-axis, invoking ODE uniqueness at `cos θ = 0` where Eq. (27) is singular. Using a
  Banach contraction in the desingularized variable `w(r) = y e^{-z} / r` with `r = θ - π/2`,
  `erratum_thm64_non_graph_extrinsic_f3_soliton` constructs a smooth non-vertical generating curve
  passing through `y(0) = 0, z(0) = 0, θ(0) = π/2, θ'(0) = -1` with `y(s) > 0` for all small
  `s ≠ 0`, hence failing to be a graph over the `y`-axis.
* **Erratum 3 (Theorem 5.5(4), proof step)**: In the proof of Theorem 5.5(4), the paper integrates
  `w'/w ≥ -1` over `[s, 0]` (`s < 0`) with the inequality reversed to write `w(s) ≥ w(0) e^{-s}`.
  In fact `w(s) < w(0) e^{-s}` holds strictly for every `s < 0` on every `F₁`-invariant extrinsic
  `F₂`-soliton with `θ(0) = 0` (`erratum_thm55_proof_step_w_bound`); Theorem 5.5(4) itself remains
  true and is proved directly in `F1InvariantF2Extrinsic.lean`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_17097

/-! ### Shared calculus and monotone-inverse helpers -/

private theorem eq_const_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ} {s₀ s : ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (hf : ∀ x ∈ I, HasDerivAt f 0 x)
    (hs : s ∈ I) (hs₀ : s₀ ∈ I) : f s = f s₀ :=
  hconv.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [fderivWithin_of_isOpen hopen hx, (hf x hx).hasFDerivAt.fderiv]; simp)
    hs hs₀

private theorem hasDerivAt_intervalIntegral_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ} {a s : ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (ha : a ∈ I) (hs : s ∈ I)
    (hf : ContinuousOn f I) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hconv.ordConnected.uIcc_subset ha hs)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hopen s hs) (hf.continuousAt (hopen.mem_nhds hs))

private theorem strictMono_continuousAt_inv_of_strictMonoOn {a b : ℝ} {I : Set ℝ}
    {F g : ℝ → ℝ} (hopen : IsOpen I) (hF : StrictMonoOn F (Ioo a b))
    (hg_mem : ∀ s ∈ I, g s ∈ Ioo a b) (hg_inv : ∀ s ∈ I, F (g s) = s) :
    StrictMonoOn g I ∧ ∀ s ∈ I, ContinuousAt g s := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ hlt ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hlt'
    · have h1 := hg_inv s₁ hs₁; have h2 := hg_inv s₂ hs₂; rw [heq] at h2; linarith
    · have hltF := hF (hg_mem s₂ hs₂) (hg_mem s₁ hs₁) hlt'
      rw [hg_inv s₁ hs₁, hg_inv s₂ hs₂] at hltF; linarith
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hopen s hs
    have hgs := hg_mem s hs
    let w₁ := max ((a + g s) / 2) (g s - ε / 2)
    let w₂ := min ((g s + b) / 2) (g s + ε / 2)
    have hw₁_mem : w₁ ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith [hgs.1]) (le_max_left _ _),
        (max_lt (by linarith [hgs.1]) (by linarith)).trans hgs.2⟩
    have hw₂_mem : w₂ ∈ Ioo a b :=
      ⟨hgs.1.trans (lt_min (by linarith [hgs.2]) (by linarith)),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hgs.2])⟩
    have hs₁ : F w₁ < s := by
      rw [← hg_inv s hs]; exact hF hw₁_mem hgs (max_lt (by linarith [hgs.1]) (by linarith))
    have hs₂ : s < F w₂ := by
      rw [← hg_inv s hs]; exact hF hgs hw₂_mem (lt_min (by linarith [hgs.2]) (by linarith))
    let δ := min (min (s - F w₁) (F w₂ - s)) ρ
    refine ⟨δ, lt_min (lt_min (by linarith) (by linarith)) hρ_pos, fun t ht ↦ ?_⟩
    have htI : t ∈ I := hball (lt_of_lt_of_le ht (min_le_right _ _))
    rw [Real.dist_eq] at ht ⊢
    have ht1 : F w₁ < F (g t) := by
      rw [hg_inv t htI]
      linarith [(abs_lt.mp ht).1, (min_le_left _ _ : δ ≤ min _ _).trans (min_le_left _ _)]
    have ht2 : F (g t) < F w₂ := by
      rw [hg_inv t htI]
      linarith [(abs_lt.mp ht).2, (min_le_left _ _ : δ ≤ min _ _).trans (min_le_right _ _)]
    have hgt1 : w₁ < g t := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at ht1; exact lt_irrefl _ ht1
      · exact lt_asymm ht1 (hF (hg_mem t htI) hw₁_mem hlt')
    have hgt2 : g t < w₂ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq] at ht2; exact lt_irrefl _ ht2
      · exact lt_asymm ht2 (hF hw₂_mem (hg_mem t htI) hlt')
    rw [abs_lt]
    exact ⟨by linarith [le_max_right ((a + g s) / 2) (g s - ε / 2)],
      by linarith [min_le_right ((g s + b) / 2) (g s + ε / 2)]⟩

private theorem strictAnti_continuousAt_inv_of_strictAntiOn {a b : ℝ} {I : Set ℝ}
    {F g : ℝ → ℝ} (hopen : IsOpen I) (hF : StrictAntiOn F (Ioo a b))
    (hg_mem : ∀ s ∈ I, g s ∈ Ioo a b) (hg_inv : ∀ s ∈ I, F (g s) = s) :
    StrictAntiOn g I ∧ ∀ s ∈ I, ContinuousAt g s := by
  let I' : Set ℝ := (fun t : ℝ ↦ -t) ⁻¹' I
  obtain ⟨hmono, hcont⟩ := strictMono_continuousAt_inv_of_strictMonoOn
    (hopen.preimage continuous_neg) (fun _ hx _ hy hlt ↦ neg_lt_neg (hF hx hy hlt))
    (fun s hs ↦ hg_mem (-s) hs) (fun s hs ↦ by rw [hg_inv (-s) hs, neg_neg])
  refine ⟨fun s₁ hs₁ s₂ hs₂ hlt ↦ ?_, fun s hs ↦ ?_⟩
  · simpa only [neg_neg] using hmono (by simpa [I'] using hs₂)
      (by simpa [I'] using hs₁) (neg_lt_neg hlt)
  · have hcomp := (hcont (-s) (by simpa [I'] using hs)).comp
      (continuous_neg.continuousAt (x := s))
    have hfun : ((fun t ↦ g (-t)) ∘ fun t ↦ -t) = g := by funext t; simp
    rwa [hfun] at hcomp

/-- Endpoint limits of the inverse `g : Iio (F b) → Ioo a b` of a strictly increasing map `F`
on `Ioc a b`. -/
private theorem tendsto_inv_Iio_endpoints_of_strictMonoOn {a b : ℝ} {F g : ℝ → ℝ}
    (hab : a < b) (hF : StrictMonoOn F (Ioc a b))
    (hg_mem : ∀ s ∈ Iio (F b), g s ∈ Ioo a b) (hg_inv : ∀ s ∈ Iio (F b), F (g s) = s) :
    Tendsto g atBot (𝓝 a) ∧ Tendsto g (𝓝[<] (F b)) (𝓝 b) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atBot]
    let w := min ((a + b) / 2) (a + ε / 2)
    have hw_mem : w ∈ Ioo a b :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hs_lt : F w < F b := hF ⟨hw_mem.1, hw_mem.2.le⟩ ⟨hab, le_rfl⟩ hw_mem.2
    refine ⟨F w, fun s hs ↦ ?_⟩
    have hsI : s ∈ Iio (F b) := lt_of_le_of_lt hs hs_lt
    have hgw : g s ≤ w := by
      by_contra hgt; push Not at hgt
      have hlt := hF ⟨hw_mem.1, hw_mem.2.le⟩ ⟨(hg_mem s hsI).1, (hg_mem s hsI).2.le⟩ hgt
      rw [hg_inv s hsI] at hlt; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hg_mem s hsI).1], by linarith [min_le_right ((a + b) / 2) (a + ε / 2)]⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    let w := max ((a + b) / 2) (b - ε / 2)
    have hw_mem : w ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hs_lt : F w < F b := hF ⟨hw_mem.1, hw_mem.2.le⟩ ⟨hab, le_rfl⟩ hw_mem.2
    have hev : ∀ᶠ s in 𝓝[<] (F b), F w < s := nhdsWithin_le_nhds (Ioi_mem_nhds hs_lt)
    filter_upwards [self_mem_nhdsWithin, hev] with s hsI hs_gt
    have hgw : w < g s := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [← heq, hg_inv s hsI] at hs_gt; exact lt_irrefl _ hs_gt
      · have hlt := hF ⟨(hg_mem s hsI).1, (hg_mem s hsI).2.le⟩ ⟨hw_mem.1, hw_mem.2.le⟩ hlt'
        rw [hg_inv s hsI] at hlt; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((a + b) / 2) (b - ε / 2)], by linarith [(hg_mem s hsI).2]⟩

/-- Endpoint limits of the inverse `g : Iio (F a) → Ioo a b` of a strictly decreasing map `F`
on `Ico a b`. -/
private theorem tendsto_inv_Iio_endpoints_of_strictAntiOn {a b : ℝ} {F g : ℝ → ℝ}
    (hab : a < b) (hF : StrictAntiOn F (Ico a b))
    (hg_mem : ∀ s ∈ Iio (F a), g s ∈ Ioo a b) (hg_inv : ∀ s ∈ Iio (F a), F (g s) = s) :
    Tendsto g atBot (𝓝 b) ∧ Tendsto g (𝓝[<] (F a)) (𝓝 a) := by
  have hF' : StrictMonoOn (fun w ↦ F (-w)) (Ioc (-b) (-a)) := by
    intro x hx y hy hlt
    exact hF ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_lt_neg hlt)
  have hFa : F (-(-a)) = F a := by rw [neg_neg]
  have hmem' : ∀ s ∈ Iio (F (-(-a))), -g s ∈ Ioo (-b) (-a) := fun s hs ↦ by
    rw [hFa] at hs; exact ⟨neg_lt_neg (hg_mem s hs).2, neg_lt_neg (hg_mem s hs).1⟩
  have hinv' : ∀ s ∈ Iio (F (-(-a))), F (-(-g s)) = s := fun s hs ↦ by
    rw [hFa] at hs; rw [neg_neg, hg_inv s hs]
  obtain ⟨hbot, htop⟩ :=
    tendsto_inv_Iio_endpoints_of_strictMonoOn (neg_lt_neg hab) hF' hmem' hinv'
  rw [hFa] at htop
  refine ⟨?_, ?_⟩
  · simpa using hbot.neg
  · simpa using htop.neg

/-- Characterization of `F₁`-invariant intrinsic `F₂`-solitons by `z'' = z' e^{-z} - z'²`. -/
private theorem intrinsic_f2_ode_iff {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) :
    IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) ↔
      ∀ s ∈ I, HasDerivAt (deriv z) (deriv z s * exp (-z s) - deriv z s ^ 2) s := by
  obtain ⟨hopen, _, hz, hθ⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
  have hdz2 : ∀ s ∈ I, HasDerivAt (deriv z) (cos (θ s) * deriv θ s) s := fun s hs ↦
    (HasDerivAt.sin (hθ s hs).hasDerivAt).congr_of_eventuallyEq
      (by filter_upwards [hopen.mem_nhds hs] with σ hσ; exact (hz σ hσ).deriv)
  rw [isIntrinsicSoliton_iff]
  constructor
  · intro hsol s hs
    have hp := hsol (s, 0) ⟨hs, mem_univ 0⟩
    rw [(cor_f1_arclength_gaussCurvature h hs 0).2,
      (lemma_inner_normal_f1_inv h hs 0).2.1] at hp
    have heq : cos (θ s) * deriv θ s = deriv z s * exp (-z s) - deriv z s ^ 2 := by
      rw [(hz s hs).deriv]; linarith
    exact heq ▸ hdz2 s hs
  · intro hode p hp
    have hs : p.1 ∈ I := hp.1
    rw [(cor_f1_arclength_gaussCurvature h hs p.2).2,
      (lemma_inner_normal_f1_inv h hs p.2).2.1]
    have heq := (hdz2 p.1 hs).unique (hode p.1 hs)
    rw [(hz p.1 hs).deriv] at heq
    linarith

/-- First integral `z'(s) = (z(s) + C) e^{-z(s)}` on a convex open interval `I`. -/
private theorem intrinsic_f2_first_integral {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    ∃ C : ℝ, ∀ s ∈ I, deriv z s = (z s + C) * exp (-z s) := by
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hode := (intrinsic_f2_ode_iff h).mp hsol
    obtain ⟨hopen, _, hz, _⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp h
    let g : ℝ → ℝ := fun s ↦ deriv z s * exp (z s) - z s
    have hg_deriv : ∀ s ∈ I, HasDerivAt g 0 s := fun s hs ↦ by
      have hzs : HasDerivAt z (deriv z s) s := (hz s hs).deriv ▸ hz s hs
      have hc : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
      have hval : (deriv z s * exp (-z s) - deriv z s ^ 2) * exp (z s) +
          deriv z s * (exp (z s) * deriv z s) - deriv z s = 0 := by
        linear_combination deriv z s * hc
      exact hval ▸ ((hode s hs).mul hzs.exp).sub hzs
    refine ⟨g s₀, fun s hs ↦ ?_⟩
    have hgs : deriv z s * exp (z s) = z s + g s₀ := by
      have := eq_const_of_hasDerivAt_zero hopen hconv hg_deriv hs hs₀
      dsimp only [g] at this; linarith
    have hc : exp (z s) * exp (-z s) = 1 := by rw [← exp_add]; simp
    linear_combination hgs * exp (-z s) - deriv z s * hc
  · exact ⟨0, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩

/-- Constructing `(y, θ)` on `Iio s₀` from a height function `z` solving `z' = (z + C) e^{-z}`
with `|z'| < 1` on `Iio s₀`. -/
private theorem build_f2_soliton_on_Iio {s₀ C : ℝ} {z : ℝ → ℝ}
    (hdz : ∀ s ∈ Iio s₀, HasDerivAt z ((z s + C) * exp (-z s)) s)
    (hbd : ∀ s ∈ Iio s₀, |(z s + C) * exp (-z s)| < 1) :
    let θ : ℝ → ℝ := fun s ↦ Real.arcsin ((z s + C) * exp (-z s))
    let y : ℝ → ℝ := fun s ↦ ∫ r in (s₀ - 1)..s, exp (z r) * cos (θ r)
    IsF1ArcLengthOn (Iio s₀) y z θ ∧
      IsIntrinsicSoliton (psiF1 y z) F₂ (Iio s₀ ×ˢ univ) := by
  intro θ y
  have hdz_deriv : ∀ s ∈ Iio s₀,
      HasDerivAt (fun σ ↦ (z σ + C) * exp (-z σ))
        (((z s + C) * exp (-z s)) * exp (-z s) - ((z s + C) * exp (-z s)) ^ 2) s := fun s hs ↦ by
    have hval : (z s + C) * exp (-z s) * exp (-z s) +
        (z s + C) * (exp (-z s) * -((z s + C) * exp (-z s))) =
        (z s + C) * exp (-z s) * exp (-z s) - ((z s + C) * exp (-z s)) ^ 2 := by ring
    exact hval ▸ ((hdz s hs).add_const C).mul ((hdz s hs).neg.exp)
  have hθ_diff : ∀ s ∈ Iio s₀, DifferentiableAt ℝ θ s := fun s hs ↦ by
    have habs := abs_lt.mp (hbd s hs)
    exact ((Real.hasDerivAt_arcsin habs.1.ne' habs.2.ne).comp s (hdz_deriv s hs)).differentiableAt
  have hcont : ContinuousOn (fun r ↦ exp (z r) * cos (θ r)) (Iio s₀) := fun r hr ↦
    ((continuous_exp.continuousAt.comp (hdz r hr).continuousAt).mul
      (continuous_cos.continuousAt.comp (hθ_diff r hr).continuousAt)).continuousWithinAt
  have harc : IsF1ArcLengthOn (Iio s₀) y z θ :=
    (isF1ArcLengthOn_iff _ _ _ _).mpr ⟨isOpen_Iio,
      fun s hs ↦ hasDerivAt_intervalIntegral_of_continuousOn isOpen_Iio (convex_Iio s₀)
        (by simp) hs hcont,
      fun s hs ↦ by
        have habs := abs_lt.mp (hbd s hs)
        rw [show sin (θ s) = (z s + C) * exp (-z s) from Real.sin_arcsin habs.1.le habs.2.le]
        exact hdz s hs,
      hθ_diff⟩
  refine ⟨harc, (intrinsic_f2_ode_iff harc).mpr fun s hs ↦ ?_⟩
  rw [(hdz s hs).deriv]
  exact (hdz_deriv s hs).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Iio.mem_nhds hs] with σ hσ; exact (hdz σ hσ).deriv)

/-- Non-extendability past `s₀` when `z(s) → z_end` with `z'(s₀) = ±1` and `z''(s₀)` pushes
`|z'|` strictly above `1` for `s > s₀`. -/
private theorem not_extendable_f2_at_endpoint {s₀ C z_end : ℝ} {z : ℝ → ℝ}
    (hdz : ∀ s ∈ Iio s₀, HasDerivAt z ((z s + C) * exp (-z s)) s)
    (hz_lim : Tendsto z (𝓝[<] s₀) (𝓝 z_end))
    (hcrit : ((z_end + C) * exp (-z_end) = -1 ∧ -exp (-z_end) - 1 < 0) ∨
      ((z_end + C) * exp (-z_end) = 1 ∧ exp (-z_end) - 1 > 0))
    {J : Set ℝ} {y' z' θ' : ℝ → ℝ} (hconv : Convex ℝ J) (hsub : Iio s₀ ⊆ J) (hs₀ : s₀ ∈ J)
    (harc : IsF1ArcLengthOn J y' z' θ')
    (hsol : IsIntrinsicSoliton (psiF1 y' z') F₂ (J ×ˢ univ))
    (hext : ∀ s ∈ Iio s₀, z' s = z s) : False := by
  obtain ⟨hJ_open, _, hz', _⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp harc
  obtain ⟨C', hC'⟩ := intrinsic_f2_first_integral hconv harc hsol
  have h1_mem : s₀ - 1 ∈ Iio s₀ := by simp
  have hC'_eq : C' = C := by
    have hdz'_eq : deriv z' (s₀ - 1) = deriv z (s₀ - 1) :=
      Filter.EventuallyEq.deriv_eq
        (by filter_upwards [isOpen_Iio.mem_nhds h1_mem] with σ hσ; exact hext σ hσ)
    have h1 := hC' (s₀ - 1) (hsub h1_mem)
    rw [hdz'_eq, (hdz (s₀ - 1) h1_mem).deriv, hext (s₀ - 1) h1_mem] at h1
    linarith [mul_right_cancel₀ (exp_pos (-z (s₀ - 1))).ne' h1]
  have hz'_s₀ : z' s₀ = z_end := tendsto_nhds_unique
    (((hz' s₀ hs₀).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    (hz_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact (hext σ hσ).symm))
  have hdz'_s₀ : deriv z' s₀ = (z_end + C) * exp (-z_end) := by rw [hC' s₀ hs₀, hC'_eq, hz'_s₀]
  have hode := (intrinsic_f2_ode_iff harc).mp hsol s₀ hs₀
  have hJ_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), s₀ + t ∈ J := by
    have h : ContinuousAt (fun t : ℝ ↦ s₀ + t) 0 := continuousAt_const.add continuousAt_id
    exact (show Tendsto (fun t : ℝ ↦ s₀ + t) (𝓝[>] 0) (𝓝 s₀) by
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds) (hJ_open.mem_nhds hs₀)
  have hself : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  rcases hcrit with ⟨hval, hdneg⟩ | ⟨hval, hdpos⟩
  · have hd_lt : deriv z' s₀ * exp (-z' s₀) - deriv z' s₀ ^ 2 < 0 := by
      rw [hdz'_s₀, hz'_s₀, hval]; linarith
    obtain ⟨t, ht_pos, htJ, ht_neg⟩ := (hself.and (hJ_nhds.and
      (hode.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd_lt)))).exists
    have hmul := mul_neg_of_pos_of_neg ht_pos ht_neg
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith [hdz'_s₀, hval, (hz' (s₀ + t) htJ).deriv, neg_one_le_sin (θ' (s₀ + t))]
  · have hd_gt : 0 < deriv z' s₀ * exp (-z' s₀) - deriv z' s₀ ^ 2 := by
      rw [hdz'_s₀, hz'_s₀, hval]; linarith
    obtain ⟨t, ht_pos, htJ, ht_pos_s⟩ := (hself.and (hJ_nhds.and
      (hode.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd_gt)))).exists
    have hmul := mul_pos ht_pos ht_pos_s
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith [hdz'_s₀, hval, (hz' (s₀ + t) htJ).deriv, sin_le_one (θ' (s₀ + t))]

/-! ### Part 1: Counterexamples to Theorem 5.7 (last sentence) -/

private theorem strictAntiOn_cauchyExpIntegral_Iio :
    StrictAntiOn Real.cauchyExpIntegral (Iio 0) :=
  strictAntiOn_of_deriv_neg (convex_Iio 0)
    (fun _ hx ↦ (Real.hasDerivAt_cauchyExpIntegral hx.ne).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Iio] at hx
      rw [(Real.hasDerivAt_cauchyExpIntegral hx.ne).deriv]
      exact div_neg_of_pos_of_neg (exp_pos x) hx)

private theorem strictMonoOn_cauchyExpIntegral_Ioi :
    StrictMonoOn Real.cauchyExpIntegral (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (Real.hasDerivAt_cauchyExpIntegral hx.ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx
      rw [(Real.hasDerivAt_cauchyExpIntegral hx.ne').deriv]
      exact div_pos (exp_pos x) hx)

private theorem tendsto_cauchyExpIntegral_nhdsLT_zero :
    Tendsto Real.cauchyExpIntegral (𝓝[<] 0) atBot := by
  have heq : Real.cauchyExpIntegral =ᶠ[𝓝[<] 0]
      fun x : ℝ ↦ eulerMascheroniConstant + log (-x) + expIntegralSeries x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.cauchyExpIntegral_of_ne_zero hx.ne, abs_of_neg hx]
  refine Tendsto.congr' heq.symm ?_
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      simpa using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_Ioi.mpr (neg_pos.mpr hx)
  have h2 : Tendsto Real.expIntegralSeries (𝓝[<] 0) (𝓝 0) := by
    have hc :=
      (Real.differentiable_expIntegralSeries.continuous.continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.expIntegralSeries_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact (tendsto_const_nhds.add_atBot (Real.tendsto_log_nhdsGT_zero.comp hneg)).atBot_add h2

private theorem tendsto_cauchyExpIntegral_nhdsGT_zero :
    Tendsto Real.cauchyExpIntegral (𝓝[>] 0) atBot := by
  have heq : Real.cauchyExpIntegral =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ eulerMascheroniConstant + log x + expIntegralSeries x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.cauchyExpIntegral_of_ne_zero hx.ne', abs_of_pos hx]
  refine Tendsto.congr' heq.symm ?_
  have h2 : Tendsto Real.expIntegralSeries (𝓝[>] 0) (𝓝 0) := by
    have hc :=
      (Real.differentiable_expIntegralSeries.continuous.continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.expIntegralSeries_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  exact (tendsto_const_nhds.add_atBot Real.tendsto_log_nhdsGT_zero).atBot_add h2

/-- **Erratum 1A (Theorem 5.7, negative branch `C = 0`, `z < 0`)**:
For `z_min = -W₀(1) < 0` and `s₀ = Ei(z_min)`, there exists a non-horizontal `F₁`-invariant
intrinsic `F₂`-soliton `(y, z, θ)` on `I = Iio s₀` satisfying `s = Ei(z(s))` (`C = 0, A = 0`),
whose height remains strictly inside `(-W₀(1), 0)` (bounded above by `0`, never diverging to
`+∞`), approaches `0` as `s → -∞`, reaches a vertical tangency `(z, θ) → (-W₀(1), -π/2)` as
`s → s₀⁻`, and admits no extension as an intrinsic `F₂`-soliton past `s₀`. -/
theorem erratum_thm57_negative_branch :
    let z_min : ℝ := -Real.lambertW 1
    let s₀ : ℝ := Real.cauchyExpIntegral z_min
    let I : Set ℝ := Iio s₀
    ∃ y z θ : ℝ → ℝ,
      IsF1ArcLengthOn I y z θ ∧
      IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) ∧
      (¬ ∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀) ∧
      (∀ s ∈ I, z s ∈ Ioo z_min 0) ∧
      (∀ s ∈ I, s = Real.cauchyExpIntegral (z s)) ∧
      Tendsto z atBot (𝓝 0) ∧
      Tendsto z (𝓝[<] s₀) (𝓝 z_min) ∧
      Tendsto θ (𝓝[<] s₀) (𝓝 (-Real.pi / 2)) ∧
      (∀ (J : Set ℝ) (y' z' θ' : ℝ → ℝ), Convex ℝ J → I ⊆ J → s₀ ∈ J →
        IsF1ArcLengthOn J y' z' θ' → IsIntrinsicSoliton (psiF1 y' z') F₂ (J ×ˢ univ) →
        (∀ s ∈ I, z' s = z s) → False) := by
  intro z_min s₀ I
  have hW_eq : Real.lambertW 1 * exp (Real.lambertW 1) = 1 :=
    Real.lambertW_mul_exp (by linarith [exp_pos (-1)])
  have hzmin_neg : z_min < 0 := neg_lt_zero.mpr (Real.lambertW_pos one_pos)
  have hzmin_val : z_min * exp (-z_min) = -1 := by
    dsimp only [z_min]; rw [neg_neg, neg_mul, hW_eq]
  have hsurj : ∀ s : ℝ, ∃ w : ℝ, s < s₀ → w ∈ Ioo z_min 0 ∧ Real.cauchyExpIntegral w = s := by
    intro s
    by_cases hs : s < s₀
    · have hbot := tendsto_cauchyExpIntegral_nhdsLT_zero.eventually (eventually_le_atBot s)
      have hgt : ∀ᶠ w in 𝓝[<] (0 : ℝ), z_min < w := nhdsWithin_le_nhds (Ioi_mem_nhds hzmin_neg)
      have hself : ∀ᶠ w in 𝓝[<] (0 : ℝ), w < (0 : ℝ) := self_mem_nhdsWithin
      obtain ⟨w₂, hw₂_neg, hw₂_gt, hw₂_le⟩ := (hself.and (hgt.and hbot)).exists
      have hsub : Icc z_min w₂ ⊆ Iio 0 := fun _ hw ↦ lt_of_le_of_lt hw.2 hw₂_neg
      have hcont : ContinuousOn Real.cauchyExpIntegral (Icc z_min w₂) := fun _ hw ↦
        (Real.hasDerivAt_cauchyExpIntegral (hsub hw).ne).continuousAt.continuousWithinAt
      obtain ⟨w, hw_icc, hws⟩ := intermediate_value_Icc' hw₂_gt.le hcont
        (show s ∈ Icc (Real.cauchyExpIntegral w₂) s₀ from ⟨hw₂_le, hs.le⟩)
      have hw_gt : z_min < w := lt_of_le_of_ne hw_icc.1
        (fun heq ↦ hs.ne' (by rwa [← heq] at hws))
      exact ⟨w, fun _ ↦ ⟨⟨hw_gt, lt_of_le_of_lt hw_icc.2 hw₂_neg⟩, hws⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose z hz_spec using hsurj
  have hz_mem : ∀ s ∈ I, z s ∈ Ioo z_min 0 := fun s hs ↦ (hz_spec s hs).1
  have hz_inv : ∀ s ∈ I, Real.cauchyExpIntegral (z s) = s := fun s hs ↦ (hz_spec s hs).2
  obtain ⟨hz_anti, hz_contAt⟩ := strictAnti_continuousAt_inv_of_strictAntiOn isOpen_Iio
    (strictAntiOn_cauchyExpIntegral_Iio.mono fun _ hw ↦ hw.2) hz_mem hz_inv
  obtain ⟨hlim_bot, hlim_s₀⟩ := tendsto_inv_Iio_endpoints_of_strictAntiOn hzmin_neg
    (strictAntiOn_cauchyExpIntegral_Iio.mono fun _ hw ↦ hw.2) hz_mem hz_inv
  have hdz : ∀ s ∈ I, HasDerivAt z ((z s + 0) * exp (-z s)) s := fun s hs ↦ by
    have hzs := hz_mem s hs
    have hinv_d := (Real.hasDerivAt_cauchyExpIntegral hzs.2.ne).of_local_left_inverse
      (hz_contAt s hs) (div_ne_zero (exp_pos _).ne' hzs.2.ne)
      (by filter_upwards [isOpen_Iio.mem_nhds hs] with t ht; exact hz_inv t ht)
    have hval : (exp (z s) / z s)⁻¹ = (z s + 0) * exp (-z s) := by
      rw [add_zero, inv_div, div_eq_mul_inv, exp_neg]
    exact hval ▸ hinv_d
  have hf_mono : StrictMonoOn (fun w : ℝ ↦ w * exp (-w)) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0)
      (continuous_id.mul (continuous_exp.comp continuous_neg)).continuousOn fun w hw ↦ by
      rw [interior_Iic] at hw
      have hd : HasDerivAt (fun x : ℝ ↦ x * exp (-x)) ((1 - w) * exp (-w)) w := by
        have hval : 1 * exp (-w) + w * (exp (-w) * -1) = (1 - w) * exp (-w) := by ring
        exact hval ▸ (hasDerivAt_id' w).mul (hasDerivAt_neg w).exp
      rw [hd.deriv]; exact mul_pos (by linarith [mem_Iio.mp hw]) (exp_pos _)
  have hbd : ∀ s ∈ I, |(z s + 0) * exp (-z s)| < 1 := fun s hs ↦ by
    have hzs := hz_mem s hs
    rw [add_zero, abs_lt]
    exact ⟨hzmin_val ▸ hf_mono hzmin_neg.le hzs.2.le hzs.1,
      by linarith [mul_neg_of_neg_of_pos hzs.2 (exp_pos (-z s))]⟩
  obtain ⟨harc, hsol⟩ := build_f2_soliton_on_Iio hdz hbd
  let θ : ℝ → ℝ := fun s ↦ Real.arcsin ((z s + 0) * exp (-z s))
  let y : ℝ → ℝ := fun s ↦ ∫ r in (s₀ - 1)..s, exp (z r) * cos (θ r)
  have hnh : ¬ ∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀ := by
    rintro ⟨z₀, hz₀⟩
    linarith [hz_anti (show s₀ - 2 ∈ I by simp [I]) (show s₀ - 1 ∈ I by simp [I]) (by linarith),
      hz₀ (s₀ - 2) (by simp [I]), hz₀ (s₀ - 1) (by simp [I])]
  have hlim_θ : Tendsto θ (𝓝[<] s₀) (𝓝 (-Real.pi / 2)) := by
    have hcont_g : Continuous (fun w : ℝ ↦ Real.arcsin ((w + 0) * exp (-w))) :=
      Real.continuous_arcsin.comp ((continuous_id.add continuous_const).mul
        (continuous_exp.comp continuous_neg))
    have hval : Real.arcsin ((z_min + 0) * exp (-z_min)) = -Real.pi / 2 := by
      rw [add_zero, hzmin_val, Real.arcsin_neg_one]; ring
    have hcomp := (hcont_g.continuousAt (x := z_min)).tendsto.comp hlim_s₀
    rwa [hval] at hcomp
  exact ⟨y, z, θ, harc, hsol, hnh, hz_mem, fun s hs ↦ (hz_inv s hs).symm,
    hlim_bot, hlim_s₀, hlim_θ, fun _ _ _ _ hc hsub hsJ ha' hs' hext ↦
      not_extendable_f2_at_endpoint hdz hlim_s₀
        (Or.inl ⟨by rw [add_zero]; exact hzmin_val, by linarith [exp_pos (-z_min)]⟩)
        hc hsub hsJ ha' hs' hext⟩

/-- **Erratum 1B (Theorem 5.7, `C = 2 > 1`, positive branch `z > -2`)**:
For `C = 2`, there exists `z_max ∈ (-2, -1)` solving `(z_max + 2) e^{-z_max} = 1` and a
non-horizontal `F₁`-invariant intrinsic `F₂`-soliton `(y, z, θ)` on
`I = Iio (e^{-2} Ei(z_max + 2))` satisfying `s = e^{-2} Ei(z(s) + 2)`, whose height stays
strictly inside `(-2, z_max)` (bounded above by `z_max < -1`, never diverging to `+∞`),
approaches `-2` as `s → -∞`, reaches a vertical tangency `(z, θ) → (z_max, π/2)` as
`s → s_max⁻`, and admits no extension as an intrinsic `F₂`-soliton past `s_max`. -/
theorem erratum_thm57_C_gt_one :
    ∃ z_max ∈ Ioo (-2 : ℝ) (-1),
      (z_max + 2) * exp (-z_max) = 1 ∧
      let s_max : ℝ := exp (-2) * Real.cauchyExpIntegral (z_max + 2)
      let I : Set ℝ := Iio s_max
      ∃ y z θ : ℝ → ℝ,
        IsF1ArcLengthOn I y z θ ∧
        IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) ∧
        (¬ ∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀) ∧
        (∀ s ∈ I, z s ∈ Ioo (-2) z_max) ∧
        (∀ s ∈ I, s = exp (-2) * Real.cauchyExpIntegral (z s + 2)) ∧
        Tendsto z atBot (𝓝 (-2)) ∧
        Tendsto z (𝓝[<] s_max) (𝓝 z_max) ∧
        Tendsto θ (𝓝[<] s_max) (𝓝 (Real.pi / 2)) ∧
        (∀ (J : Set ℝ) (y' z' θ' : ℝ → ℝ), Convex ℝ J → I ⊆ J → s_max ∈ J →
          IsF1ArcLengthOn J y' z' θ' → IsIntrinsicSoliton (psiF1 y' z') F₂ (J ×ˢ univ) →
          (∀ s ∈ I, z' s = z s) → False) := by
  let g : ℝ → ℝ := fun w ↦ (w + 2) * exp (-w)
  have hg_cont : Continuous g :=
    (continuous_id.add continuous_const).mul (continuous_exp.comp continuous_neg)
  have hg_m2 : g (-2) = 0 := by simp [g]
  have hg_m1 : g (-1) = exp 1 := by
    dsimp only [g]; rw [show (-1 : ℝ) + 2 = 1 by ring, show -(-1 : ℝ) = 1 by ring, one_mul]
  have hexp1 : (1 : ℝ) < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨z_max, hz_icc, hz_eq⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1)
    hg_cont.continuousOn (show (1 : ℝ) ∈ Icc (g (-2)) (g (-1)) by
      rw [hg_m2, hg_m1]; exact ⟨zero_le_one, hexp1.le⟩)
  have hz_mem_m : z_max ∈ Ioo (-2 : ℝ) (-1) :=
    ⟨lt_of_le_of_ne hz_icc.1 (fun h ↦ by rw [← h, hg_m2] at hz_eq; norm_num at hz_eq),
      lt_of_le_of_ne hz_icc.2 (fun h ↦ by rw [h, hg_m1] at hz_eq; linarith)⟩
  have hg_mono : StrictMonoOn g (Iic (-1)) :=
    strictMonoOn_of_deriv_pos (convex_Iic (-1)) hg_cont.continuousOn fun w hw ↦ by
      rw [interior_Iic] at hw
      have hd : HasDerivAt g ((-1 - w) * exp (-w)) w := by
        have hval : 1 * exp (-w) + (w + 2) * (exp (-w) * -1) = (-1 - w) * exp (-w) := by ring
        exact hval ▸ ((hasDerivAt_id' w).add_const 2).mul (hasDerivAt_neg w).exp
      rw [hd.deriv]; exact mul_pos (by linarith [mem_Iio.mp hw]) (exp_pos _)
  let E : ℝ → ℝ := fun w ↦ exp (-2) * Real.cauchyExpIntegral (w + 2)
  let s_max : ℝ := E z_max
  let I : Set ℝ := Iio s_max
  have hE_mono : StrictMonoOn E (Ioi (-2)) := fun w₁ hw₁ w₂ hw₂ hlt ↦
    mul_lt_mul_of_pos_left
      (strictMonoOn_cauchyExpIntegral_Ioi (mem_Ioi.mpr (by linarith [mem_Ioi.mp hw₁]))
        (mem_Ioi.mpr (by linarith [mem_Ioi.mp hw₂])) (by linarith))
      (exp_pos (-2))
  have hE_deriv : ∀ w ∈ Ioi (-2 : ℝ), HasDerivAt E (exp w / (w + 2)) w := fun w hw ↦ by
    have h1 := ((Real.hasDerivAt_cauchyExpIntegral (by linarith [mem_Ioi.mp hw])).comp w
      ((hasDerivAt_id' w).add_const 2)).const_mul (exp (-2))
    have hval : exp (-2) * (exp (w + 2) / (w + 2) * 1) = exp w / (w + 2) := by
      rw [mul_one, ← mul_div_assoc, ← exp_add, show (-2 : ℝ) + (w + 2) = w by ring]
    exact hval ▸ h1
  have hE_bot : Tendsto E (𝓝[>] (-2)) atBot := by
    have hshift : Tendsto (fun w : ℝ ↦ w + 2) (𝓝[>] (-2)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hadd : Tendsto (fun w : ℝ ↦ w + 2) (𝓝 (-2)) (𝓝 ((-2 : ℝ) + 2)) :=
            ((continuous_id.add continuous_const).continuousAt (x := (-2 : ℝ))).tendsto
          rw [show (-2 : ℝ) + 2 = 0 by ring] at hadd
          exact hadd.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with w hw
            exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hw]))
    exact Filter.Tendsto.const_mul_atBot (exp_pos (-2))
      (tendsto_cauchyExpIntegral_nhdsGT_zero.comp hshift)
  have hsurj : ∀ s : ℝ, ∃ w : ℝ, s < s_max → w ∈ Ioo (-2) z_max ∧ E w = s := by
    intro s
    by_cases hs : s < s_max
    · have hbot := hE_bot.eventually (eventually_le_atBot s)
      have hlt : ∀ᶠ w in 𝓝[>] (-2 : ℝ), w < z_max := nhdsWithin_le_nhds (Iio_mem_nhds hz_mem_m.1)
      have hself : ∀ᶠ w in 𝓝[>] (-2 : ℝ), (-2 : ℝ) < w := self_mem_nhdsWithin
      obtain ⟨w₁, hw₁_gt, hw₁_lt, hw₁_le⟩ := (hself.and (hlt.and hbot)).exists
      have hsub : Icc w₁ z_max ⊆ Ioi (-2) := fun _ hw ↦ lt_of_lt_of_le hw₁_gt hw.1
      have hcont : ContinuousOn E (Icc w₁ z_max) := fun w hw ↦
        (hE_deriv w (hsub hw)).continuousAt.continuousWithinAt
      obtain ⟨w, hw_icc, hws⟩ := intermediate_value_Icc hw₁_lt.le hcont ⟨hw₁_le, hs.le⟩
      have hw_lt : w < z_max := lt_of_le_of_ne hw_icc.2
        (fun heq ↦ hs.ne' (by rwa [heq] at hws))
      exact ⟨w, fun _ ↦ ⟨⟨lt_of_lt_of_le hw₁_gt hw_icc.1, hw_lt⟩, hws⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose z hz_spec using hsurj
  have hz_mem : ∀ s ∈ I, z s ∈ Ioo (-2) z_max := fun s hs ↦ (hz_spec s hs).1
  have hz_inv : ∀ s ∈ I, E (z s) = s := fun s hs ↦ (hz_spec s hs).2
  obtain ⟨hz_mono, hz_contAt⟩ := strictMono_continuousAt_inv_of_strictMonoOn isOpen_Iio
    (hE_mono.mono fun _ hw ↦ hw.1) hz_mem hz_inv
  obtain ⟨hlim_bot, hlim_smax⟩ := tendsto_inv_Iio_endpoints_of_strictMonoOn hz_mem_m.1
    (hE_mono.mono fun _ hw ↦ hw.1) hz_mem hz_inv
  have hdz : ∀ s ∈ I, HasDerivAt z ((z s + 2) * exp (-z s)) s := fun s hs ↦ by
    have hzs := hz_mem s hs
    have hinv_d := (hE_deriv (z s) hzs.1).of_local_left_inverse (hz_contAt s hs)
      (div_ne_zero (exp_pos _).ne' (by linarith [hzs.1]))
      (by filter_upwards [isOpen_Iio.mem_nhds hs] with t ht; exact hz_inv t ht)
    have hval : (exp (z s) / (z s + 2))⁻¹ = (z s + 2) * exp (-z s) := by
      rw [inv_div, div_eq_mul_inv, exp_neg]
    exact hval ▸ hinv_d
  have hbd : ∀ s ∈ I, |(z s + 2) * exp (-z s)| < 1 := fun s hs ↦ by
    have hzs := hz_mem s hs
    rw [abs_of_pos (mul_pos (by linarith [hzs.1]) (exp_pos _))]
    exact hz_eq ▸ hg_mono (hzs.2.le.trans hz_mem_m.2.le) hz_mem_m.2.le hzs.2
  obtain ⟨harc, hsol⟩ := build_f2_soliton_on_Iio hdz hbd
  let θ : ℝ → ℝ := fun s ↦ Real.arcsin ((z s + 2) * exp (-z s))
  let y : ℝ → ℝ := fun s ↦ ∫ r in (s_max - 1)..s, exp (z r) * cos (θ r)
  have hnh : ¬ ∃ z₀ : ℝ, ∀ s ∈ I, z s = z₀ := by
    rintro ⟨z₀, hz₀⟩
    linarith [hz_mono (show s_max - 2 ∈ I by simp [I]) (show s_max - 1 ∈ I by simp [I])
      (by linarith), hz₀ (s_max - 2) (by simp [I]), hz₀ (s_max - 1) (by simp [I])]
  have hlim_θ : Tendsto θ (𝓝[<] s_max) (𝓝 (Real.pi / 2)) := by
    have hcont_g : Continuous (fun w : ℝ ↦ Real.arcsin ((w + 2) * exp (-w))) :=
      Real.continuous_arcsin.comp hg_cont
    have hval : Real.arcsin ((z_max + 2) * exp (-z_max)) = Real.pi / 2 := by
      change Real.arcsin (g z_max) = Real.pi / 2; rw [hz_eq, Real.arcsin_one]
    have hcomp := (hcont_g.continuousAt (x := z_max)).tendsto.comp hlim_smax
    rwa [hval] at hcomp
  exact ⟨z_max, hz_mem_m, hz_eq, y, z, θ, harc, hsol, hnh, hz_mem, fun s hs ↦ (hz_inv s hs).symm,
    hlim_bot, hlim_smax, hlim_θ, fun _ _ _ _ hc hsub hsJ ha' hs' hext ↦
      not_extendable_f2_at_endpoint hdz hlim_smax
        (Or.inr ⟨hz_eq, by
          have hgt : (1 : ℝ) < exp (-z_max) := Real.one_lt_exp_iff.mpr (by linarith [hz_mem_m.2])
          linarith⟩)
        hc hsub hsJ ha' hs' hext⟩

/-! ### Part 2: Counterexample to Theorem 6.4(2) via Banach Fixed-Point Theorem -/

private def radR : ℝ := 1 / 10

private abbrev DomK : Type := Icc (-radR) radR

private def projK (t : ℝ) : ℝ := max (-radR) (min radR t)

private def clampHalf (x : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min (1 / 2) x)

private def sincInv (r : ℝ) : ℝ := if r = 0 then 1 else r / sin r

private def denomF (r w : ℝ) : ℝ := 1 - sin r + sincInv r * w * cos r

private def numF (r w : ℝ) : ℝ := sin r + r * w * cos r

private def rhsF (r w : ℝ) : ℝ := numF r w / denomF r w

private theorem projK_mem (t : ℝ) : projK t ∈ Icc (-radR) radR :=
  ⟨le_max_left _ _, max_le (by norm_num [radR]) (min_le_left _ _)⟩

private theorem projK_eq_of_mem {t : ℝ} (ht : t ∈ Icc (-radR) radR) : projK t = t := by
  dsimp only [projK]; rw [min_eq_right ht.2, max_eq_right ht.1]

private theorem continuous_projK : Continuous projK :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem abs_clampHalf_le (x : ℝ) : |clampHalf x| ≤ 1 / 2 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampHalf_eq_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : clampHalf x = x := by
  rw [abs_le] at hx; dsimp only [clampHalf]; rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem continuous_clampHalf : Continuous clampHalf :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem abs_clampHalf_sub_le (x y : ℝ) : |clampHalf x - clampHalf y| ≤ |x - y| := by
  have h1 : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c ↦ by
    rw [abs_le]; simp only [min_def]; split_ifs <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h2 : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c ↦ by
    rw [abs_le]; simp only [max_def]; split_ifs <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (h2 _ _ _).trans (h1 _ _ _)

private theorem sin_ge_nine_tenths_mul {r : ℝ} (h0 : 0 < r) (hr : r ≤ radR) :
    (9 / 10 : ℝ) * r < sin r := by
  have h1 := Real.sin_gt_sub_cube h0
  have hr2 : r ^ 2 ≤ 1 / 100 := by have : r ≤ 1 / 10 := hr; nlinarith
  have hcube : r ^ 3 / 6 ≤ (1 / 10 : ℝ) * r := by
    rw [show r ^ 3 = r * r ^ 2 by ring]; nlinarith
  linarith

private theorem sin_ne_zero_of_mem_K {r : ℝ} (hr : r ∈ Icc (-radR) radR) (h0 : r ≠ 0) :
    sin r ≠ 0 := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hsin := sin_ge_nine_tenths_mul (neg_pos.mpr hneg) (by linarith [hr.1])
    rw [sin_neg] at hsin; linarith
  · exact (lt_trans (by positivity) (sin_ge_nine_tenths_mul hpos hr.2)).ne'

private theorem sincInv_mul_sin {r : ℝ} (hr : r ∈ Icc (-radR) radR) :
    sincInv r * sin r = r := by
  by_cases h0 : r = 0
  · simp [sincInv, h0]
  · simp only [sincInv, h0, ↓reduceIte]; exact div_mul_cancel₀ r (sin_ne_zero_of_mem_K hr h0)

private theorem sincInv_bounds {r : ℝ} (hr : r ∈ Icc (-radR) radR) :
    1 ≤ sincInv r ∧ sincInv r ≤ 10 / 9 := by
  by_cases h0 : r = 0
  · simp [sincInv, h0]; norm_num
  · simp only [sincInv, h0, ↓reduceIte]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hpos' : 0 < -r := neg_pos.mpr hneg
      have hgt := sin_ge_nine_tenths_mul hpos' (by linarith [hr.1])
      have hsin_pos : 0 < sin (-r) := lt_trans (by positivity) hgt
      rw [show r / sin r = (-r) / sin (-r) by rw [sin_neg, neg_div, div_neg, neg_neg]]
      exact ⟨(one_le_div hsin_pos).mpr (Real.sin_le hpos'.le),
        (div_le_iff₀ hsin_pos).mpr (by linarith)⟩
    · have hgt := sin_ge_nine_tenths_mul hpos hr.2
      have hsin_pos : 0 < sin r := lt_trans (by positivity) hgt
      exact ⟨(one_le_div hsin_pos).mpr (Real.sin_le hpos.le),
        (div_le_iff₀ hsin_pos).mpr (by linarith)⟩

private theorem continuousOn_sincInv : ContinuousOn sincInv (Icc (-radR) radR) := by
  intro r hr
  by_cases h0 : r = 0
  · subst h0
    have hslope : Tendsto (fun t : ℝ ↦ sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hinv : Tendsto (fun t : ℝ ↦ (sin t / t)⁻¹) (𝓝[≠] 0) (𝓝 (1 : ℝ)) := by
      simpa using hslope.inv₀ one_ne_zero
    have hlim : Tendsto sincInv (𝓝[≠] 0) (𝓝 (sincInv 0)) := by
      simpa [sincInv] using hinv.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [sincInv, mem_compl_singleton_iff.mp ht, inv_div])
    exact (continuousAt_iff_punctured_nhds.mpr hlim).continuousWithinAt
  · have hcont : ContinuousAt (fun t : ℝ ↦ t / sin t) r :=
      continuousAt_id.div continuous_sin.continuousAt (sin_ne_zero_of_mem_K hr h0)
    have heq : sincInv =ᶠ[𝓝 r] fun t : ℝ ↦ t / sin t := by
      filter_upwards [isOpen_ne.mem_nhds h0] with t ht
      simp [sincInv, ht]
    exact (hcont.congr heq.symm).continuousWithinAt

private theorem denomF_bounds {r w : ℝ} (hr : r ∈ Icc (-radR) radR) (hw : |w| ≤ 1 / 2) :
    1 / 3 < denomF r w ∧ denomF r w < 2 := by
  have hR : radR = 1 / 10 := rfl
  have hsin := abs_le.mp ((Real.abs_sin_le_abs).trans (abs_le.mpr ⟨hr.1, hr.2⟩))
  have hq := sincInv_bounds hr
  have hprod : |sincInv r * w * cos r| ≤ 5 / 9 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hq.1])]
    have h1 := mul_le_mul hq.2 hw (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul h1 (Real.abs_cos_le_one r) (abs_nonneg _) (by norm_num)
    linarith
  have hprod' := abs_le.mp hprod
  dsimp only [denomF]; constructor <;> linarith

private theorem abs_rhsF_le {r w : ℝ} (hr : r ∈ Icc (-radR) radR) (hw : |w| ≤ 1 / 2) :
    |rhsF r w| ≤ 9 / 20 := by
  have hd := denomF_bounds hr hw
  have hdp : 0 < denomF r w := by linarith [hd.1]
  have hr_abs : |r| ≤ 1 / 10 := abs_le.mpr ⟨hr.1, hr.2⟩
  have hnum : |numF r w| ≤ 3 / 20 := by
    dsimp only [numF]
    have h1 := mul_le_mul hr_abs hw (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul h1 (Real.abs_cos_le_one r) (abs_nonneg _) (by norm_num)
    have h3 : |r * w * cos r| ≤ 1 / 20 := by rw [abs_mul, abs_mul]; linarith
    linarith [abs_add_le (sin r) (r * w * cos r), (Real.abs_sin_le_abs (x := r)).trans hr_abs]
  rw [rhsF, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  linarith [hd.1]

private theorem abs_rhsF_sub_le {r w₁ w₂ : ℝ} (hr : r ∈ Icc (-radR) radR)
    (hw₁ : |w₁| ≤ 1 / 2) (hw₂ : |w₂| ≤ 1 / 2) :
    |rhsF r w₁ - rhsF r w₂| ≤ (9 / 100 : ℝ) * |w₁ - w₂| := by
  have hd₁ := denomF_bounds hr hw₁
  have hd₂ := denomF_bounds hr hw₂
  have hdp₁ : 0 < denomF r w₁ := by linarith [hd₁.1]
  have hdp₂ : 0 < denomF r w₂ := by linarith [hd₂.1]
  have hdiff : rhsF r w₁ - rhsF r w₂ =
      -(w₁ - w₂) * r * sin r * cos r / (denomF r w₁ * denomF r w₂) := by
    dsimp only [rhsF]; rw [div_sub_div _ _ hdp₁.ne' hdp₂.ne']; congr 1
    dsimp only [numF, denomF]; linear_combination (w₂ - w₁) * cos r * sincInv_mul_sin hr
  have hdp : 0 < denomF r w₁ * denomF r w₂ := mul_pos hdp₁ hdp₂
  rw [hdiff, abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  have hr_abs : |r| ≤ 1 / 10 := abs_le.mpr ⟨hr.1, hr.2⟩
  have h1 := mul_le_mul hr_abs ((Real.abs_sin_le_abs).trans hr_abs) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul h1 (Real.abs_cos_le_one r) (abs_nonneg _) (by norm_num)
  have hnum : |-(w₁ - w₂) * r * sin r * cos r| ≤ (1 / 100 : ℝ) * |w₁ - w₂| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (w₁ - w₂))
    linarith
  have hden : (1 / 9 : ℝ) < denomF r w₁ * denomF r w₂ := by nlinarith [hd₁.1, hd₂.1]
  nlinarith [abs_nonneg (w₁ - w₂)]

private theorem continuous_contrIntegrand (w : C(DomK, ℝ)) :
    Continuous (fun p : DomK × ℝ ↦
      rhsF (projK (p.1.1 * p.2)) (clampHalf (w ⟨projK (p.1.1 * p.2), projK_mem _⟩))) := by
  have harg : Continuous (fun p : DomK × ℝ ↦ projK (p.1.1 * p.2)) :=
    continuous_projK.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  have hq : Continuous (fun p : DomK × ℝ ↦ sincInv (projK (p.1.1 * p.2))) :=
    continuousOn_sincInv.comp_continuous harg (fun _ ↦ projK_mem _)
  have hw : Continuous (fun p : DomK × ℝ ↦
      clampHalf (w ⟨projK (p.1.1 * p.2), projK_mem _⟩)) :=
    continuous_clampHalf.comp (w.continuous.comp (harg.subtype_mk (fun _ ↦ projK_mem _)))
  exact ((continuous_sin.comp harg).add ((harg.mul hw).mul (continuous_cos.comp harg))).div
    ((continuous_const.sub (continuous_sin.comp harg)).add
      ((hq.mul hw).mul (continuous_cos.comp harg)))
    (fun p ↦ by
      have h := (denomF_bounds (projK_mem (p.1.1 * p.2))
        (abs_clampHalf_le (w ⟨projK (p.1.1 * p.2), projK_mem _⟩))).1
      linarith)

/-- The global contraction operator `T : C(DomK, ℝ) → C(DomK, ℝ)` for the desingularized
integral equation `w(r) = ∫ ξ in 0..1, F(r ξ, w(r ξ))`. -/
private def contrOp (w : C(DomK, ℝ)) : C(DomK, ℝ) where
  toFun r := ∫ ξ in (0 : ℝ)..1,
    rhsF (projK (r.1 * ξ)) (clampHalf (w ⟨projK (r.1 * ξ), projK_mem _⟩))
  continuous_toFun :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_contrIntegrand w) 0 1

private theorem contractingWith_contrOp : ContractingWith (9 / 100 : ℝ≥0) contrOp := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  rw [ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro r
  rw [Real.dist_eq]
  dsimp only [contrOp, ContinuousMap.coe_mk]
  have hcont_f : ∀ w : C(DomK, ℝ), Continuous (fun ξ : ℝ ↦
      rhsF (projK (r.1 * ξ)) (clampHalf (w ⟨projK (r.1 * ξ), projK_mem _⟩))) := fun w ↦ by
    have harg : Continuous (fun ξ : ℝ ↦ projK (r.1 * ξ)) :=
      continuous_projK.comp (continuous_const.mul continuous_id)
    have hq : Continuous (fun ξ : ℝ ↦ sincInv (projK (r.1 * ξ))) :=
      continuousOn_sincInv.comp_continuous harg (fun _ ↦ projK_mem _)
    have hw : Continuous (fun ξ : ℝ ↦ clampHalf (w ⟨projK (r.1 * ξ), projK_mem _⟩)) :=
      continuous_clampHalf.comp (w.continuous.comp (harg.subtype_mk (fun _ ↦ projK_mem _)))
    exact ((continuous_sin.comp harg).add ((harg.mul hw).mul (continuous_cos.comp harg))).div
      ((continuous_const.sub (continuous_sin.comp harg)).add
        ((hq.mul hw).mul (continuous_cos.comp harg)))
      (fun ξ ↦ by
        have h := (denomF_bounds (projK_mem (r.1 * ξ))
          (abs_clampHalf_le (w ⟨projK (r.1 * ξ), projK_mem _⟩))).1
        linarith)
  rw [← intervalIntegral.integral_sub ((hcont_f w₁).intervalIntegrable 0 1)
    ((hcont_f w₂).intervalIntegrable 0 1)]
  have hpt : ∀ ξ ∈ uIoc (0 : ℝ) 1,
      ‖rhsF (projK (r.1 * ξ)) (clampHalf (w₁ ⟨projK (r.1 * ξ), projK_mem _⟩)) -
        rhsF (projK (r.1 * ξ)) (clampHalf (w₂ ⟨projK (r.1 * ξ), projK_mem _⟩))‖ ≤
        (9 / 100 : ℝ) * dist w₁ w₂ := fun ξ _ ↦ by
    rw [Real.norm_eq_abs]
    calc _ ≤ (9 / 100 : ℝ) * |clampHalf (w₁ ⟨projK (r.1 * ξ), projK_mem _⟩) -
          clampHalf (w₂ ⟨projK (r.1 * ξ), projK_mem _⟩)| :=
          abs_rhsF_sub_le (projK_mem _) (abs_clampHalf_le _) (abs_clampHalf_le _)
      _ ≤ (9 / 100 : ℝ) * |w₁ ⟨projK (r.1 * ξ), projK_mem _⟩ -
          w₂ ⟨projK (r.1 * ξ), projK_mem _⟩| :=
          mul_le_mul_of_nonneg_left (abs_clampHalf_sub_le _ _) (by norm_num)
      _ ≤ (9 / 100 : ℝ) * dist w₁ w₂ :=
          mul_le_mul_of_nonneg_left
            (by rw [← Real.dist_eq]; exact (ContinuousMap.dist_le dist_nonneg).mp le_rfl _)
            (by norm_num)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hnorm
  simpa using hnorm

/-- **Erratum 2 (Theorem 6.4(2), second sentence)**:
There exists `δ > 0` and a smooth `F₁`-invariant extrinsic `F₃`-soliton `(y, z, θ)` on
`I = Ioo (-δ) δ` with singular vertical-tangency initial data `y(0) = 0`, `z(0) = 0`,
`θ(0) = π/2`, `θ'(0) = -1` that is NOT the vertical line `y = 0` and is NOT a graph over the
`y`-axis (in fact there exist `s₁ < 0 < s₂` in `I` with `y(s₁) = y(s₂)` and `z(s₁) < z(s₂)`). -/
theorem erratum_thm64_non_graph_extrinsic_f3_soliton :
    ∃ δ : ℝ, 0 < δ ∧
      let I : Set ℝ := Ioo (-δ) δ
      ∃ y z θ : ℝ → ℝ,
        IsF1ArcLengthOn I y z θ ∧
        IsExtrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ) ∧
        y 0 = 0 ∧ z 0 = 0 ∧ θ 0 = Real.pi / 2 ∧ deriv θ 0 = -1 ∧
        (¬ ∀ s ∈ I, y s = 0) ∧
        (¬ Function.Injective (fun s : I ↦ y s)) ∧
        (∃ s₁ ∈ I, ∃ s₂ ∈ I, s₁ < 0 ∧ 0 < s₂ ∧ y s₁ = y s₂ ∧ z s₁ < z s₂) := by
  have hR_pos : (0 : ℝ) < radR := by norm_num [radR]
  -- Step 1: Obtain the fixed point `w : C(DomK, ℝ)` of `contrOp`.
  obtain ⟨w, hw_fix, _, _⟩ :=
    contractingWith_contrOp.exists_fixedPoint (0 : C(DomK, ℝ)) (edist_ne_top _ _)
  let wExt : ℝ → ℝ := fun t ↦ w ⟨projK t, projK_mem t⟩
  have hwExt_cont : Continuous wExt :=
    w.continuous.comp (continuous_projK.subtype_mk projK_mem)
  have hw_bound : ∀ r : DomK, |w r| ≤ 1 / 2 := fun r ↦ by
    have heq : w r = contrOp w r := congrArg (fun f : C(DomK, ℝ) ↦ f r) hw_fix.symm
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun ξ ↦ rhsF (projK (r.1 * ξ)) (clampHalf (w ⟨projK (r.1 * ξ), projK_mem _⟩)))
      (C := 9 / 20) (fun ξ _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_rhsF_le (projK_mem _) (abs_clampHalf_le _))
    rw [Real.norm_eq_abs] at hnorm
    have h920 : |contrOp w r| ≤ 9 / 20 := by simpa [contrOp] using hnorm
    linarith [heq ▸ h920]
  have hwExt_bound : ∀ t : ℝ, |wExt t| ≤ 1 / 2 := fun t ↦ hw_bound ⟨projK t, projK_mem t⟩
  have hwExt_eq : ∀ r ∈ Icc (-radR) radR,
      wExt r = ∫ ξ in (0 : ℝ)..1, rhsF (r * ξ) (wExt (r * ξ)) := fun r hr ↦ by
    have heq : w ⟨r, hr⟩ = contrOp w ⟨r, hr⟩ :=
      congrArg (fun f : C(DomK, ℝ) ↦ f ⟨r, hr⟩) hw_fix.symm
    have hleft : wExt r = w ⟨r, hr⟩ := by
      dsimp only [wExt]; congr 1; exact Subtype.ext (projK_eq_of_mem hr)
    rw [hleft, heq]; dsimp only [contrOp, ContinuousMap.coe_mk]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ
    have hmul : r * ξ ∈ Icc (-radR) radR := abs_le.mp (by
      rw [abs_mul, abs_of_nonneg hξ.1]
      linarith [mul_le_mul (abs_le.mpr ⟨hr.1, hr.2⟩) hξ.2 hξ.1 hR_pos.le])
    rw [clampHalf_eq_of_abs_le (hw_bound _)]; dsimp only [wExt]
    congr 1; exact projK_eq_of_mem hmul
  -- Step 2: `u(r) := r * wExt r = ∫₀ʳ rhsF(t, wExt t) dt`, smooth on `(-R, R)`, positive near 0.
  let u : ℝ → ℝ := fun r ↦ r * wExt r
  have hden_cont : ContinuousOn (fun t ↦ denomF t (wExt t)) (Icc (-radR) radR) :=
    (continuous_const.continuousOn.sub continuous_sin.continuousOn).add
      ((continuousOn_sincInv.mul hwExt_cont.continuousOn).mul continuous_cos.continuousOn)
  have hF_cont : ContinuousOn (fun t ↦ rhsF t (wExt t)) (Icc (-radR) radR) :=
    (continuous_sin.continuousOn.add ((continuous_id.continuousOn.mul
      hwExt_cont.continuousOn).mul continuous_cos.continuousOn)).div hden_cont
      (fun t ht ↦ by linarith [(denomF_bounds ht (hwExt_bound t)).1])
  have hu_int : ∀ r ∈ Icc (-radR) radR, u r = ∫ t in (0 : ℝ)..r, rhsF t (wExt t) := fun r hr ↦ by
    dsimp only [u]; rw [hwExt_eq r hr]
    simpa [smul_eq_mul, mul_zero, mul_one] using intervalIntegral.smul_integral_comp_mul_left
      (f := fun t ↦ rhsF t (wExt t)) (a := (0 : ℝ)) (b := (1 : ℝ)) r
  have hu_deriv : ∀ r ∈ Ioo (-radR) radR, HasDerivAt u (rhsF r (wExt r)) r := fun r hr ↦
    (hasDerivAt_intervalIntegral_of_continuousOn isOpen_Ioo (convex_Ioo (-radR) radR)
      ⟨by linarith, hR_pos⟩ hr (hF_cont.mono Ioo_subset_Icc_self)).congr_of_eventuallyEq
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
        exact hu_int x (Ioo_subset_Icc_self hx))
  have hw0 : wExt 0 = 0 := by
    rw [hwExt_eq 0 ⟨by linarith, hR_pos.le⟩]; simp [rhsF, numF]
  have hu0 : u 0 = 0 := by simp [u]
  obtain ⟨r₀', hr₀'_pos, hr₀'_bd⟩ :=
    Metric.continuousAt_iff.mp (hwExt_cont.continuousAt (x := 0)) (1 / 4) (by norm_num)
  let r₀ : ℝ := min (r₀' / 2) (radR / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_lt_R : r₀ < radR := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hw_small : ∀ r ∈ Ioo (-r₀) r₀, |wExt r| ≤ 1 / 4 := fun r hr ↦ by
    have h := hr₀'_bd (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hr.1, min_le_left (r₀' / 2) (radR / 2)],
        by linarith [hr.2, min_le_left (r₀' / 2) (radR / 2)]⟩)
    rw [hw0, Real.dist_eq, sub_zero] at h; exact h.le
  have hu_pos : ∀ r ∈ Ioo (-r₀) r₀, r ≠ 0 → 0 < u r := by
    intro r hr hne
    have hsub : Ioo (-r₀) r₀ ⊆ Ioo (-radR) radR :=
      fun _ ht ↦ ⟨by linarith [ht.1, hr₀_lt_R], by linarith [ht.2, hr₀_lt_R]⟩
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hanti : StrictAntiOn u (Icc r 0) := strictAntiOn_of_deriv_neg (convex_Icc r 0)
        (fun t ht ↦ (hu_deriv t (hsub ⟨by linarith [hr.1, ht.1],
          by linarith [ht.2, hr₀_pos]⟩)).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_in : t ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1, ht.1], by linarith [ht.2, hr₀_pos]⟩
          rw [(hu_deriv t (hsub ht_in)).deriv]
          have hd := (denomF_bounds (Ioo_subset_Icc_self (hsub ht_in)) (hwExt_bound t)).1
          have ht_neg : 0 < -t := neg_pos.mpr ht.2
          have hsin := sin_ge_nine_tenths_mul ht_neg (by linarith [hr.1, ht.1, hr₀_lt_R])
          rw [sin_neg] at hsin
          have hprod : |t * wExt t * cos t| ≤ (1 / 4 : ℝ) * (-t) := by
            rw [abs_mul, abs_mul, abs_of_neg ht.2]
            have h1 := mul_le_mul_of_nonneg_left (hw_small t ht_in) ht_neg.le
            have h2 := mul_le_mul h1 (Real.abs_cos_le_one t) (abs_nonneg _)
              (mul_nonneg ht_neg.le (by norm_num))
            linarith
          exact div_neg_of_neg_of_pos
            (show numF t (wExt t) < 0 by
              dsimp only [numF]; linarith [(abs_le.mp hprod).2, hsin, ht_neg])
            (by linarith)
      exact hu0 ▸ hanti (left_mem_Icc.mpr hneg.le) (right_mem_Icc.mpr hneg.le) hneg
    · have hmono : StrictMonoOn u (Icc 0 r) := strictMonoOn_of_deriv_pos (convex_Icc 0 r)
        (fun t ht ↦ (hu_deriv t (hsub ⟨by linarith [ht.1, hr₀_pos],
          by linarith [ht.2, hr.2]⟩)).continuousAt.continuousWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_in : t ∈ Ioo (-r₀) r₀ := ⟨by linarith [ht.1, hr₀_pos], by linarith [ht.2, hr.2]⟩
          rw [(hu_deriv t (hsub ht_in)).deriv]
          have hd := (denomF_bounds (Ioo_subset_Icc_self (hsub ht_in)) (hwExt_bound t)).1
          have hsin := sin_ge_nine_tenths_mul ht.1 (by linarith [ht.2, hr.2, hr₀_lt_R])
          have hprod : |t * wExt t * cos t| ≤ (1 / 4 : ℝ) * t := by
            rw [abs_mul, abs_mul, abs_of_pos ht.1]
            have h1 := mul_le_mul_of_nonneg_left (hw_small t ht_in) ht.1.le
            have h2 := mul_le_mul h1 (Real.abs_cos_le_one t) (abs_nonneg _)
              (mul_nonneg ht.1.le (by norm_num))
            linarith
          exact div_pos
            (show 0 < numF t (wExt t) by
              dsimp only [numF]; linarith [(abs_le.mp hprod).1, hsin, ht.1])
            (by linarith)
      exact hu0 ▸ hmono (left_mem_Icc.mpr hpos.le) (right_mem_Icc.mpr hpos.le) hpos
  -- Step 3: Arc-length map `S(r) = -∫₀ʳ D(t, wExt t)⁻¹ dt` on `[-r₁, r₁]`.
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < r₀ := by dsimp only [r₁]; linarith
  have hD_inv_cont : ContinuousOn (fun t ↦ (denomF t (wExt t))⁻¹) (Icc (-radR) radR) :=
    hden_cont.inv₀ fun t ht ↦ by linarith [(denomF_bounds ht (hwExt_bound t)).1]
  let S : ℝ → ℝ := fun r ↦ -∫ t in (0 : ℝ)..r, (denomF t (wExt t))⁻¹
  have hS0 : S 0 = 0 := by simp [S]
  have hS_deriv : ∀ r ∈ Ioo (-radR) radR, HasDerivAt S (-(denomF r (wExt r))⁻¹) r := fun r hr ↦
    (hasDerivAt_intervalIntegral_of_continuousOn isOpen_Ioo (convex_Ioo (-radR) radR)
      ⟨by linarith, hR_pos⟩ hr (hD_inv_cont.mono Ioo_subset_Icc_self)).neg
  have hIcc_r₁_sub : Icc (-r₁) r₁ ⊆ Ioo (-radR) radR := fun _ ht ↦
    ⟨by linarith [ht.1, hr₁_lt, hr₀_lt_R], by linarith [ht.2, hr₁_lt, hr₀_lt_R]⟩
  have hS_anti : StrictAntiOn S (Icc (-r₁) r₁) := strictAntiOn_of_deriv_neg (convex_Icc (-r₁) r₁)
    (fun t ht ↦ (hS_deriv t (hIcc_r₁_sub ht)).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have ht' := hIcc_r₁_sub (interior_subset ht)
      rw [(hS_deriv t ht').deriv]
      have hd := (denomF_bounds (Ioo_subset_Icc_self ht') (hwExt_bound t)).1
      exact neg_lt_zero.mpr (inv_pos.mpr (by linarith))
  have hS_left_neg : S r₁ < 0 :=
    hS0 ▸ hS_anti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ hr₁_pos
  have hS_right_pos : 0 < S (-r₁) :=
    hS0 ▸ hS_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  let δ : ℝ := min (-S r₁) (S (-r₁))
  have hδ_pos : 0 < δ := lt_min (by linarith) hS_right_pos
  let I : Set ℝ := Ioo (-δ) δ
  have hS_surj : ∀ s : ℝ, ∃ r : ℝ, s ∈ I → r ∈ Ioo (-r₁) r₁ ∧ S r = s := by
    intro s
    by_cases hs : s ∈ I
    · have hs_mem : s ∈ Icc (S r₁) (S (-r₁)) :=
        ⟨by linarith [hs.1, min_le_left (-S r₁) (S (-r₁))],
          by linarith [hs.2, min_le_right (-S r₁) (S (-r₁))]⟩
      obtain ⟨r, hr_icc, hrs⟩ := intermediate_value_Icc' (by linarith)
        (fun t ht ↦ (hS_deriv t (hIcc_r₁_sub ht)).continuousAt.continuousWithinAt) hs_mem
      have hr_oo : r ∈ Ioo (-r₁) r₁ :=
        ⟨lt_of_le_of_ne hr_icc.1 (fun h ↦ by
            rw [← h] at hrs; linarith [hs.2, min_le_right (-S r₁) (S (-r₁))]),
          lt_of_le_of_ne hr_icc.2 (fun h ↦ by
            rw [h] at hrs; linarith [hs.1, min_le_left (-S r₁) (S (-r₁))])⟩
      exact ⟨r, fun _ ↦ ⟨hr_oo, hrs⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose rFun hrFun_spec using hS_surj
  have hrFun_mem : ∀ s ∈ I, rFun s ∈ Ioo (-r₁) r₁ := fun s hs ↦ (hrFun_spec s hs).1
  have hrFun_inv : ∀ s ∈ I, S (rFun s) = s := fun s hs ↦ (hrFun_spec s hs).2
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hδ_pos⟩
  have hrFun0 : rFun 0 = 0 := hS_anti.injOn (Ioo_subset_Icc_self (hrFun_mem 0 h0I))
    ⟨by linarith, by linarith⟩ (by rw [hrFun_inv 0 h0I, hS0])
  obtain ⟨hrFun_anti, hrFun_contAt⟩ := strictAnti_continuousAt_inv_of_strictAntiOn isOpen_Ioo
    (hS_anti.mono Ioo_subset_Icc_self) hrFun_mem hrFun_inv
  have hrFun_deriv : ∀ s ∈ I, HasDerivAt rFun (-denomF (rFun s) (wExt (rFun s))) s := by
    intro s hs
    have hrs_R := hIcc_r₁_sub (Ioo_subset_Icc_self (hrFun_mem s hs))
    have hd_pos : 0 < denomF (rFun s) (wExt (rFun s)) := by
      have h := (denomF_bounds (Ioo_subset_Icc_self hrs_R) (hwExt_bound (rFun s))).1; linarith
    have hinv_d := (hS_deriv (rFun s) hrs_R).of_local_left_inverse (hrFun_contAt s hs)
      (neg_ne_zero.mpr (inv_ne_zero hd_pos.ne'))
      (by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; exact hrFun_inv t ht)
    exact (by rw [inv_neg, inv_inv] : (-(denomF (rFun s) (wExt (rFun s)))⁻¹)⁻¹ = _) ▸ hinv_d
  -- Step 4: Define `(θ, z, y)` on `I = Ioo (-δ) δ` and verify all properties.
  let θ : ℝ → ℝ := fun s ↦ rFun s + Real.pi / 2
  let z : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, sin (θ τ)
  let y : ℝ → ℝ := fun s ↦ u (rFun s) * exp (z s)
  have hθ_deriv : ∀ s ∈ I, HasDerivAt θ (-denomF (rFun s) (wExt (rFun s))) s := fun s hs ↦
    (hrFun_deriv s hs).add_const (Real.pi / 2)
  have hz_deriv : ∀ s ∈ I, HasDerivAt z (sin (θ s)) s := fun s hs ↦
    hasDerivAt_intervalIntegral_of_continuousOn isOpen_Ioo (convex_Ioo (-δ) δ) h0I hs
      (continuous_sin.comp_continuousOn fun t ht ↦
        (hθ_deriv t ht).continuousAt.continuousWithinAt)
  have hy_deriv : ∀ s ∈ I, HasDerivAt y (exp (z s) * cos (θ s)) s := fun s hs ↦ by
    have hrs_R := hIcc_r₁_sub (Ioo_subset_Icc_self (hrFun_mem s hs))
    have hDne : denomF (rFun s) (wExt (rFun s)) ≠ 0 := by
      have h := (denomF_bounds (Ioo_subset_Icc_self hrs_R) (hwExt_bound (rFun s))).1; linarith
    have hval : rhsF (rFun s) (wExt (rFun s)) * -denomF (rFun s) (wExt (rFun s)) * exp (z s) +
        u (rFun s) * (exp (z s) * sin (θ s)) = exp (z s) * cos (θ s) := by
      rw [Real.sin_add_pi_div_two (rFun s), Real.cos_add_pi_div_two (rFun s)]
      dsimp only [rhsF, numF, u]; field_simp [hDne]; ring
    exact hval ▸ ((hu_deriv (rFun s) hrs_R).comp s (hrFun_deriv s hs)).mul (hz_deriv s hs).exp
  have harc : IsF1ArcLengthOn I y z θ :=
    (isF1ArcLengthOn_iff _ _ _ _).mpr
      ⟨isOpen_Ioo, hy_deriv, hz_deriv, fun s hs ↦ (hθ_deriv s hs).differentiableAt⟩
  have hsol : IsExtrinsicSoliton (psiF1 y z) F₃ (I ×ˢ univ) := by
    rw [isExtrinsicSoliton_iff]
    intro p hp
    have hs : p.1 ∈ I := hp.1
    rw [(cor_f1_arclength_gaussCurvature harc hs p.2).1,
      (lemma_inner_normal_f1_inv harc hs p.2).2.2, (hθ_deriv p.1 hs).deriv,
      Real.sin_add_pi_div_two (rFun p.1), Real.cos_add_pi_div_two (rFun p.1)]
    have hrs_K : rFun p.1 ∈ Icc (-radR) radR :=
      Ioo_subset_Icc_self (hIcc_r₁_sub (Ioo_subset_Icc_self (hrFun_mem p.1 hs)))
    have hexp : exp (z p.1) * exp (-z p.1) = 1 := by rw [← exp_add]; simp
    dsimp only [denomF, y, u]
    linear_combination
      -(wExt (rFun p.1) * cos (rFun p.1) * sincInv_mul_sin hrs_K) +
      rFun p.1 * wExt (rFun p.1) * cos (rFun p.1) * hexp
  have hy0 : y 0 = 0 := by simp [y, hrFun0, hu0]
  have hdθ0 : deriv θ 0 = -1 := by rw [(hθ_deriv 0 h0I).deriv, hrFun0, hw0]; simp [denomF]
  have hy_pos : ∀ s ∈ I, s ≠ 0 → 0 < y s := fun s hs hne ↦
    mul_pos (hu_pos (rFun s) ⟨by linarith [(hrFun_mem s hs).1, hr₁_lt],
        by linarith [(hrFun_mem s hs).2, hr₁_lt]⟩
      (fun h0 ↦ hne (hrFun_anti.injOn hs h0I (by rw [h0, hrFun0])))) (exp_pos _)
  have hm_mem : -δ / 2 ∈ I := ⟨by linarith, by linarith⟩
  have hp_mem : δ / 2 ∈ I := ⟨by linarith, by linarith⟩
  have hym : 0 < y (-δ / 2) := hy_pos (-δ / 2) hm_mem (by linarith)
  have hyp : 0 < y (δ / 2) := hy_pos (δ / 2) hp_mem (by linarith)
  let v : ℝ := min (y (-δ / 2)) (y (δ / 2)) / 2
  have hv_pos : 0 < v := by positivity
  have hy_cont : ContinuousOn y I := fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
  have hsub_l : Icc (-δ / 2) 0 ⊆ I := fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub_r : Icc 0 (δ / 2) ⊆ I := fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨s₁, hs₁_icc, hs₁_eq⟩ := intermediate_value_Icc' (by linarith : -δ / 2 ≤ 0)
    (hy_cont.mono hsub_l) (show v ∈ Icc (y 0) (y (-δ / 2)) by
      rw [hy0]; refine ⟨hv_pos.le, ?_⟩
      dsimp only [v]; linarith [min_le_left (y (-δ / 2)) (y (δ / 2))])
  obtain ⟨s₂, hs₂_icc, hs₂_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ δ / 2)
    (hy_cont.mono hsub_r) (show v ∈ Icc (y 0) (y (δ / 2)) by
      rw [hy0]; refine ⟨hv_pos.le, ?_⟩
      dsimp only [v]; linarith [min_le_right (y (-δ / 2)) (y (δ / 2))])
  have hs₁_neg : s₁ < 0 := lt_of_le_of_ne hs₁_icc.2 (fun h ↦ by rw [h, hy0] at hs₁_eq; linarith)
  have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂_icc.1 (fun h ↦ by rw [← h, hy0] at hs₂_eq; linarith)
  have hs₁I : s₁ ∈ I := hsub_l hs₁_icc
  have hs₂I : s₂ ∈ I := hsub_r hs₂_icc
  have hz_mono : StrictMonoOn z I := strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    (fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Ioo] at hs
      rw [(hz_deriv s hs).deriv, Real.sin_add_pi_div_two (rFun s)]
      have h1 := hIcc_r₁_sub (Ioo_subset_Icc_self (hrFun_mem s hs))
      have hpi : radR < Real.pi / 2 := by
        have := Real.two_le_pi; have : radR = 1 / 10 := rfl; linarith
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1], by linarith [h1.2]⟩
  exact ⟨δ, hδ_pos, y, z, θ, harc, hsol, hy0, by simp [z], by simp [θ, hrFun0], hdθ0,
    fun hall ↦ by linarith [hyp, hall (δ / 2) hp_mem],
    fun hinj ↦ by
      have : s₁ = s₂ := congrArg Subtype.val (hinj (a₁ := ⟨s₁, hs₁I⟩) (a₂ := ⟨s₂, hs₂I⟩)
        (by dsimp; linarith))
      linarith,
    ⟨s₁, hs₁I, s₂, hs₂I, hs₁_neg, hs₂_pos, by linarith, hz_mono hs₁I hs₂I (by linarith)⟩⟩

/-! ### Erratum 3: Theorem 5.5(4), intermediate proof step (`w(s) ≥ w(0) e^{-s}`) -/

/-- **Erratum 3 (Theorem 5.5(4), proof step)**: In the proof of Theorem 5.5(4), the paper deduces
`w(s) ≥ w(0) e^{-s}` for `s < 0` from `w'/w ≥ -1` (where `w(s) = e^{-z(s)}`). Integrating
`w'/w ≥ -1` over `[s, 0]` (`s < 0`) reverses the inequality to `w(s) ≤ w(0) e^{-s}`; in fact,
since `cos θ ≠ 0` gives `z' = sin θ < 1`, the function `s ↦ s - z(s)` is strictly increasing, so
strict inequality `w(s) < w(0) e^{-s}` holds for every `s < 0` on every `F₁`-invariant extrinsic
`F₂`-soliton defined on `(-∞, 0]`, and such maximal solutions exist for every initial condition. -/
theorem erratum_thm55_proof_step_w_bound :
    (∀ {I : Set ℝ} {y z θ : ℝ → ℝ}, Convex ℝ I → Iic 0 ⊆ I →
      IsF1ArcLengthOn I y z θ → IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) →
      ∀ s < 0, exp (-z s) < exp (-z 0) * exp (-s)) ∧
    (∃ (s₁ : ℝ) (y z θ : ℝ → ℝ), 0 < s₁ ∧
      IsF1ArcLengthOn (Iio s₁) y z θ ∧ IsExtrinsicSoliton (psiF1 y z) F₂ (Iio s₁ ×ˢ univ) ∧
      θ 0 = 0 ∧ ∀ s < 0, exp (-z s) < exp (-z 0) * exp (-s)) := by
  have hmain : ∀ {I : Set ℝ} {y z θ : ℝ → ℝ}, Convex ℝ I → Iic 0 ⊆ I →
      IsF1ArcLengthOn I y z θ → IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) →
      ∀ s < 0, exp (-z s) < exp (-z 0) * exp (-s) := by
    intro I y z θ hconv hsub harc hsol s hs
    obtain ⟨_, _, hz_d, _⟩ := (isF1ArcLengthOn_iff _ _ _ _).mp harc
    have hcos_ne : ∀ τ ∈ I, cos (θ τ) ≠ 0 := by
      intro τ hτ h0
      have heq := ((prop_f1_inv_f2_soliton_iff harc).1.mp hsol) τ hτ
      rw [h0, mul_zero, zero_pow two_ne_zero, add_zero] at heq
      have hsin : sin (θ τ) = 0 :=
        mul_eq_zero.mp heq.symm |>.resolve_right (exp_pos _).ne'
      have h1 := sin_sq_add_cos_sq (θ τ)
      rw [hsin, h0] at h1
      norm_num at h1
    have hmono : StrictMonoOn (fun τ ↦ τ - z τ) I :=
      strictMonoOn_of_deriv_pos hconv
        (fun τ hτ ↦ (continuousAt_id.sub (hz_d τ hτ).continuousAt).continuousWithinAt)
        fun τ hτ ↦ by
          have hτI : τ ∈ I := interior_subset hτ
          have hd : HasDerivAt (fun r ↦ r - z r) (1 - sin (θ τ)) τ :=
            (hasDerivAt_id' τ).sub (hz_d τ hτI)
          rw [hd.deriv]
          have hsq : sin (θ τ) ^ 2 < 1 := by
            have := sin_sq_add_cos_sq (θ τ)
            have hcpos : 0 < cos (θ τ) ^ 2 := sq_pos_of_ne_zero (hcos_ne τ hτI)
            linarith
          have hsin_lt : sin (θ τ) < 1 := by nlinarith
          linarith
    have hlt := hmono (hsub hs.le) (hsub le_rfl) hs
    rw [← exp_add]
    exact exp_lt_exp.mpr (by linarith)
  refine ⟨hmain, ?_⟩
  obtain ⟨s₁, _, y, z, θ, hs₁, _, harc, hsol, _, _, hθ0, _⟩ :=
    exists_maximal_f1_inv_f2_extrinsic_soliton 0 0
  exact ⟨s₁, y, z, θ, hs₁, harc, hsol, hθ0,
    hmain (convex_Iio s₁) (fun s hs ↦ lt_of_le_of_lt hs hs₁) harc hsol⟩

end Papers.arxiv_2605_17097

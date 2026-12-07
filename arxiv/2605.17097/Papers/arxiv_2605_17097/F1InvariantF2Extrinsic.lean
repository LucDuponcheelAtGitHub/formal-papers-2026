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
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-!
# `F₁`-Invariant Extrinsic `F₂`-Solitons in `Sol` (Section 5, Extrinsic Part)

This module formalizes the first part of Section 5 of Belli–López (`arXiv:2605.17097`),
covering `F₁`-invariant `F₂`-solitons in `Sol` and the complete geometric analysis of the
extrinsic case under standard Lean axioms:

* **Proposition 5.1** (`prop_f1_inv_f2_soliton_iff`): characterization of extrinsic and intrinsic
  `F₁`-invariant `F₂`-solitons by the ODEs Eqs. (17) and (18).
* **Theorem 5.2** (`thm_f1_inv_f2_soliton_const_angle_extrinsic`,
  `thm_f1_inv_f2_soliton_const_angle_intrinsic`): constant-angle classification (no extrinsic
  soliton; only horizontal planes `z = z₀` in the intrinsic case).
* **Theorem 5.3** (`thm_f1_inv_f2_soliton_linear_angle_extrinsic`,
  `thm_f1_inv_f2_soliton_linear_angle_intrinsic`): nonexistence for nonconstant linear angle
  `θ'(s) = c ≠ 0` in both extrinsic and intrinsic cases.
* **Theorem 5.4** (`thm_f1_inv_f2_extrinsic_graph_and_lambertW`): global graph property over the
  `y`-axis, second-order height ODE Eq. (20), exact first integral, Lambert `W` branch
  representations (`W₀` and `W₋₁`), implicit integral Eq. (19), and `y(s)` integral formula.
* **Dynamical system Eq. (22) & Theorem 5.5** (`fase1Field`, `fase1Field_eq_zero_iff`,
  `fase1Jacobian`, `fase1Jacobian_equilibria_saddle`, `thm_f1_inv_f2_extrinsic_horizontal_tangent`,
  `exists_maximal_f1_inv_f2_extrinsic_soliton`): equilibrium and saddle analysis at `(±1, 0)`,
  geometric properties of solutions with horizontal tangent `θ(0) = 0` (strict global maximum,
  finite positive blowup with vertical velocity, infinite descent with slope-`1` asymptote for
  `s → -∞`), and existence of the maximal solution on `(-∞, s₁)`.
* **Remark 5.6** (`remark_f1_inv_f2_extrinsic_no_horiz_tangent`): positive-velocity trajectories on
  `[0, ∞)` satisfy `w → 0` monotonically.
-/

public section

noncomputable section

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped Manifold ContDiff

namespace Papers.arxiv_2605_17097

/-! ### Elementary calculus helpers -/

private theorem deriv_eq_zero_of_const_on_open {I : Set ℝ} {f : ℝ → ℝ} {c s : ℝ}
    (hopen : IsOpen I) (hs : s ∈ I) (hf : ∀ t ∈ I, f t = c) : deriv f s = 0 := by
  have heq : f =ᶠ[𝓝 s] fun _ ↦ c := Filter.eventually_of_mem (hopen.mem_nhds hs) hf
  rw [heq.deriv_eq, deriv_const]

private theorem monotoneOn_of_hasDerivAt_nonneg {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : Convex ℝ I) (hf : ∀ s ∈ I, HasDerivAt f (f' s) s)
    (hnn : ∀ s ∈ interior I, 0 ≤ f' s) : MonotoneOn f I :=
  monotoneOn_of_deriv_nonneg hconv
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hf s (interior_subset hs)).deriv]; exact hnn s hs)

private theorem antitoneOn_of_hasDerivAt_nonpos {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : Convex ℝ I) (hf : ∀ s ∈ I, HasDerivAt f (f' s) s)
    (hnp : ∀ s ∈ interior I, f' s ≤ 0) : AntitoneOn f I :=
  antitoneOn_of_deriv_nonpos hconv
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hf s (interior_subset hs)).deriv]; exact hnp s hs)

private theorem is_const_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hconv : Convex ℝ I) (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  have hm := monotoneOn_of_hasDerivAt_nonneg hconv hf (fun _ _ ↦ le_rfl)
  have ha := antitoneOn_of_hasDerivAt_nonpos hconv hf (fun _ _ ↦ le_rfl)
  rcases le_total s t with hst | hts
  · exact le_antisymm (hm hs ht hst) (ha hs ht hst)
  · exact le_antisymm (ha ht hs hts) (hm ht hs hts)

private theorem strictAntiOn_of_hasDerivAt_neg {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : Convex ℝ I) (hf : ∀ s ∈ I, HasDerivAt f (f' s) s)
    (hneg : ∀ s ∈ interior I, f' s < 0) : StrictAntiOn f I :=
  strictAntiOn_of_deriv_neg hconv
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by rw [(hf s (interior_subset hs)).deriv]; exact hneg s hs)

private theorem hasDerivAt_integral_of_continuousOn_open {I : Set ℝ} {f : ℝ → ℝ} {a s : ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (ha : a ∈ I) (hs : s ∈ I)
    (hf : ContinuousOn f I) :
    HasDerivAt (fun t ↦ ∫ τ in a..t, f τ) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hconv.ordConnected.uIcc_subset ha hs)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hopen s hs)
    (hf.continuousAt (hopen.mem_nhds hs))

private theorem tendsto_sInf_of_antitoneOn_Ioo {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hanti : AntitoneOn f (Ioo a b)) (hbdd : ∀ s ∈ Ioo a b, m ≤ f s) :
    Tendsto f (𝓝[<] b) (𝓝 (sInf (f '' Ioo a b))) := by
  have hne : (f '' Ioo a b).Nonempty := ⟨f ((a + b) / 2), (a + b) / 2,
    ⟨by linarith, by linarith⟩, rfl⟩
  have hB : BddBelow (f '' Ioo a b) := ⟨m, by rintro _ ⟨s, hs, rfl⟩; exact hbdd s hs⟩
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hab] with s hs
    exact lt_of_lt_of_le hc (csInf_le hB ⟨s, hs, rfl⟩)
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
    exact lt_of_le_of_lt (hanti hs₀ ⟨hs₀.1.trans hs.1, hs.2⟩ hs.1.le) hlt

private theorem tendsto_sInf_of_monotoneOn_Iic {f : ℝ → ℝ} {a : ℝ}
    (hmono : MonotoneOn f (Iic a)) (hB : BddBelow (f '' Iic a)) :
    Tendsto f atBot (𝓝 (sInf (f '' Iic a))) := by
  have hne : (f '' Iic a).Nonempty := ⟨f a, a, le_rfl, rfl⟩
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_le_atBot a] with s hs
    exact lt_of_lt_of_le hc (csInf_le hB ⟨s, hs, rfl⟩)
  · obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [eventually_le_atBot t] with s hs
    exact lt_of_le_of_lt (hmono (hs.trans ht) ht hs) hlt

private theorem lt_const_on_Icc_of_right_barrier {f f' : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hb : f b < c)
    (hbar : ∀ t ∈ Icc a b, f t = c → 0 < f' t) : ∀ t ∈ Icc a b, f t < c := by
  intro s hs
  by_contra hge; push Not at hge
  set S := {t ∈ Icc s b | c ≤ f t}
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  set t₀ := sSup S
  have hcont : ContinuousOn f (Icc s b) := fun t ht ↦
    (hf t ⟨hs.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
  have ht₀_in : t₀ ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
      ⟨s, ⟨le_rfl, hs.2⟩, hge⟩ hS_bdd
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_in.1.2 fun heq ↦ by
    have := ht₀_in.2; rw [heq] at this; linarith
  have hlt_right : ∀ t ∈ Ioo t₀ b, f t < c := fun t ht ↦ by
    by_contra hge'; push Not at hge'
    exact not_lt.mpr (le_csSup hS_bdd ⟨⟨ht₀_in.1.1.trans ht.1.le, ht.2.le⟩, hge'⟩) ht.1
  have hft₀ : f t₀ = c := le_antisymm
    (le_of_tendsto ((hf t₀ ⟨hs.1.trans ht₀_in.1.1, ht₀_in.1.2⟩).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (by
        filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht; exact (hlt_right t ht).le))
    ht₀_in.2
  have hle0 : f' t₀ ≤ 0 := by
    apply le_of_tendsto (hf t₀ ⟨hs.1.trans ht₀_in.1.1, ht₀_in.1.2⟩).tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₀_lt)] with h hh
    rw [smul_eq_mul, ← div_eq_inv_mul, hft₀]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hlt_right (t₀ + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩).le) hh.1.le
  linarith [hbar t₀ ⟨hs.1.trans ht₀_in.1.1, ht₀_in.1.2⟩ hft₀]

/-! ### Proposition 5.1: ODE characterization of `F₁`-invariant `F₂`-solitons -/

/-- **Proposition 5.1**: An `F₁`-invariant surface generated by an arc-length curve `(y, z, θ)` on
an open set `I` is an extrinsic (resp. intrinsic) `F₂`-soliton iff `θ` and `z` satisfy
`θ' cos θ + cos² θ = sin θ e^{-z}` (resp. `θ' cos θ + sin² θ = sin θ e^{-z}`). -/
theorem prop_f1_inv_f2_soliton_iff {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ) :
    (IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) ↔
      ∀ s ∈ I, deriv θ s * cos (θ s) + cos (θ s) ^ 2 = sin (θ s) * exp (-z s)) ∧
    (IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ) ↔
      ∀ s ∈ I, deriv θ s * cos (θ s) + sin (θ s) ^ 2 = sin (θ s) * exp (-z s)) := by
  constructor
  · rw [isExtrinsicSoliton_iff]
    refine ⟨fun hsol s hs ↦ ?_, fun heq p hp ↦ ?_⟩
    · have hp := hsol (s, 0) ⟨hs, mem_univ 0⟩
      rw [(cor_f1_arclength_gaussCurvature h hs 0).1,
        (lemma_inner_normal_f1_inv h hs 0).2.1] at hp; linarith
    · rw [(cor_f1_arclength_gaussCurvature h hp.1 p.2).1,
        (lemma_inner_normal_f1_inv h hp.1 p.2).2.1]; linarith [heq p.1 hp.1]
  · rw [isIntrinsicSoliton_iff]
    refine ⟨fun hsol s hs ↦ ?_, fun heq p hp ↦ ?_⟩
    · have hp := hsol (s, 0) ⟨hs, mem_univ 0⟩
      rw [(cor_f1_arclength_gaussCurvature h hs 0).2,
        (lemma_inner_normal_f1_inv h hs 0).2.1] at hp; linarith
    · rw [(cor_f1_arclength_gaussCurvature h hp.1 p.2).2,
        (lemma_inner_normal_f1_inv h hp.1 p.2).2.1]; linarith [heq p.1 hp.1]

/-! ### Theorem 5.2: Constant angle function -/

private theorem sin_eq_zero_of_const_angle_exp {I : Set ℝ} {z θ : ℝ → ℝ} {c k : ℝ}
    (hopen : IsOpen I) (hne : I.Nonempty) (hc : ∀ s ∈ I, θ s = c)
    (hz : ∀ s ∈ I, HasDerivAt z (sin (θ s)) s)
    (heq : ∀ s ∈ I, k = sin c * exp (-z s)) : sin c = 0 := by
  obtain ⟨s₀, hs₀⟩ := hne
  by_contra hsin_ne
  have hz_const : ∀ s ∈ I, z s = z s₀ := fun s hs ↦ by
    have h1 := heq s hs; have h2 := heq s₀ hs₀
    linarith [exp_injective (mul_left_cancel₀ hsin_ne (h1.symm.trans h2))]
  have hdz0 := deriv_eq_zero_of_const_on_open hopen hs₀ hz_const
  exact hsin_ne ((by rw [(hz s₀ hs₀).deriv, hc s₀ hs₀] : deriv z s₀ = sin c).symm.trans hdz0)

/-- **Theorem 5.2 (1)**: An `F₁`-invariant surface with constant angle function `θ(s) = c` on a
nonempty open set `I` cannot be an extrinsic `F₂`-soliton. -/
theorem thm_f1_inv_f2_soliton_const_angle_extrinsic {I : Set ℝ} {y z θ : ℝ → ℝ} {c : ℝ}
    (hne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ) (hc : ∀ s ∈ I, θ s = c)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) : False := by
  obtain ⟨hopen, _, hz, _⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have heq := (prop_f1_inv_f2_soliton_iff h).1.mp hsol
  have heq' : ∀ s ∈ I, cos c ^ 2 = sin c * exp (-z s) := fun s hs ↦ by
    have h0 := heq s hs
    rw [deriv_eq_zero_of_const_on_open hopen hs hc, hc s hs] at h0; linarith
  have hsin := sin_eq_zero_of_const_angle_exp hopen hne hc hz heq'
  obtain ⟨s₀, hs₀⟩ := hne
  have h0 := heq' s₀ hs₀; rw [hsin] at h0
  have htrig := sin_sq_add_cos_sq c; rw [hsin] at htrig; linarith

/-- **Theorem 5.2 (2)**: If an `F₁`-invariant surface with constant angle function `θ(s) = c` on a
nonempty open convex interval `I` is an intrinsic `F₂`-soliton, then it is a horizontal plane
`z(s) = z₀` with `y(s) = ± s e^{z₀} + y₀`. -/
theorem thm_f1_inv_f2_soliton_const_angle_intrinsic {I : Set ℝ} {y z θ : ℝ → ℝ} {c : ℝ}
    (hconv : Convex ℝ I) (hne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ)
    (hc : ∀ s ∈ I, θ s = c)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    ∃ z₀ y₀ : ℝ, ∃ ε ∈ ({1, -1} : Set ℝ), ∀ s ∈ I, z s = z₀ ∧ y s = ε * s * exp z₀ + y₀ := by
  obtain ⟨hopen, hy, hz, _⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have heq := (prop_f1_inv_f2_soliton_iff h).2.mp hsol
  have heq' : ∀ s ∈ I, sin c ^ 2 = sin c * exp (-z s) := fun s hs ↦ by
    have h0 := heq s hs
    rw [deriv_eq_zero_of_const_on_open hopen hs hc, hc s hs] at h0; linarith
  have hsin := sin_eq_zero_of_const_angle_exp hopen hne hc hz heq'
  obtain ⟨s₀, hs₀⟩ := hne
  have hcos_mem : cos c ∈ ({1, -1} : Set ℝ) :=
    sq_eq_one_iff.mp (by linarith [sin_sq_add_cos_sq c, show sin c ^ 2 = 0 by simp [hsin]])
  have hz_const : ∀ s ∈ I, z s = z s₀ := fun s hs ↦
    is_const_of_hasDerivAt_zero hconv
      (fun t ht ↦ by have ht' := hz t ht; rwa [hc t ht, hsin] at ht') hs hs₀
  set g : ℝ → ℝ := fun s ↦ y s - cos c * s * exp (z s₀)
  have hg_deriv : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ by
    have h1 := hy t ht; rw [hz_const t ht, hc t ht] at h1
    have h2 : HasDerivAt (fun s ↦ cos c * s * exp (z s₀)) (exp (z s₀) * cos c) t := by
      convert ((hasDerivAt_id' t).const_mul (cos c)).mul_const (exp (z s₀)) using 1; ring
    simpa [g] using h1.fun_sub h2
  refine ⟨z s₀, g s₀, cos c, hcos_mem, fun s hs ↦ ⟨hz_const s hs, ?_⟩⟩
  linarith [is_const_of_hasDerivAt_zero hconv hg_deriv hs hs₀]

/-! ### Theorem 5.3: Nonconstant linear angle function -/

private theorem polynomial_cos_linear_eq_zero_false {I : Set ℝ} {c θ₀ : ℝ}
    (hopen : IsOpen I) (hne : I.Nonempty) (hc : c ≠ 0)
    (p : Polynomial ℝ) (hp : p ≠ 0)
    (hroot : ∀ s ∈ I, p.eval (cos (c * s + θ₀)) = 0) : False := by
  have hex_sin : ∃ s₁ ∈ I, sin (c * s₁ + θ₀) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨s₀, hs₀⟩ := hne
    have hlin : HasDerivAt (fun s ↦ c * s + θ₀) c s₀ := by
      simpa using ((hasDerivAt_id' s₀).const_mul c).add_const θ₀
    have h0 := deriv_eq_zero_of_const_on_open hopen hs₀ hall
    have hcos0 : cos (c * s₀ + θ₀) = 0 :=
      (mul_eq_zero.mp (hlin.sin.deriv.symm.trans h0)).resolve_right hc
    have htrig := sin_sq_add_cos_sq (c * s₀ + θ₀)
    rw [hall s₀ hs₀, hcos0] at htrig; norm_num at htrig
  obtain ⟨s₁, hs₁, hsin₁⟩ := hex_sin
  have hU_open : IsOpen (I ∩ {s | sin (c * s + θ₀) ≠ 0}) :=
    hopen.inter ((by fun_prop : Continuous fun s ↦ sin (c * s + θ₀)).isOpen_preimage _ isOpen_ne)
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU_open s₁ ⟨hs₁, hsin₁⟩
  have hsub : Ioo (s₁ - δ) (s₁ + δ) ⊆ I ∩ {s | sin (c * s + θ₀) ≠ 0} := fun s hs ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hderiv_cos : ∀ s, HasDerivAt (fun t ↦ cos (c * t + θ₀)) (-sin (c * s + θ₀) * c) s :=
    fun s ↦ by
      have hlin : HasDerivAt (fun t ↦ c * t + θ₀) c s := by
        simpa using ((hasDerivAt_id' s).const_mul c).add_const θ₀
      simpa [mul_comm, neg_mul] using hlin.cos
  have hinj : InjOn (fun s ↦ cos (c * s + θ₀)) (Ioo (s₁ - δ) (s₁ + δ)) := by
    have hne0 : ∀ s ∈ Ioo (s₁ - δ) (s₁ + δ), -sin (c * s + θ₀) * c ≠ 0 := fun s hs ↦
      mul_ne_zero (neg_ne_zero.mpr (hsub hs).2) hc
    have hconn : IsPreconnected (Ioo (s₁ - δ) (s₁ + δ)) := (convex_Ioo _ _).isPreconnected
    have hcont' : ContinuousOn (fun s ↦ -sin (c * s + θ₀) * c) (Ioo (s₁ - δ) (s₁ + δ)) := by
      fun_prop
    have hs1_mem : s₁ ∈ Ioo (s₁ - δ) (s₁ + δ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hne0 s₁ hs1_mem) with hneg | hpos
    · exact (strictAntiOn_of_hasDerivAt_neg (convex_Ioo _ _) (fun s _ ↦ hderiv_cos s) fun s hs ↦ by
        rw [interior_Ioo] at hs; by_contra hge; push Not at hge
        obtain ⟨t, ht, ht0⟩ := hconn.intermediate_value hs1_mem hs hcont' ⟨hneg.le, hge⟩
        exact hne0 t ht ht0).injOn
    · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _) (by fun_prop) fun s hs ↦ by
        rw [interior_Ioo] at hs; rw [(hderiv_cos s).deriv]; by_contra hle; push Not at hle
        obtain ⟨t, ht, ht0⟩ := hconn.intermediate_value hs hs1_mem hcont' ⟨hle, hpos.le⟩
        exact hne0 t ht ht0).injOn
  have hinf : ((fun s ↦ cos (c * s + θ₀)) '' Ioo (s₁ - δ) (s₁ + δ)).Infinite :=
    (Set.Ioo_infinite (by linarith : s₁ - δ < s₁ + δ)).image hinj
  have hsub_roots : (fun s ↦ cos (c * s + θ₀)) '' Ioo (s₁ - δ) (s₁ + δ) ⊆
      (p.roots.toFinset : Set ℝ) := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact hroot s (hsub hs).1
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub_roots)

private theorem linear_angle_eq {I : Set ℝ} {θ : ℝ → ℝ} {c : ℝ}
    (hconv : Convex ℝ I) (hne : I.Nonempty)
    (hdiff : ∀ s ∈ I, DifferentiableAt ℝ θ s) (hθ : ∀ s ∈ I, deriv θ s = c) :
    ∃ θ₀ : ℝ, ∀ s ∈ I, θ s = c * s + θ₀ := by
  obtain ⟨s₀, hs₀⟩ := hne
  set g : ℝ → ℝ := fun s ↦ θ s - c * s
  have hg : ∀ s ∈ I, HasDerivAt g 0 s := fun s hs ↦ by
    have h1 := (hdiff s hs).hasDerivAt; rw [hθ s hs] at h1
    have h2 : HasDerivAt (fun t ↦ c * t) c s := by simpa using (hasDerivAt_id' s).const_mul c
    simpa [g] using h1.fun_sub h2
  exact ⟨g s₀, fun s hs ↦ by linarith [is_const_of_hasDerivAt_zero hconv hg hs hs₀]⟩

/-- **Theorem 5.3 (extrinsic case)**: An `F₁`-invariant surface whose angle function satisfies
`θ'(s) = c ≠ 0` on a nonempty open convex interval `I` cannot be an extrinsic `F₂`-soliton. -/
theorem thm_f1_inv_f2_soliton_linear_angle_extrinsic {I : Set ℝ} {y z θ : ℝ → ℝ} {c : ℝ}
    (hconv : Convex ℝ I) (hne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ)
    (hc : c ≠ 0) (hθ : ∀ s ∈ I, deriv θ s = c)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) : False := by
  obtain ⟨hopen, _, hz, hθ_diff⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have heq := (prop_f1_inv_f2_soliton_iff h).1.mp hsol
  obtain ⟨θ₀, hθ_lin⟩ := linear_angle_eq hconv hne hθ_diff hθ
  set p : Polynomial ℝ :=
    Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C (c ^ 2)
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have h4 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 4) h0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h4
    norm_num at h4
  refine polynomial_cos_linear_eq_zero_false (θ₀ := θ₀) hopen hne hc p hp_ne fun s hs ↦ ?_
  have hθs : HasDerivAt θ c s := by rw [← hθ s hs]; exact (hθ_diff s hs).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ c * cos (θ t) + cos (θ t) ^ 2)
      (c * (-sin (θ s) * c) + 2 * cos (θ s) * (-sin (θ s) * c)) s := by
    simpa [pow_one] using (hθs.cos.const_mul c).fun_add (hθs.cos.pow 2)
  have hrhs := hθs.sin.fun_mul (hz s hs).neg.exp
  have hev : (fun t ↦ c * cos (θ t) + cos (θ t) ^ 2) =ᶠ[𝓝 s] fun t ↦ sin (θ t) * exp (-z t) := by
    filter_upwards [hopen.mem_nhds hs] with t ht; simpa [hθ t ht] using heq t ht
  have hderiv_eq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have heqs : c * cos (θ s) + cos (θ s) ^ 2 = sin (θ s) * exp (-z s) := by
    simpa [hθ s hs] using heq s hs
  have h1 : -c ^ 2 * sin (θ s) ^ 2 - 2 * c * cos (θ s) * sin (θ s) ^ 2 =
      (c * cos (θ s) - sin (θ s) ^ 2) * (c * cos (θ s) + cos (θ s) ^ 2) := by
    rw [heqs]; linear_combination sin (θ s) * hderiv_eq
  rw [show sin (θ s) ^ 2 = 1 - cos (θ s) ^ 2 by linarith [sin_sq_add_cos_sq (θ s)]] at h1
  simpa [p, hθ_lin s hs] using (by linear_combination -h1 :
    cos (θ s) ^ 4 - cos (θ s) ^ 2 + c * cos (θ s) + c ^ 2 = 0)

/-- **Theorem 5.3 (intrinsic case)**: An `F₁`-invariant surface whose angle function satisfies
`θ'(s) = c ≠ 0` on a nonempty open convex interval `I` cannot be an intrinsic `F₂`-soliton. -/
theorem thm_f1_inv_f2_soliton_linear_angle_intrinsic {I : Set ℝ} {y z θ : ℝ → ℝ} {c : ℝ}
    (hconv : Convex ℝ I) (hne : I.Nonempty) (h : IsF1ArcLengthOn I y z θ)
    (hc : c ≠ 0) (hθ : ∀ s ∈ I, deriv θ s = c)
    (hsol : IsIntrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) : False := by
  obtain ⟨hopen, _, hz, hθ_diff⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have heq := (prop_f1_inv_f2_soliton_iff h).2.mp hsol
  obtain ⟨θ₀, hθ_lin⟩ := linear_angle_eq hconv hne hθ_diff hθ
  set p : Polynomial ℝ :=
    Polynomial.X ^ 4 - Polynomial.C (2 * c) * Polynomial.X ^ 3 -
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (2 * c) * Polynomial.X +
      Polynomial.C (1 - c ^ 2)
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have h4 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 4) h0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h4
    norm_num at h4
  refine polynomial_cos_linear_eq_zero_false (θ₀ := θ₀) hopen hne hc p hp_ne fun s hs ↦ ?_
  have hθs : HasDerivAt θ c s := by rw [← hθ s hs]; exact (hθ_diff s hs).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ c * cos (θ t) + sin (θ t) ^ 2)
      (c * (-sin (θ s) * c) + 2 * sin (θ s) * (cos (θ s) * c)) s := by
    simpa [pow_one] using (hθs.cos.const_mul c).fun_add (hθs.sin.pow 2)
  have hrhs := hθs.sin.fun_mul (hz s hs).neg.exp
  have hev : (fun t ↦ c * cos (θ t) + sin (θ t) ^ 2) =ᶠ[𝓝 s] fun t ↦ sin (θ t) * exp (-z t) := by
    filter_upwards [hopen.mem_nhds hs] with t ht; simpa [hθ t ht] using heq t ht
  have hderiv_eq := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  have heqs : c * cos (θ s) + sin (θ s) ^ 2 = sin (θ s) * exp (-z s) := by
    simpa [hθ s hs] using heq s hs
  have h1 : -c ^ 2 * sin (θ s) ^ 2 + 2 * c * cos (θ s) * sin (θ s) ^ 2 =
      (c * cos (θ s) - sin (θ s) ^ 2) * (c * cos (θ s) + sin (θ s) ^ 2) := by
    rw [heqs]; linear_combination sin (θ s) * hderiv_eq
  rw [show sin (θ s) ^ 2 = 1 - cos (θ s) ^ 2 by linarith [sin_sq_add_cos_sq (θ s)]] at h1
  simpa [p, hθ_lin s hs] using (by linear_combination h1 :
    cos (θ s) ^ 4 - 2 * c * cos (θ s) ^ 3 - 2 * cos (θ s) ^ 2 +
      2 * c * cos (θ s) + (1 - c ^ 2) = 0)

/-! ### Theorem 5.4: Global graph, height ODE, first integral, and Lambert `W` representation -/

private theorem cos_ne_zero_of_extrinsic_f2 {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    ∀ s ∈ I, cos (θ s) ≠ 0 := by
  have heq := (prop_f1_inv_f2_soliton_iff h).1.mp hsol
  intro s hs hcos
  have h0 := heq s hs; rw [hcos] at h0
  have hsin : sin (θ s) = 0 :=
    (mul_eq_zero.mp (by linarith : sin (θ s) * exp (-z s) = 0)).resolve_right (exp_pos _).ne'
  have htrig := sin_sq_add_cos_sq (θ s)
  rw [hsin, hcos] at htrig; norm_num at htrig

private theorem cos_constant_sign_on_convex {I : Set ℝ} {θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (hdiff : ∀ s ∈ I, DifferentiableAt ℝ θ s)
    (hcos_ne : ∀ s ∈ I, cos (θ s) ≠ 0) :
    (∀ s ∈ I, 0 < cos (θ s)) ∨ (∀ s ∈ I, cos (θ s) < 0) := by
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hcont : ContinuousOn (fun s ↦ cos (θ s)) I := fun s hs ↦
      (Real.continuous_cos.continuousAt.comp (hdiff s hs).continuousAt).continuousWithinAt
    rcases lt_or_gt_of_ne (hcos_ne s₀ hs₀) with hneg | hpos
    · right; intro s hs; by_contra hge; push Not at hge
      obtain ⟨t, ht, ht0⟩ := hconv.isPreconnected.intermediate_value hs₀ hs hcont ⟨hneg.le, hge⟩
      exact hcos_ne t ht ht0
    · left; intro s hs; by_contra hle; push Not at hle
      obtain ⟨t, ht, ht0⟩ := hconv.isPreconnected.intermediate_value hs hs₀ hcont ⟨hle, hpos.le⟩
      exact hcos_ne t ht ht0
  · exact Or.inl fun s hs ↦ False.elim (hne ⟨s, hs⟩)

private theorem hasDerivAt_deriv_z_of_extrinsic_f2 {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    ∀ s ∈ I, HasDerivAt (deriv z) (deriv z s ^ 2 + deriv z s * exp (-z s) - 1) s := by
  obtain ⟨hopen, _, hz, hθ_diff⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have heq := (prop_f1_inv_f2_soliton_iff h).1.mp hsol
  intro s hs
  have hdz_ev : deriv z =ᶠ[𝓝 s] fun t ↦ sin (θ t) :=
    Filter.eventually_of_mem (hopen.mem_nhds hs) fun t ht ↦ (hz t ht).deriv
  have h1 : HasDerivAt (deriv z) (cos (θ s) * deriv θ s) s :=
    ((hθ_diff s hs).hasDerivAt.sin).congr_of_eventuallyEq hdz_ev
  have hval : cos (θ s) * deriv θ s = deriv z s ^ 2 + deriv z s * exp (-z s) - 1 := by
    rw [(hz s hs).deriv]; linear_combination heq s hs - sin_sq_add_cos_sq (θ s)
  rwa [hval] at h1

private theorem neg_exp_neg_one_le_mul_exp {w : ℝ} : -exp (-1) ≤ w * exp w := by
  have hstep : -w ≤ exp (-w - 1) := by linarith [Real.add_one_le_exp (-w - 1)]
  have hmul := mul_le_mul_of_nonneg_right hstep (exp_pos w).le
  have hprod : exp (-w - 1) * exp w = exp (-1) := by rw [← exp_add]; congr 1; ring
  rw [hprod] at hmul; linarith

/-- **Theorem 5.4**: For any `F₁`-invariant extrinsic `F₂`-soliton on a nonempty open convex
interval `I`:
1. `γ` is a global graph over the `y`-axis (`cos θ ≠ 0`, `y` strictly monotone);
2. `z` satisfies the second-order ODE `z'' = z'² + z' e^{-z} - 1` (Eq. (20));
3. There exists a constant `A ∈ ℝ` giving the exact first integral
   `(z' e^{-z} - 1) e^{z' e^{-z} - 1} = A e^{-½ e^{-2z}}`, the Lambert `W` branch equations (`W₀`
   for `z' ≥ 0` and `W₋₁` for `z' ≤ 0`), and the implicit integral formula Eq. (19) on any
   subinterval where `z'` has constant sign;
4. `y(s) - y(s₀) = ∫_{s₀}^s ± e^{z(τ)} √(1 - z'(τ)²) dτ`. -/
theorem thm_f1_inv_f2_extrinsic_graph_and_lambertW {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (hne : I.Nonempty)
    (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    (∀ s ∈ I, cos (θ s) ≠ 0) ∧
    (StrictMonoOn y I ∨ StrictAntiOn y I) ∧
    (∀ s ∈ I, HasDerivAt (deriv z) (deriv z s ^ 2 + deriv z s * exp (-z s) - 1) s) ∧
    (∃ A : ℝ,
      (∀ s ∈ I,
        (deriv z s * exp (-z s) - 1) * exp (deriv z s * exp (-z s) - 1) =
          A * exp (-(1 / 2) * exp (-2 * z s))) ∧
      (∀ s ∈ I, 0 ≤ deriv z s * exp (-z s) →
        deriv z s * exp (-z s) - 1 =
          Real.lambertW (A * exp (-(1 / 2) * exp (-2 * z s)))) ∧
      (∀ s ∈ I, deriv z s * exp (-z s) ≤ 0 →
        deriv z s * exp (-z s) - 1 =
          Real.lambertWLower (A * exp (-(1 / 2) * exp (-2 * z s)))) ∧
      (∀ s₀ ∈ I, ∀ s₁ ∈ I, (∀ s ∈ uIcc s₀ s₁, 0 < deriv z s) →
        ∫ u in z s₀..z s₁,
          exp (-u) / (1 + Real.lambertW (A * exp (-(1 / 2) * exp (-2 * u)))) =
          s₁ - s₀) ∧
      (∀ s₀ ∈ I, ∀ s₁ ∈ I, (∀ s ∈ uIcc s₀ s₁, deriv z s < 0) →
        ∫ u in z s₀..z s₁,
          exp (-u) / (1 + Real.lambertWLower (A * exp (-(1 / 2) * exp (-2 * u)))) =
          s₁ - s₀)) ∧
    (∃ ε ∈ ({1, -1} : Set ℝ), ∀ s₀ ∈ I, ∀ s ∈ I,
      y s - y s₀ = ∫ τ in s₀..s, ε * exp (z τ) * Real.sqrt (1 - deriv z τ ^ 2)) := by
  obtain ⟨_, hy, hz, hθ_diff⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have hcos_ne := cos_ne_zero_of_extrinsic_f2 h hsol
  have hsign := cos_constant_sign_on_convex hconv hθ_diff hcos_ne
  have hode := hasDerivAt_deriv_z_of_extrinsic_f2 h hsol
  have hy_mono : StrictMonoOn y I ∨ StrictAntiOn y I := by
    have hy_cont : ContinuousOn y I := fun s hs ↦ (hy s hs).continuousAt.continuousWithinAt
    rcases hsign with hpos | hneg
    · exact Or.inl (strictMonoOn_of_deriv_pos hconv hy_cont fun s hs ↦ by
        rw [(hy s (interior_subset hs)).deriv]
        exact mul_pos (exp_pos _) (hpos s (interior_subset hs)))
    · exact Or.inr (strictAntiOn_of_deriv_neg hconv hy_cont fun s hs ↦ by
        rw [(hy s (interior_subset hs)).deriv]
        exact mul_neg_of_pos_of_neg (exp_pos _) (hneg s (interior_subset hs)))
  set hfun : ℝ → ℝ := fun s ↦ deriv z s * exp (-z s)
  set Efun : ℝ → ℝ := fun s ↦ (hfun s - 1) * exp (hfun s - 1 + (1 / 2) * exp (-2 * z s))
  have hE_deriv : ∀ s ∈ I, HasDerivAt Efun 0 s := fun s hs ↦ by
    have hzs : HasDerivAt z (deriv z s) s := (hz s hs).differentiableAt.hasDerivAt
    have hh_d : HasDerivAt hfun ((hfun s - 1) * exp (-z s)) s := by
      convert (hode s hs).fun_mul hzs.fun_neg.exp using 1; simp only [hfun]; ring
    have h_exp2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * exp (-2 * z t))
        (-(deriv z s * exp (-2 * z s))) s := by
      convert ((hzs.const_mul (-2)).exp.const_mul (1 / 2 : ℝ)) using 1; ring
    have hexp_arg : HasDerivAt (fun t ↦ hfun t - 1 + (1 / 2) * exp (-2 * z t)) (-exp (-z s)) s := by
      convert (hh_d.sub_const 1).fun_add h_exp2 using 1
      have h2z : exp (-2 * z s) = exp (-z s) * exp (-z s) := by rw [← exp_add]; congr 1; ring
      simp only [hfun]; rw [h2z]; ring
    convert (hh_d.sub_const 1).fun_mul hexp_arg.exp using 1; ring
  obtain ⟨s_ref, hs_ref⟩ := hne
  set A : ℝ := Efun s_ref
  have hfirst : ∀ s ∈ I,
      (deriv z s * exp (-z s) - 1) * exp (deriv z s * exp (-z s) - 1) =
        A * exp (-(1 / 2) * exp (-2 * z s)) := fun s hs ↦ by
    have hconst : Efun s = A := is_const_of_hasDerivAt_zero hconv hE_deriv hs hs_ref
    have hcancel : exp ((1 / 2) * exp (-2 * z s)) * exp (-(1 / 2) * exp (-2 * z s)) = 1 := by
      rw [← exp_add]; simp
    rw [← hconst]; simp only [Efun, exp_add]
    linear_combination (hfun s - 1) * exp (hfun s - 1) * hcancel.symm
  have hW_upper : ∀ s ∈ I, 0 ≤ deriv z s * exp (-z s) →
      deriv z s * exp (-z s) - 1 = Real.lambertW (A * exp (-(1 / 2) * exp (-2 * z s))) :=
    fun s hs hh ↦ by rw [← hfirst s hs, Real.lambertW_mul_exp_self (by linarith)]
  have hW_lower : ∀ s ∈ I, deriv z s * exp (-z s) ≤ 0 →
      deriv z s * exp (-z s) - 1 = Real.lambertWLower (A * exp (-(1 / 2) * exp (-2 * z s))) :=
    fun s hs hh ↦ by rw [← hfirst s hs, Real.lambertWLower_mul_exp_self (by linarith)]
  have hint_branch : ∀ (W : ℝ → ℝ) (D : Set ℝ), ContinuousOn W D →
      ∀ s₀ ∈ I, ∀ s₁ ∈ I,
      (∀ s ∈ uIcc s₀ s₁, A * exp (-(1 / 2) * exp (-2 * z s)) ∈ D) →
      (∀ s ∈ uIcc s₀ s₁, deriv z s * exp (-z s) - 1 = W (A * exp (-(1 / 2) * exp (-2 * z s)))) →
      (∀ s ∈ uIcc s₀ s₁, deriv z s ≠ 0) →
      ∫ u in z s₀..z s₁, exp (-u) / (1 + W (A * exp (-(1 / 2) * exp (-2 * u)))) = s₁ - s₀ := by
    intro W D hW_cont s₀ hs₀ s₁ hs₁ hmaps hW_eq hdz_ne
    have hsub : uIcc s₀ s₁ ⊆ I := hconv.ordConnected.uIcc_subset hs₀ hs₁
    have hg_cont : ContinuousOn
        (fun u ↦ exp (-u) / (1 + W (A * exp (-(1 / 2) * exp (-2 * u))))) (z '' uIcc s₀ s₁) := by
      refine (Continuous.continuousOn (by fun_prop)).div (continuousOn_const.add
        (hW_cont.comp (Continuous.continuousOn (by fun_prop))
          (by rintro _ ⟨s, hs, rfl⟩; exact hmaps s hs))) ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [← hW_eq s hs, show 1 + (deriv z s * exp (-z s) - 1) = deriv z s * exp (-z s) by ring]
      exact mul_ne_zero (hdz_ne s hs) (exp_pos _).ne'
    rw [← intervalIntegral.integral_comp_mul_deriv' (f := z) (f' := deriv z)
      (g := fun u ↦ exp (-u) / (1 + W (A * exp (-(1 / 2) * exp (-2 * u)))))
      (fun s hs ↦ (hz s (hsub hs)).differentiableAt.hasDerivAt)
      (fun s hs ↦ (hode s (hsub hs)).continuousAt.continuousWithinAt) hg_cont]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) (fun s hs ↦ by
      dsimp only [Function.comp_apply]
      rw [← hW_eq s hs, show 1 + (deriv z s * exp (-z s) - 1) = deriv z s * exp (-z s) by ring]
      field_simp [hdz_ne s hs, (exp_pos _).ne']),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hy_int : ∃ ε ∈ ({1, -1} : Set ℝ), ∀ s₀ ∈ I, ∀ s ∈ I,
      y s - y s₀ = ∫ τ in s₀..s, ε * exp (z τ) * Real.sqrt (1 - deriv z τ ^ 2) := by
    have haux : ∀ ε : ℝ, (∀ τ ∈ I, cos (θ τ) = ε * Real.sqrt (1 - deriv z τ ^ 2)) →
        ∀ s₀ ∈ I, ∀ s ∈ I,
          y s - y s₀ = ∫ τ in s₀..s, ε * exp (z τ) * Real.sqrt (1 - deriv z τ ^ 2) :=
      fun ε hε s₀ hs₀ s hs ↦ by
        have hsub := hconv.ordConnected.uIcc_subset hs₀ hs
        have hcont : ContinuousOn (fun τ ↦ ε * exp (z τ) * Real.sqrt (1 - deriv z τ ^ 2))
            (uIcc s₀ s) := fun τ hτ ↦
          ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
              (hz τ (hsub hτ)).continuousAt)).mul
            (Real.continuous_sqrt.continuousAt.comp
              (continuousAt_const.sub ((hode τ (hsub hτ)).continuousAt.pow 2)))).continuousWithinAt
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := y) (f' := fun τ ↦ ε * exp (z τ) * Real.sqrt (1 - deriv z τ ^ 2))
          (fun τ hτ ↦ by
            have h1 := hy τ (hsub hτ); rw [hε τ (hsub hτ)] at h1; convert h1 using 1; ring)
          hcont.intervalIntegrable).symm
    rcases hsign with hpos | hneg
    · refine ⟨1, Or.inl rfl, haux 1 fun τ hτ ↦ ?_⟩
      rw [one_mul, (hz τ hτ).deriv, show 1 - sin (θ τ) ^ 2 = cos (θ τ) ^ 2 by
        linarith [sin_sq_add_cos_sq (θ τ)], Real.sqrt_sq (hpos τ hτ).le]
    · refine ⟨-1, Or.inr rfl, haux (-1) fun τ hτ ↦ ?_⟩
      rw [(hz τ hτ).deriv, show 1 - sin (θ τ) ^ 2 = cos (θ τ) ^ 2 by
        linarith [sin_sq_add_cos_sq (θ τ)], Real.sqrt_sq_eq_abs, abs_of_neg (hneg τ hτ)]; ring
  refine ⟨hcos_ne, hy_mono, hode, ⟨A, hfirst, hW_upper, hW_lower, ?_, ?_⟩, hy_int⟩
  · exact fun s₀ hs₀ s₁ hs₁ hpos ↦ hint_branch Real.lambertW (Ici (-exp (-1)))
      Real.continuousOn_lambertW s₀ hs₀ s₁ hs₁
      (fun s hs ↦ by
        rw [← hfirst s (hconv.ordConnected.uIcc_subset hs₀ hs₁ hs)]
        exact neg_exp_neg_one_le_mul_exp)
      (fun s hs ↦ hW_upper s (hconv.ordConnected.uIcc_subset hs₀ hs₁ hs)
        (mul_pos (hpos s hs) (exp_pos _)).le)
      (fun s hs ↦ (hpos s hs).ne')
  · exact fun s₀ hs₀ s₁ hs₁ hneg ↦ hint_branch Real.lambertWLower (Ico (-exp (-1)) 0)
      Real.continuousOn_lambertWLower s₀ hs₀ s₁ hs₁
      (fun s hs ↦ by
        rw [← hfirst s (hconv.ordConnected.uIcc_subset hs₀ hs₁ hs)]
        have hh := mul_neg_of_neg_of_pos (hneg s hs) (exp_pos (-z s))
        exact ⟨neg_exp_neg_one_le_mul_exp, mul_neg_of_neg_of_pos (by linarith) (exp_pos _)⟩)
      (fun s hs ↦ hW_lower s (hconv.ordConnected.uIcc_subset hs₀ hs₁ hs)
        (mul_neg_of_neg_of_pos (hneg s hs) (exp_pos _)).le)
      (fun s hs ↦ (hneg s hs).ne)

/-! ### Dynamical system Eq. (22): equilibria and Jacobian saddle analysis -/

/-- Planar autonomous vector field Eq. (22) associated with extrinsic `F₂`-solitons:
`(v', w') = (v² + v w - 1, -v w)`. -/
def fase1Field (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 + p.1 * p.2 - 1, -p.1 * p.2)

theorem fase1Field_def : fase1Field = fun p ↦ (p.1 ^ 2 + p.1 * p.2 - 1, -p.1 * p.2) := by rfl

@[simp] theorem fase1Field_apply (v w : ℝ) :
    fase1Field (v, w) = (v ^ 2 + v * w - 1, -v * w) := by rfl

/-- The equilibria of Eq. (22) in `ℝ²` are precisely `P₁ = (1, 0)` and `P₂ = (-1, 0)`. -/
theorem fase1Field_eq_zero_iff (p : ℝ × ℝ) :
    fase1Field p = (0, 0) ↔ p = (1, 0) ∨ p = (-1, 0) := by
  rcases p with ⟨v, w⟩
  simp only [fase1Field_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.mp (neg_eq_zero.mp (by linarith : -(v * w) = 0)) with rfl | rfl
    · norm_num at h1
    · rcases sq_eq_one_iff.mp (by linarith : v ^ 2 = 1) with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Jacobian matrix of `fase1Field` at `(v, w)`: `[[2v + w, v], [-w, -v]]`. -/
def fase1Jacobian (v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * v + w, v; -w, -v]

theorem fase1Jacobian_def (v w : ℝ) :
    fase1Jacobian v w = !![2 * v + w, v; -w, -v] := by rfl

/-- The Fréchet derivative of `fase1Field` at `(v, w)` is represented by `fase1Jacobian v w`. -/
theorem hasFDerivAt_fase1Field (v w : ℝ) :
    HasFDerivAt fase1Field
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * v + w) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-w) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-v))) (v, w) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (v, w) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (v, w) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hc1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.1 * p.2 - 1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * v + w) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) (v, w) := by
    have hraw := ((h1.pow 2).fun_add (h1.fun_mul h2)).sub_const (1 : ℝ)
    have hL : (2 • v ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (v • ContinuousLinearMap.snd ℝ ℝ ℝ + w • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * v + w) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by
      ext <;> simp
    rwa [hL] at hraw
  have hc2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1 * p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-w) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-v)) (v, w) := by
    have hraw := h1.fun_neg.fun_mul h2
    have hL : (-v) • ContinuousLinearMap.snd ℝ ℝ ℝ + w • -ContinuousLinearMap.fst ℝ ℝ ℝ =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-w) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-v) := by
      ext <;> simp
    rwa [hL] at hraw
  simpa [fase1Field_def] using hc1.prodMk hc2

/-- At `P₁ = (1, 0)` and `P₂ = (-1, 0)`, the Jacobian of Eq. (22) has determinant `-2 < 0`
and real eigenvalues of opposite signs (`2, -1` at `P₁` and `-2, 1` at `P₂`), so both equilibria
are hyperbolic saddle points. -/
theorem fase1Jacobian_equilibria_saddle :
    fase1Jacobian 1 0 = !![2, 1; 0, -1] ∧
      (fase1Jacobian 1 0).det = -2 ∧
      (fase1Jacobian 1 0).mulVec ![1, 0] = (2 : ℝ) • ![1, 0] ∧
      (fase1Jacobian 1 0).mulVec ![1, -3] = (-1 : ℝ) • ![1, -3] ∧
    fase1Jacobian (-1) 0 = !![-2, -1; 0, 1] ∧
      (fase1Jacobian (-1) 0).det = -2 ∧
      (fase1Jacobian (-1) 0).mulVec ![1, 0] = (-2 : ℝ) • ![1, 0] ∧
      (fase1Jacobian (-1) 0).mulVec ![1, -3] = (1 : ℝ) • ![1, -3] := by
  have h1 : fase1Jacobian 1 0 = !![2, 1; 0, -1] := by
    rw [fase1Jacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have h2 : fase1Jacobian (-1) 0 = !![-2, -1; 0, 1] := by
    rw [fase1Jacobian_def]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨h1, ?_, ?_, ?_, h2, ?_, ?_, ?_⟩
  · rw [h1, Matrix.det_fin_two]; norm_num
  · rw [h1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [h1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num
  · rw [h2, Matrix.det_fin_two]; norm_num
  · rw [h2]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [h2]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]; norm_num

/-- Any `F₁`-invariant extrinsic `F₂`-soliton produces a trajectory `(v, w) = (z', e^{-z})` of
Eq. (22) in `[-1, 1] × (0, ∞)`. -/
theorem f1_inv_f2_extrinsic_solves_fase1 {I : Set ℝ} {y z θ : ℝ → ℝ}
    (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ)) :
    ∀ s ∈ I,
      HasDerivAt (fun t ↦ (deriv z t, exp (-z t)))
        (fase1Field (deriv z s, exp (-z s))) s ∧
      deriv z s ∈ Icc (-1 : ℝ) 1 ∧ 0 < exp (-z s) := by
  obtain ⟨_, _, hz, _⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have hode := hasDerivAt_deriv_z_of_extrinsic_f2 h hsol
  intro s hs
  have hw : HasDerivAt (fun t ↦ exp (-z t)) (-deriv z s * exp (-z s)) s := by
    simpa [mul_comm, neg_mul] using (hz s hs).differentiableAt.hasDerivAt.fun_neg.exp
  exact ⟨by
      simpa [fase1Field_apply] using ((hode s hs).hasFDerivAt.prodMk hw.hasFDerivAt).hasDerivAt,
    by rw [(hz s hs).deriv]; exact ⟨neg_one_le_sin _, sin_le_one _⟩, exp_pos _⟩

/-! ### Theorem 5.5: Geometric properties of solutions with a horizontal tangent -/

private theorem fase1_v_sign_of_zero {I : Set ℝ} {v w : ℝ → ℝ}
    (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hv : ∀ s ∈ I, HasDerivAt v (v s ^ 2 + v s * w s - 1) s) (hv0 : v 0 = 0) :
    (∀ s ∈ I, 0 < s → v s < 0) ∧ (∀ s ∈ I, s < 0 → 0 < v s) := by
  have hv'0 : HasDerivAt v (-1) 0 := by simpa [hv0] using hv 0 h0
  constructor
  · intro s hs hspos
    have hlt_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), v t < 0 := by
      have hneg := hv'0.tendsto_slope_zero_right.eventually
        (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      filter_upwards [hneg, self_mem_nhdsWithin] with t ht htp
      have ht' : t⁻¹ * v t < 0 := by simpa [hv0, smul_eq_mul] using ht
      nlinarith [inv_pos.mpr (show (0 : ℝ) < t from htp)]
    obtain ⟨δ, hδpos, hδneg⟩ := Metric.mem_nhdsWithin_iff.mp hlt_ev
    set a := min (δ / 2) (s / 2)
    have ha_lt_s : a < s := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hspos)
    have ha_pos : 0 < a := lt_min (half_pos hδpos) (half_pos hspos)
    have hva : v a < 0 := hδneg ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos), ha_pos⟩
    have hsub : Icc a s ⊆ I := fun t ht ↦ hconv.ordConnected.uIcc_subset h0 hs
      (by rw [uIcc_of_le hspos.le]; exact ⟨by linarith [ht.1], ht.2⟩)
    have hlt := lt_const_on_Icc_of_right_barrier (f := fun t ↦ v (-t))
      (f' := fun t ↦ (v (-t) ^ 2 + v (-t) * w (-t) - 1) * -1)
      (fun t ht ↦ (hv (-t) (hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩)).comp t
        (hasDerivAt_neg t))
      (by simpa using hva : v (-(-a)) < 0)
      (fun t _ h0' ↦ by rw [h0']; norm_num) (-s) ⟨le_rfl, by linarith⟩
    simpa using hlt
  · intro s hs hsneg
    have hgt_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < v t := by
      have hneg := hv'0.tendsto_slope_zero_left.eventually
        (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      filter_upwards [hneg, self_mem_nhdsWithin] with t ht htn
      have ht' : t⁻¹ * v t < 0 := by simpa [hv0, smul_eq_mul] using ht
      nlinarith [inv_lt_zero.mpr (show t < (0 : ℝ) from htn)]
    obtain ⟨δ, hδpos, hδposv⟩ := Metric.mem_nhdsWithin_iff.mp hgt_ev
    set b := max (-(δ / 2)) (s / 2)
    have hb_neg : b < 0 :=
      max_lt (neg_lt_zero.mpr (half_pos hδpos)) (div_neg_of_neg_of_pos hsneg two_pos)
    have hs_lt_b : s < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hvb : 0 < v b := hδposv ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hb_neg]
      have : -(δ / 2) ≤ b := le_max_left _ _; linarith, hb_neg⟩
    have hsub : Icc s b ⊆ I := fun t ht ↦ hconv.ordConnected.uIcc_subset hs h0
      (by rw [uIcc_of_le hsneg.le]; exact ⟨ht.1, by linarith [ht.2]⟩)
    have hlt := lt_const_on_Icc_of_right_barrier (f := fun t ↦ -v t)
      (f' := fun t ↦ -(v t ^ 2 + v t * w t - 1))
      (fun t ht ↦ (hv t (hsub ht)).fun_neg) (by linarith : -v b < 0)
      (fun t _ h0' ↦ by rw [neg_eq_zero.mp h0']; norm_num) s ⟨le_rfl, hs_lt_b.le⟩
    linarith

private theorem fase1_right_bound {I : Set ℝ} {v w : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hsub : Ico 0 b ⊆ I)
    (hv : ∀ s ∈ I, HasDerivAt v (v s ^ 2 + v s * w s - 1) s)
    (hw : ∀ s ∈ I, HasDerivAt w (-v s * w s) s)
    (hv0 : v 0 = 0) (hw0 : 0 < w 0)
    (hv_range : ∀ s ∈ Ico 0 b, -1 < v s ∧ v s ≤ 0)
    (hw_pos : ∀ s ∈ Ico 0 b, 0 < w s) :
    (∀ s ∈ Ico 0 b, v s ^ 2 + v s * w s - 1 ≤ -min (w 0) 1) ∧
    (∀ s ∈ Ico 0 b, v s ≤ -min (w 0) 1 * s) ∧
    b ≤ 1 / min (w 0) 1 := by
  set m := min (w 0) 1
  have hm_pos : 0 < m := lt_min hw0 one_pos
  have hw_mono : MonotoneOn w (Ico 0 b) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 b) (fun s hs ↦ hw s (hsub hs)) fun s hs ↦
      mul_nonneg (neg_nonneg.mpr (hv_range s (interior_subset hs)).2)
        (hw_pos s (interior_subset hs)).le
  have hv'_le : ∀ s ∈ Ico 0 b, v s ^ 2 + v s * w s - 1 ≤ -m := by
    intro s hs
    have hws : m ≤ w s := (min_le_left _ _).trans (hw_mono ⟨le_rfl, hb⟩ hs hs.1)
    have hvm : v s * w s ≤ v s * m := mul_le_mul_of_nonpos_left hws (hv_range s hs).2
    have hnonpos : (v s + 1) * (v s - (1 - m)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [(hv_range s hs).1])
        (by linarith [(hv_range s hs).2, min_le_right (w 0) 1])
    nlinarith
  have hv_le : ∀ s ∈ Ico 0 b, v s ≤ -m * s := by
    have hanti : AntitoneOn (fun t ↦ v t + m * t) (Ico 0 b) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ico 0 b)
        (fun t ht ↦ (hv t (hsub ht)).fun_add (by simpa using (hasDerivAt_id' t).const_mul m))
        (fun t ht ↦ by linarith [hv'_le t (interior_subset ht)])
    intro s hs
    have hle := hanti ⟨le_rfl, hb⟩ hs hs.1
    simp only [hv0, mul_zero, add_zero] at hle; linarith
  have hb_le : b ≤ 1 / m := by
    by_contra hgt; push Not at hgt
    have hmem : 1 / m ∈ Ico 0 b := ⟨div_nonneg zero_le_one hm_pos.le, hgt⟩
    have hle := hv_le (1 / m) hmem
    have hprod : -m * (1 / m) = -1 := by field_simp [hm_pos.ne']
    linarith [(hv_range (1 / m) hmem).1]
  exact ⟨hv'_le, hv_le, hb_le⟩

private theorem theta_in_Ioo_pi_div_two {I : Set ℝ} {θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hθ0 : θ 0 = 0)
    (hdiff : ∀ s ∈ I, DifferentiableAt ℝ θ s) (hcos_pos : ∀ s ∈ I, 0 < cos (θ s)) :
    ∀ s ∈ I, θ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hcont : ContinuousOn θ I := fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  intro s hs
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨t, ht, ht_eq⟩ := hconv.isPreconnected.intermediate_value hs h0 hcont
      ⟨hle, by rw [hθ0]; linarith [Real.pi_pos]⟩
    have hct := hcos_pos t ht
    rw [ht_eq, neg_div, cos_neg, cos_pi_div_two] at hct; exact lt_irrefl 0 hct
  · by_contra hge; push Not at hge
    obtain ⟨t, ht, ht_eq⟩ := hconv.isPreconnected.intermediate_value h0 hs hcont
      ⟨by rw [hθ0]; linarith [Real.pi_pos], hge⟩
    have hct := hcos_pos t ht
    rw [ht_eq, cos_pi_div_two] at hct; exact lt_irrefl 0 hct

/-- **Theorem 5.5**: Geometric properties of an `F₁`-invariant extrinsic `F₂`-soliton on an open
convex interval `I` containing `0` with horizontal tangent `θ(0) = 0`:
1. `γ` cannot be a horizontal line;
2. `s = 0` is a strict global maximum of `z`;
3. For `s > 0`, the curve cannot extend to `[0, ∞)`: any `[0, b) ⊆ I` satisfies
   `b ≤ 1 / min (e^{-z(0)}) 1`, `θ` is strictly decreasing on `[0, b)`, and both `z(s)` and `θ(s)`
   have finite left limits at `b`;
4. If `(-∞, 0] ⊆ I`, then as `s → -∞`, `z(s) → -∞`, `z'(s) e^{-z(s)} → 1`, `z'(s) → 0`,
   the slope `z'(s) / y'(s) → 1`, and `z(s) - y(s)` converges to a finite constant (so `γ` is
   asymptotic to a straight line of slope `1` in the `(y, z)` plane). -/
theorem thm_f1_inv_f2_extrinsic_horizontal_tangent {I : Set ℝ} {y z θ : ℝ → ℝ}
    (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (h : IsF1ArcLengthOn I y z θ)
    (hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (I ×ˢ univ))
    (hθ0 : θ 0 = 0) :
    (¬ ∀ s ∈ I, z s = z 0) ∧
    (∀ s ∈ I, s ≠ 0 → z s < z 0) ∧
    (¬ Ici (0 : ℝ) ⊆ I) ∧
    (∀ b > 0, Ico 0 b ⊆ I →
      b ≤ 1 / min (exp (-z 0)) 1 ∧
      StrictAntiOn θ (Ico 0 b) ∧
      (∃ z₁ : ℝ, z 0 - b ≤ z₁ ∧ z₁ < z 0 ∧ Tendsto z (𝓝[<] b) (𝓝 z₁)) ∧
      (∃ θ₁ ∈ Icc (-Real.pi / 2) 0, Tendsto θ (𝓝[<] b) (𝓝 θ₁))) ∧
    (Iic (0 : ℝ) ⊆ I →
      Tendsto z atBot atBot ∧
      Tendsto (fun s ↦ deriv z s * exp (-z s)) atBot (𝓝 1) ∧
      Tendsto (fun s ↦ deriv z s) atBot (𝓝 0) ∧
      Tendsto (fun s ↦ deriv z s / deriv y s) atBot (𝓝 1) ∧
      ∃ c : ℝ, Tendsto (fun s ↦ z s - y s) atBot (𝓝 c)) := by
  obtain ⟨hopen, hy, hz, hθ_diff⟩ := (isF1ArcLengthOn_iff I y z θ).mp h
  have hcos_pos : ∀ s ∈ I, 0 < cos (θ s) := by
    rcases cos_constant_sign_on_convex hconv hθ_diff (cos_ne_zero_of_extrinsic_f2 h hsol) with
      hpos | hneg
    · exact hpos
    · exfalso; have := hneg 0 h0; rw [hθ0, cos_zero] at this; linarith
  have hθ_range := theta_in_Ioo_pi_div_two hconv h0 hθ0 hθ_diff hcos_pos
  have hode := hasDerivAt_deriv_z_of_extrinsic_f2 h hsol
  have hw_deriv : ∀ s ∈ I, HasDerivAt (fun t ↦ exp (-z t)) (-deriv z s * exp (-z s)) s :=
    fun s hs ↦ by simpa [mul_comm, neg_mul] using (hz s hs).differentiableAt.hasDerivAt.fun_neg.exp
  have hv0 : deriv z 0 = 0 := by rw [(hz 0 h0).deriv, hθ0, sin_zero]
  obtain ⟨hv_neg, hv_pos⟩ := fase1_v_sign_of_zero hconv h0 hode hv0
  have hv_lt_one : ∀ s ∈ I, -1 < deriv z s ∧ deriv z s < 1 := fun s hs ↦ by
    rw [(hz s hs).deriv]
    exact ⟨by nlinarith [hcos_pos s hs, sin_sq_add_cos_sq (θ s)],
           by nlinarith [hcos_pos s hs, sin_sq_add_cos_sq (θ s)]⟩
  have hmax : ∀ s ∈ I, s ≠ 0 → z s < z 0 := by
    have hz_cont : ContinuousOn z I := fun s hs ↦ (hz s hs).continuousAt.continuousWithinAt
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc s 0 ⊆ I := by
        simpa [uIcc_of_le hlt.le] using hconv.ordConnected.uIcc_subset hs h0
      exact strictMonoOn_of_deriv_pos (convex_Icc s 0) (hz_cont.mono hsub)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hv_pos t (hsub ⟨ht.1.le, ht.2.le⟩) ht.2)
        ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hsub : Icc 0 s ⊆ I := by
        simpa [uIcc_of_le hgt.le] using hconv.ordConnected.uIcc_subset h0 hs
      exact strictAntiOn_of_deriv_neg (convex_Icc 0 s) (hz_cont.mono hsub)
        (fun t ht ↦ by rw [interior_Icc] at ht; exact hv_neg t (hsub ⟨ht.1.le, ht.2.le⟩) ht.1)
        ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  have hnot_horiz : ¬ ∀ s ∈ I, z s = z 0 := fun hconst ↦ by
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hmem : δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith)
    exact (hmax (δ / 2) hmem (half_pos hδpos).ne').ne (hconst _ hmem)
  have hright : ∀ b > 0, Ico 0 b ⊆ I →
      b ≤ 1 / min (exp (-z 0)) 1 ∧
      StrictAntiOn θ (Ico 0 b) ∧
      (∃ z₁ : ℝ, z 0 - b ≤ z₁ ∧ z₁ < z 0 ∧ Tendsto z (𝓝[<] b) (𝓝 z₁)) ∧
      (∃ θ₁ ∈ Icc (-Real.pi / 2) 0, Tendsto θ (𝓝[<] b) (𝓝 θ₁)) := by
    intro b hb hsub
    have hv_range : ∀ s ∈ Ico 0 b, -1 < deriv z s ∧ deriv z s ≤ 0 := fun s hs ↦
      ⟨(hv_lt_one s (hsub hs)).1, by
        rcases eq_or_lt_of_le hs.1 with rfl | hpos
        · rw [hv0]
        · exact (hv_neg s (hsub hs) hpos).le⟩
    obtain ⟨hv'_le, _, hb_le⟩ := fase1_right_bound hb hsub hode hw_deriv hv0 (exp_pos _)
      hv_range (fun _ _ ↦ exp_pos _)
    have hm_pos : 0 < min (exp (-z 0)) 1 := lt_min (exp_pos _) one_pos
    have hθ_anti : StrictAntiOn θ (Ico 0 b) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ico 0 b) (fun s hs ↦ (hθ_diff s (hsub hs)).hasDerivAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          have hdz_ev : deriv z =ᶠ[𝓝 s] fun t ↦ sin (θ t) :=
            Filter.eventually_of_mem (hopen.mem_nhds (hsub hs')) fun t ht ↦ (hz t ht).deriv
          have hdz2 : deriv (deriv z) s = cos (θ s) * deriv θ s :=
            (((hθ_diff s (hsub hs')).hasDerivAt.sin).congr_of_eventuallyEq hdz_ev).deriv
          have hprod : cos (θ s) * deriv θ s < 0 := by
            rw [← hdz2, (hode s (hsub hs')).deriv]; linarith [hv'_le s hs']
          nlinarith [hcos_pos s (hsub hs')]
    have hz_anti : StrictAntiOn z (Ico 0 b) :=
      strictAntiOn_of_deriv_neg (convex_Ico 0 b)
        (fun s hs ↦ (hz s (hsub hs)).continuousAt.continuousWithinAt)
        fun s hs ↦ by rw [interior_Ico] at hs; exact hv_neg s (hsub ⟨hs.1.le, hs.2⟩) hs.1
    have hz_ge : ∀ s ∈ Ico 0 b, z 0 - b ≤ z s := by
      have hmono : MonotoneOn (fun t ↦ z t + t) (Ico 0 b) :=
        monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 b)
          (fun t ht ↦ (hz t (hsub ht)).fun_add (hasDerivAt_id' t))
          (fun t _ ↦ by linarith [neg_one_le_sin (θ t)])
      intro s hs; linarith [hmono ⟨le_rfl, hb⟩ hs hs.1, hs.2]
    have hmid_mem : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
    have hz_lim : ∃ z₁ : ℝ, z 0 - b ≤ z₁ ∧ z₁ < z 0 ∧ Tendsto z (𝓝[<] b) (𝓝 z₁) :=
      ⟨sInf (z '' Ioo 0 b),
        le_csInf ⟨z (b / 2), b / 2, hmid_mem, rfl⟩
          (by rintro _ ⟨s, hs, rfl⟩; exact hz_ge s ⟨hs.1.le, hs.2⟩),
        lt_of_le_of_lt (csInf_le ⟨z 0 - b, by rintro _ ⟨s, hs, rfl⟩; exact hz_ge s ⟨hs.1.le, hs.2⟩⟩
          ⟨b / 2, hmid_mem, rfl⟩)
          (hz_anti ⟨le_rfl, hb⟩ ⟨hmid_mem.1.le, hmid_mem.2⟩ hmid_mem.1),
        tendsto_sInf_of_antitoneOn_Ioo hb (hz_anti.antitoneOn.mono Ioo_subset_Ico_self)
          fun s hs ↦ hz_ge s ⟨hs.1.le, hs.2⟩⟩
    have hθ_lim : ∃ θ₁ ∈ Icc (-Real.pi / 2) 0, Tendsto θ (𝓝[<] b) (𝓝 θ₁) := by
      have hlb : ∀ s ∈ Ioo 0 b, -Real.pi / 2 ≤ θ s := fun s hs ↦
        (hθ_range s (hsub ⟨hs.1.le, hs.2⟩)).1.le
      refine ⟨sInf (θ '' Ioo 0 b),
        ⟨le_csInf ⟨θ (b / 2), b / 2, hmid_mem, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hlb s hs), ?_⟩,
        tendsto_sInf_of_antitoneOn_Ioo hb (hθ_anti.antitoneOn.mono Ioo_subset_Ico_self) hlb⟩
      have h1 : sInf (θ '' Ioo 0 b) ≤ θ (b / 2) :=
        csInf_le ⟨-Real.pi / 2, by rintro _ ⟨s, hs, rfl⟩; exact hlb s hs⟩ ⟨b / 2, hmid_mem, rfl⟩
      linarith [hθ_anti ⟨le_rfl, hb⟩ ⟨hmid_mem.1.le, hmid_mem.2⟩ hmid_mem.1, hθ0]
    exact ⟨hb_le, hθ_anti, hz_lim, hθ_lim⟩
  have hnot_Ici : ¬ Ici (0 : ℝ) ⊆ I := fun hIci ↦ by
    set b := 1 / min (exp (-z 0)) 1 + 1
    linarith [(hright b (by positivity) fun s hs ↦ hIci hs.1).1]
  refine ⟨hnot_horiz, hmax, hnot_Ici, hright, fun hIic ↦ ?_⟩
  · set w0 := exp (-z 0)
    have hw0_pos : 0 < w0 := exp_pos _
    set f : ℝ → ℝ := fun s ↦ deriv z s * exp (-z s)
    have hf_deriv : ∀ s ∈ I, HasDerivAt f ((f s - 1) * exp (-z s)) s := fun s hs ↦ by
      convert (hode s hs).fun_mul (hw_deriv s hs) using 1; simp only [f]; ring
    have hw_ge_w0 : ∀ s ≤ 0, w0 ≤ exp (-z s) := fun s hs ↦ exp_le_exp.mpr <|
      (eq_or_lt_of_le hs).elim (fun h ↦ by rw [h]) fun hlt ↦ by linarith [hmax s (hIic hs) hlt.ne]
    have hf_lt_one : ∀ s ≤ 0, f s < 1 := by
      set φ : ℝ → ℝ := fun s ↦ (1 - f s) * exp (-∫ τ in (0 : ℝ)..s, exp (-z τ))
      have hw_cont : ContinuousOn (fun τ ↦ exp (-z τ)) I := fun τ hτ ↦
        (hw_deriv τ hτ).continuousAt.continuousWithinAt
      have hφ_d : ∀ s ∈ I, HasDerivAt φ 0 s := fun s hs ↦ by
        have h1 : HasDerivAt (fun t ↦ 1 - f t) ((1 - f s) * exp (-z s)) s := by
          convert (hasDerivAt_const s (1 : ℝ)).fun_sub (hf_deriv s hs) using 1; ring
        convert h1.fun_mul
          (hasDerivAt_integral_of_continuousOn_open hopen hconv h0 hs hw_cont).fun_neg.exp using 1
        ring
      intro s hs
      have hconst : φ s = 1 := by
        simpa [φ, f, hv0] using is_const_of_hasDerivAt_zero hconv hφ_d (hIic hs) h0
      linarith [pos_of_mul_pos_left (show 0 < φ s by rw [hconst]; exact one_pos) (exp_pos _).le]
    have h1f_le : ∀ s ≤ 0, 1 - f s ≤ exp (w0 * s) := by
      set ψ : ℝ → ℝ := fun s ↦ (1 - f s) * exp (-w0 * s)
      have hψ_mono : MonotoneOn ψ (Iic 0) :=
        monotoneOn_of_hasDerivAt_nonneg (convex_Iic 0)
          (fun s hs ↦ by
            have h1 : HasDerivAt (fun t ↦ 1 - f t) ((1 - f s) * exp (-z s)) s := by
              convert (hasDerivAt_const s (1 : ℝ)).fun_sub (hf_deriv s (hIic hs)) using 1; ring
            have hlin : HasDerivAt (fun t ↦ -w0 * t) (-w0) s := by
              simpa using (hasDerivAt_id' s).const_mul (-w0)
            exact h1.fun_mul hlin.exp)
          (fun s hs ↦ by
            have hs' : s ≤ 0 := interior_subset hs
            rw [show (1 - f s) * exp (-z s) * exp (-w0 * s) + (1 - f s) * (exp (-w0 * s) * -w0) =
                (1 - f s) * (exp (-z s) - w0) * exp (-w0 * s) by ring]
            exact mul_nonneg (mul_nonneg (by linarith [hf_lt_one s hs'])
              (sub_nonneg.mpr (hw_ge_w0 s hs'))) (exp_pos _).le)
      intro s hs
      have hle := hψ_mono hs le_rfl hs
      simp only [ψ, f, hv0, zero_mul, sub_zero, mul_zero, exp_zero, mul_one] at hle
      have hcancel : exp (-w0 * s) * exp (w0 * s) = 1 := by rw [← exp_add]; simp
      calc 1 - f s = (1 - f s) * exp (-w0 * s) * exp (w0 * s) := by
            linear_combination -(1 - f s) * hcancel
        _ ≤ 1 * exp (w0 * s) := mul_le_mul_of_nonneg_right hle (exp_pos _).le
        _ = exp (w0 * s) := one_mul _
    have hf_tendsto : Tendsto f atBot (𝓝 1) := by
      have hexp0 : Tendsto (fun s ↦ 1 - exp (w0 * s)) atBot (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hw0_pos tendsto_id))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp0 tendsto_const_nhds
        (by filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs; linarith [h1f_le s hs])
        (by filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs; exact (hf_lt_one s hs).le)
    obtain ⟨s₀, hs₀_neg, hs₀_half⟩ : ∃ s₀ < (0 : ℝ), ∀ s ≤ s₀, (1 / 2 : ℝ) ≤ f s := by
      obtain ⟨M, hM⟩ := eventually_atBot.mp
        (hf_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      exact ⟨min M (-1), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
        fun s hs ↦ hM s (hs.trans (min_le_left _ _))⟩
    have hw_linear : ∀ s ≤ s₀, (1 / 2 : ℝ) * (s₀ - s) ≤ exp (-z s) := by
      have hanti : AntitoneOn (fun t ↦ exp (-z t) + (1 / 2 : ℝ) * t) (Iic s₀) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Iic s₀)
          (fun t ht ↦ (hw_deriv t (hIic (ht.trans hs₀_neg.le))).fun_add
            (by simpa using (hasDerivAt_id' t).const_mul (1 / 2 : ℝ)))
          (fun t ht ↦ by have h := hs₀_half t (interior_subset ht); simp only [f] at h; linarith)
      intro s hs; linarith [hanti hs le_rfl hs, exp_pos (-z s₀)]
    have hsub_atTop : Tendsto (fun s : ℝ ↦ s₀ - s) atBot atTop := by
      simpa [sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_left atBot s₀ tendsto_neg_atBot_atTop
    have hw_atTop : Tendsto (fun s ↦ exp (-z s)) atBot atTop :=
      tendsto_atTop_mono' atBot
        (by filter_upwards [eventually_le_atBot s₀] with s hs; exact hw_linear s hs)
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsub_atTop)
    have hz_atBot : Tendsto z atBot atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.comp hw_atTop)).congr fun s ↦ by
        simp only [Function.comp_apply, Real.log_exp, neg_neg]
    have hv_tendsto : Tendsto (fun s ↦ deriv z s) atBot (𝓝 0) :=
      (hf_tendsto.div_atTop hw_atTop).congr fun s ↦ by
        simp only [f]; field_simp [(exp_pos _).ne']
    have hslope_tendsto : Tendsto (fun s ↦ deriv z s / deriv y s) atBot (𝓝 1) := by
      have hsqrt : Tendsto (fun s ↦ Real.sqrt (1 - deriv z s ^ 2)) atBot (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hv_tendsto.pow 2)).sqrt
      have hq : Tendsto (fun s ↦ f s / Real.sqrt (1 - deriv z s ^ 2)) atBot (𝓝 1) := by
        simpa only [div_one] using (hf_tendsto.div hsqrt one_ne_zero).congr
          (f₂ := fun s ↦ f s / Real.sqrt (1 - deriv z s ^ 2)) fun _ ↦ rfl
      refine hq.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      have hcos_eq : cos (θ s) = Real.sqrt (1 - deriv z s ^ 2) := by
        rw [(hz s (hIic hs)).deriv, show 1 - sin (θ s) ^ 2 = cos (θ s) ^ 2 by
          linarith [sin_sq_add_cos_sq (θ s)], Real.sqrt_sq (hcos_pos s (hIic hs)).le]
      have hsr_ne : Real.sqrt (1 - deriv z s ^ 2) ≠ 0 := by
        rw [← hcos_eq]; exact (hcos_pos s (hIic hs)).ne'
      have hmul1 : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
      dsimp only [f]
      rw [(hy s (hIic hs)).deriv, hcos_eq,
        div_eq_div_iff hsr_ne (mul_ne_zero (exp_pos _).ne' hsr_ne)]
      linear_combination deriv z s * Real.sqrt (1 - deriv z s ^ 2) * hmul1
    have hasymp : ∃ c : ℝ, Tendsto (fun s ↦ z s - y s) atBot (𝓝 c) := by
      set s₁ := s₀ - 1
      set G : ℝ → ℝ := fun s ↦ exp (w0 * s) / w0 ^ 2 + 4 / (s₀ - s) ^ 2
      have hG_deriv : ∀ s ≤ s₁, HasDerivAt G (exp (w0 * s) / w0 + 8 / (s₀ - s) ^ 3) s :=
        fun s hs ↦ by
          have hs_lt : 0 < s₀ - s := by linarith
          have h1 : HasDerivAt (fun t ↦ exp (w0 * t) / w0 ^ 2) (exp (w0 * s) / w0) s := by
            convert (((hasDerivAt_id' s).const_mul w0).exp.div_const (w0 ^ 2)) using 1
            field_simp [hw0_pos.ne']
          have h2 : HasDerivAt (fun t ↦ 4 / (s₀ - t) ^ 2) (8 / (s₀ - s) ^ 3) s := by
            have hlin : HasDerivAt (fun t ↦ s₀ - t) (-1) s := by
              simpa using (hasDerivAt_const s s₀).fun_sub (hasDerivAt_id' s)
            convert (hasDerivAt_const s (4 : ℝ)).fun_div (hlin.pow 2)
              (pow_ne_zero 2 hs_lt.ne') using 1
            simp only [Pi.pow_apply]; field_simp [hs_lt.ne']; ring
          exact h1.fun_add h2
      have hzy_bound : ∀ s ≤ s₁,
          |deriv z s - deriv y s| ≤ exp (w0 * s) / w0 + 8 / (s₀ - s) ^ 3 := by
        intro s hs
        have hs0 : s ≤ s₀ := by linarith
        have hsI : s ∈ I := hIic (hs0.trans hs₀_neg.le)
        have hs_lt : 0 < s₀ - s := by linarith
        have hys : deriv y s = exp (z s) * Real.sqrt (1 - deriv z s ^ 2) := by
          rw [(hy s hsI).deriv, (hz s hsI).deriv, show 1 - sin (θ s) ^ 2 = cos (θ s) ^ 2 by
            linarith [sin_sq_add_cos_sq (θ s)], Real.sqrt_sq (hcos_pos s hsI).le]
        have hdiff : deriv z s - deriv y s =
            (f s - Real.sqrt (1 - deriv z s ^ 2)) / exp (-z s) := by
          rw [hys]; simp only [f]
          have h1 : exp (-z s) * exp (z s) = 1 := by rw [← exp_add]; simp
          rw [eq_div_iff (exp_pos _).ne']; linear_combination -Real.sqrt (1 - deriv z s ^ 2) * h1
        rw [hdiff, abs_div, abs_of_pos (exp_pos _)]
        have h1f_nn : 0 ≤ 1 - f s := by linarith [hf_lt_one s (hs0.trans hs₀_neg.le)]
        have h1s_nn : 0 ≤ 1 - Real.sqrt (1 - deriv z s ^ 2) := by
          linarith [Real.sqrt_le_sqrt (show 1 - deriv z s ^ 2 ≤ 1 by nlinarith), Real.sqrt_one]
        have htri : |f s - Real.sqrt (1 - deriv z s ^ 2)| ≤
            (1 - f s) + (1 - Real.sqrt (1 - deriv z s ^ 2)) := by
          calc |f s - Real.sqrt (1 - deriv z s ^ 2)|
              = |(1 - Real.sqrt (1 - deriv z s ^ 2)) - (1 - f s)| := by ring_nf
            _ ≤ |1 - Real.sqrt (1 - deriv z s ^ 2)| + |1 - f s| := abs_sub _ _
            _ = (1 - f s) + (1 - Real.sqrt (1 - deriv z s ^ 2)) := by
                rw [abs_of_nonneg h1s_nn, abs_of_nonneg h1f_nn]; ring
        have hterm1 : (1 - f s) / exp (-z s) ≤ exp (w0 * s) / w0 :=
          (div_le_div_of_nonneg_right (h1f_le s (hs0.trans hs₀_neg.le)) (exp_pos _).le).trans
            (div_le_div_of_nonneg_left (exp_pos _).le hw0_pos (hw_ge_w0 s (hs0.trans hs₀_neg.le)))
        have hsqrt_diff : 1 - Real.sqrt (1 - deriv z s ^ 2) ≤ deriv z s ^ 2 := by
          have hnn : 0 ≤ 1 - deriv z s ^ 2 := by have := hv_lt_one s hsI; nlinarith
          nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (1 - deriv z s ^ 2)]
        have hterm2 : (1 - Real.sqrt (1 - deriv z s ^ 2)) / exp (-z s) ≤ 8 / (s₀ - s) ^ 3 := by
          have hfs_le1 : f s ^ 2 ≤ 1 := by
            nlinarith [hs₀_half s hs0, hf_lt_one s (hs0.trans hs₀_neg.le)]
          have hdz_sq : deriv z s ^ 2 = f s ^ 2 / exp (-z s) ^ 2 := by
            simp only [f]; field_simp [(exp_pos _).ne']
          have hle1 : (1 - Real.sqrt (1 - deriv z s ^ 2)) / exp (-z s) ≤ 1 / exp (-z s) ^ 3 :=
            (div_le_div_of_nonneg_right hsqrt_diff (exp_pos _).le).trans <| by
              rw [show deriv z s ^ 2 / exp (-z s) = f s ^ 2 / exp (-z s) ^ 3 by rw [hdz_sq]; ring]
              exact div_le_div_of_nonneg_right hfs_le1 (pow_nonneg (exp_pos _).le 3)
          have hle2 : 1 / exp (-z s) ^ 3 ≤ 1 / ((1 / 2 : ℝ) * (s₀ - s)) ^ 3 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (pow_le_pow_left₀ (by positivity) (hw_linear s hs0) 3)
          have hrew : (1 : ℝ) / ((1 / 2 : ℝ) * (s₀ - s)) ^ 3 = 8 / (s₀ - s) ^ 3 := by
            field_simp [hs_lt.ne']; ring
          linarith
        calc |f s - Real.sqrt (1 - deriv z s ^ 2)| / exp (-z s)
            ≤ ((1 - f s) + (1 - Real.sqrt (1 - deriv z s ^ 2))) / exp (-z s) :=
              div_le_div_of_nonneg_right htri (exp_pos _).le
          _ = (1 - f s) / exp (-z s) + (1 - Real.sqrt (1 - deriv z s ^ 2)) / exp (-z s) :=
              add_div _ _ _
          _ ≤ exp (w0 * s) / w0 + 8 / (s₀ - s) ^ 3 := add_le_add hterm1 hterm2
      have hs₁_sub : Iic s₁ ⊆ I := fun s hs ↦ hIic ((show s ≤ s₀ - 1 from hs).trans (by linarith))
      set h1 : ℝ → ℝ := fun s ↦ G s + (z s - y s)
      set h2 : ℝ → ℝ := fun s ↦ G s - (z s - y s)
      have hh1_mono : MonotoneOn h1 (Iic s₁) :=
        monotoneOn_of_hasDerivAt_nonneg (convex_Iic s₁)
          (fun s hs ↦ (hG_deriv s hs).fun_add
            ((hz s (hs₁_sub hs)).differentiableAt.hasDerivAt.fun_sub
              (hy s (hs₁_sub hs)).differentiableAt.hasDerivAt))
          (fun s hs ↦ by linarith [(abs_le.mp (hzy_bound s (interior_subset hs))).1])
      have hh2_mono : MonotoneOn h2 (Iic s₁) :=
        monotoneOn_of_hasDerivAt_nonneg (convex_Iic s₁)
          (fun s hs ↦ (hG_deriv s hs).fun_sub
            ((hz s (hs₁_sub hs)).differentiableAt.hasDerivAt.fun_sub
              (hy s (hs₁_sub hs)).differentiableAt.hasDerivAt))
          (fun s hs ↦ by linarith [(abs_le.mp (hzy_bound s (interior_subset hs))).2])
      have hh1_bdd : BddBelow (h1 '' Iic s₁) := ⟨-h2 s₁, by
        rintro _ ⟨s, hs, rfl⟩
        have hGnn : 0 ≤ G s := by simp only [G]; positivity
        have hsum : h1 s + h2 s = 2 * G s := by simp only [h1, h2]; ring
        linarith [hh2_mono hs le_rfl hs]⟩
      have hG_tend : Tendsto G atBot (𝓝 0) := by
        have ht1 : Tendsto (fun s ↦ exp (w0 * s) / w0 ^ 2) atBot (𝓝 0) := by
          have h1 := tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hw0_pos tendsto_id)
          simpa using h1.div_const (w0 ^ 2)
        have ht2 : Tendsto (fun s ↦ 4 / (s₀ - s) ^ 2) atBot (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub_atTop)
        simpa using ht1.add ht2
      exact ⟨sInf (h1 '' Iic s₁), by
        simpa [h1] using (tendsto_sInf_of_monotoneOn_Iic hh1_mono hh1_bdd).sub hG_tend⟩
    exact ⟨hz_atBot, hf_tendsto, hv_tendsto, hslope_tendsto, hasymp⟩

/-! ### Existence and maximality of solutions with a horizontal tangent -/

private abbrev Fase1State := Fin 2 → ℝ

private def fase1Vec (p : Fase1State) : Fase1State :=
  fun i ↦ if i = 0 then p 0 ^ 2 + p 0 * p 1 - 1 else -p 0 * p 1

private theorem contMDiff_fase1Vec :
    ContMDiff 𝓘(ℝ, Fase1State) 𝓘(ℝ, Fase1State).tangent 1
      (fun y : Fase1State ↦ (⟨y, fase1Vec y⟩ : TangentBundle 𝓘(ℝ, Fase1State) Fase1State)) := by
  have hf : ContDiff ℝ 1 fase1Vec := by
    rw [contDiff_pi]
    intro i; fin_cases i <;> dsimp [fase1Vec] <;> fun_prop
  rw [contMDiff_iff]
  refine ⟨(tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fase1State)).symm.continuous.comp
      (continuous_id.prodMk hf.continuous), fun x y ↦ ?_⟩
  have h : (↑(extChartAt 𝓘(ℝ, Fase1State).tangent y) ∘
      (fun z ↦ (⟨z, fase1Vec z⟩ : TangentBundle 𝓘(ℝ, Fase1State) Fase1State)) ∘
      ↑(extChartAt 𝓘(ℝ, Fase1State) x).symm) = fun z ↦ (z, fase1Vec z) := by
    funext z; simp [extChartAt, Bundle.TotalSpace.toProd]; rfl
  rw [h]
  exact (contDiff_id.prodMk hf).contDiffOn

private theorem hasDerivAt_maximalIntegralCurve_fase1Vec (p₀ : Fase1State) {s : ℝ}
    (hs : s ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, Fase1State)) fase1Vec p₀) :
    HasDerivAt (maximalIntegralCurve (I := 𝓘(ℝ, Fase1State)) fase1Vec p₀)
      (fase1Vec (maximalIntegralCurve (I := 𝓘(ℝ, Fase1State)) fase1Vec p₀ s)) s := by
  have hint := isMIntegralCurveOn_maximalIntegralCurve (I := 𝓘(ℝ, Fase1State))
    contMDiff_fase1Vec (x := p₀)
  have hopen := isOpen_maximalIntegralCurveInterval (I := 𝓘(ℝ, Fase1State))
    (v := fase1Vec) (x := p₀)
  exact ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hint) s hs).hasDerivAt
    (hopen.mem_nhds hs)

/-- **Existence of maximal `F₁`-invariant extrinsic `F₂`-soliton with horizontal tangent
(Theorem 5.5 non-vacuity and completeness)**: for every `(y₀, z₀) ∈ ℝ²`, there exist a finite
positive blowup time `s₁ ∈ (0, 1 / min (e^{-z₀}) 1]`, a finite limit height `z₁`, and an arc-length
curve `(y, z, θ)` on `(-∞, s₁)` generating an extrinsic `F₂`-soliton with `y(0) = y₀`, `z(0) = z₀`,
`θ(0) = 0`, vertical velocity `θ(s) → -π/2` and finite height `z(s) → z₁` as `s → s₁⁻`, and
infinite descent `z(s) → -∞` with slope-`1` asymptote as `s → -∞`. -/
theorem exists_maximal_f1_inv_f2_extrinsic_soliton (y₀ z₀ : ℝ) :
    ∃ (s₁ z₁ : ℝ) (y z θ : ℝ → ℝ),
      0 < s₁ ∧ s₁ ≤ 1 / min (exp (-z₀)) 1 ∧
      IsF1ArcLengthOn (Iio s₁) y z θ ∧
      IsExtrinsicSoliton (psiF1 y z) F₂ (Iio s₁ ×ˢ univ) ∧
      y 0 = y₀ ∧ z 0 = z₀ ∧ θ 0 = 0 ∧
      Tendsto z (𝓝[<] s₁) (𝓝 z₁) ∧
      Tendsto θ (𝓝[<] s₁) (𝓝 (-Real.pi / 2)) ∧
      Tendsto z atBot atBot ∧
      Tendsto (fun s ↦ deriv z s / deriv y s) atBot (𝓝 1) ∧
      ∃ c : ℝ, Tendsto (fun s ↦ z s - y s) atBot (𝓝 c) := by
  set p₀ : Fase1State := fun i ↦ if i = 0 then 0 else exp (-z₀)
  set γ : ℝ → Fase1State := maximalIntegralCurve (I := 𝓘(ℝ, Fase1State)) fase1Vec p₀
  set J : Set ℝ := maximalIntegralCurveInterval (I := 𝓘(ℝ, Fase1State)) fase1Vec p₀
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_conv : Convex ℝ J := ordConnected_maximalIntegralCurveInterval.convex
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval contMDiff_fase1Vec.contMDiffAt
  have hγ0 : γ 0 = p₀ := maximalIntegralCurve_zero
  set v : ℝ → ℝ := fun s ↦ γ s 0
  set w : ℝ → ℝ := fun s ↦ γ s 1
  have hv0 : v 0 = 0 := by simp [v, hγ0, p₀]
  have hw0 : w 0 = exp (-z₀) := by simp [w, hγ0, p₀]
  have hv_d : ∀ s ∈ J, HasDerivAt v (v s ^ 2 + v s * w s - 1) s := fun s hs ↦ by
    simpa [Function.comp_def, v, w, γ, fase1Vec] using
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (γ s)).comp_hasDerivAt s
        (hasDerivAt_maximalIntegralCurve_fase1Vec p₀ hs)
  have hw_d : ∀ s ∈ J, HasDerivAt w (-v s * w s) s := fun s hs ↦ by
    simpa [Function.comp_def, v, w, γ, fase1Vec] using
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (γ s)).comp_hasDerivAt s
        (hasDerivAt_maximalIntegralCurve_fase1Vec p₀ hs)
  have hw_pos : ∀ s ∈ J, 0 < w s := by
    set φ : ℝ → ℝ := fun s ↦ w s * exp (∫ τ in (0 : ℝ)..s, v τ)
    have hv_cont : ContinuousOn v J := fun s hs ↦ (hv_d s hs).continuousAt.continuousWithinAt
    have hφ_d : ∀ s ∈ J, HasDerivAt φ 0 s := fun s hs ↦ by
      convert (hw_d s hs).fun_mul
        (hasDerivAt_integral_of_continuousOn_open hJ_open hJ_conv h0J hs hv_cont).exp using 1
      ring
    intro s hs
    have hconst : φ s = exp (-z₀) := by
      simpa [φ, hw0] using is_const_of_hasDerivAt_zero hJ_conv hφ_d hs h0J
    exact pos_of_mul_pos_left (show 0 < φ s by rw [hconst]; exact exp_pos _) (exp_pos _).le
  obtain ⟨hv_neg, hv_pos⟩ := fase1_v_sign_of_zero hJ_conv h0J hv_d hv0
  have hv_lt_one_left : ∀ s ∈ J, s ≤ 0 → v s < 1 := fun s hs hsle ↦ by
    have hsub : Icc s 0 ⊆ J := by
      simpa [uIcc_of_le hsle] using hJ_conv.ordConnected.uIcc_subset hs h0J
    exact lt_const_on_Icc_of_right_barrier (fun t ht ↦ hv_d t (hsub ht))
      (by rw [hv0]; exact one_pos)
      (fun t ht h1 ↦ by rw [h1]; linarith [hw_pos t (hsub ht)]) s ⟨le_rfl, hsle⟩
  have hIic_sub : Iic (0 : ℝ) ⊆ J := by
    by_contra hnot
    have hbdd : BddBelow J := by
      rw [not_subset] at hnot; obtain ⟨s, hs0, hsJ⟩ := hnot
      exact ⟨s, fun t ht ↦ by
        by_contra hlt; push Not at hlt
        exact hsJ (hJ_conv.ordConnected.uIcc_subset ht h0J
          (by rw [uIcc_of_le (hlt.le.trans hs0)]; exact ⟨hlt.le, hs0⟩))⟩
    set a := sInf J
    have ha_glb : IsGLB J a := isGLB_csInf ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, ha_neg, hIoo_sub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB ha_glb
    have hIoc_sub : Ioc a 0 ⊆ J := fun t ht ↦
      (eq_or_lt_of_le ht.2).elim (· ▸ h0J) fun hlt ↦ hIoo_sub ⟨ht.1, hlt.trans (by linarith)⟩
    have hanti : AntitoneOn w (Ioc a 0) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ioc a 0) (fun t ht ↦ hw_d t (hIoc_sub ht))
        fun t ht ↦ by
          rw [interior_Ioc] at ht
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (hv_pos t (hIoc_sub ⟨ht.1, ht.2.le⟩) ht.2).le)
            (hw_pos t (hIoc_sub ⟨ht.1, ht.2.le⟩)).le
    have hmono : MonotoneOn (fun t ↦ w t * exp t) (Ioc a 0) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Ioc a 0)
        (fun t ht ↦ (hw_d t (hIoc_sub ht)).fun_mul (hasDerivAt_exp t))
        fun t ht ↦ by
          rw [interior_Ioc] at ht
          rw [show -v t * w t * exp t + w t * exp t = (1 - v t) * w t * exp t by ring]
          exact mul_nonneg (mul_nonneg
            (by linarith [hv_lt_one_left t (hIoc_sub ⟨ht.1, ht.2.le⟩) ht.2.le])
            (hw_pos t (hIoc_sub ⟨ht.1, ht.2.le⟩)).le) (exp_pos _).le
    set K : Set Fase1State :=
      Set.pi univ (Fin.cases (Icc 0 1) (fun _ ↦ Icc (w 0) (w 0 * exp (-a))))
    have hev := eventually_notMem_nhdsGT_maximalIntegralCurve contMDiff_fase1Vec ha_glb
      (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc : IsCompact K)
    have hmem : ∀ᶠ s in 𝓝[>] a, γ s ∈ K := by
      filter_upwards [Ioo_mem_nhdsGT ha_neg] with s hs
      have hsJ := hIoc_sub ⟨hs.1, hs.2.le⟩
      intro i _; fin_cases i
      · exact ⟨(hv_pos s hsJ hs.2).le, (hv_lt_one_left s hsJ hs.2.le).le⟩
      · refine ⟨hanti ⟨hs.1, hs.2.le⟩ ⟨ha_neg, le_rfl⟩ hs.2.le, ?_⟩
        have hle := hmono ⟨hs.1, hs.2.le⟩ ⟨ha_neg, le_rfl⟩ hs.2.le
        simp only [exp_zero, mul_one] at hle
        have hc : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
        have hws : w s ≤ w 0 * exp (-s) := by
          have := mul_le_mul_of_nonneg_right hle (exp_pos (-s)).le
          rwa [mul_assoc, hc, mul_one] at this
        exact hws.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hs.1]))
          (by rw [hw0]; exact (exp_pos _).le))
    obtain ⟨_, h1, h2⟩ := (hev.and hmem).exists
    exact h1 h2
  have hex_hit : ∃ s ∈ J, 0 < s ∧ v s ≤ -1 := by
    by_contra hno; push Not at hno
    have hbdd_above : BddAbove J := ⟨1 / min (w 0) 1, fun s hs ↦ by
      by_cases hpos : 0 < s
      · have hsub : Ico 0 s ⊆ J := fun t ht ↦ hJ_conv.ordConnected.uIcc_subset h0J hs
          (by rw [uIcc_of_le hpos.le]; exact ⟨ht.1, ht.2.le⟩)
        exact (fase1_right_bound hpos hsub hv_d hw_d hv0 (by rw [hw0]; exact exp_pos _)
          (fun t ht ↦ (eq_or_lt_of_le ht.1).elim
            (fun h ↦ by rw [← h, hv0]; exact ⟨by norm_num, le_rfl⟩)
            (fun htpos ↦ ⟨hno t (hsub ht) htpos, (hv_neg t (hsub ht) htpos).le⟩))
          (fun t ht ↦ hw_pos t (hsub ht))).2.2
      · have : (0 : ℝ) ≤ 1 / min (w 0) 1 := by
          rw [hw0]; exact div_nonneg zero_le_one (le_min (exp_pos _).le zero_le_one)
        linarith⟩
    set b := sSup J
    have hb_lub : IsLUB J b := isLUB_csSup ⟨0, h0J⟩ hbdd_above
    obtain ⟨_, _, hb_pos, hIoo_sub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb_lub
    have hIco_sub : Ico 0 b ⊆ J := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ h0J) (fun hpos ↦ hIoo_sub ⟨by linarith, ht.2⟩)
    have hmono : MonotoneOn w (Ico 0 b) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 b) (fun t ht ↦ hw_d t (hIco_sub ht))
        fun t ht ↦ by
          rw [interior_Ico] at ht
          exact mul_nonneg (neg_nonneg.mpr (hv_neg t (hIco_sub ⟨ht.1.le, ht.2⟩) ht.1).le)
            (hw_pos t (hIco_sub ⟨ht.1.le, ht.2⟩)).le
    have hanti : AntitoneOn (fun t ↦ w t * exp (-t)) (Ico 0 b) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ico 0 b)
        (fun t ht ↦ (hw_d t (hIco_sub ht)).fun_mul (hasDerivAt_neg t).exp)
        fun t ht ↦ by
          rw [interior_Ico] at ht
          rw [show -v t * w t * exp (-t) + w t * (exp (-t) * -1) =
              -(v t + 1) * w t * exp (-t) by ring]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [hno t (hIco_sub ⟨ht.1.le, ht.2⟩) ht.1])
            (hw_pos t (hIco_sub ⟨ht.1.le, ht.2⟩)).le) (exp_pos _).le
    set K : Set Fase1State :=
      Set.pi univ (Fin.cases (Icc (-1) 0) (fun _ ↦ Icc (w 0) (w 0 * exp b)))
    have hev := eventually_notMem_nhdsLT_maximalIntegralCurve contMDiff_fase1Vec hb_lub
      (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc : IsCompact K)
    have hmem : ∀ᶠ s in 𝓝[<] b, γ s ∈ K := by
      filter_upwards [Ioo_mem_nhdsLT hb_pos] with s hs
      have hsJ := hIco_sub ⟨hs.1.le, hs.2⟩
      intro i _; fin_cases i
      · exact ⟨(hno s hsJ hs.1).le, (hv_neg s hsJ hs.1).le⟩
      · refine ⟨hmono ⟨le_rfl, hb_pos⟩ ⟨hs.1.le, hs.2⟩ hs.1.le, ?_⟩
        have hle := hanti ⟨le_rfl, hb_pos⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
        simp only [neg_zero, exp_zero, mul_one] at hle
        have hc : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
        have hws : w s ≤ w 0 * exp s := by
          have := mul_le_mul_of_nonneg_right hle (exp_pos s).le
          rwa [mul_assoc, hc, mul_one] at this
        exact hws.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs.2.le)
          (by rw [hw0]; exact (exp_pos _).le))
    obtain ⟨_, h1, h2⟩ := (hev.and hmem).exists
    exact h1 h2
  obtain ⟨s_hit, hs_hit_J, hs_hit_pos, hs_hit_le⟩ := hex_hit
  set S_hit := {t ∈ Icc 0 s_hit | v t ≤ -1}
  have hsub_hit : Icc 0 s_hit ⊆ J := by
    simpa [uIcc_of_le hs_hit_pos.le] using hJ_conv.ordConnected.uIcc_subset h0J hs_hit_J
  have hS_hit_bdd : BddBelow S_hit := ⟨0, fun t ht ↦ ht.1.1⟩
  set s₁ := sInf S_hit
  have hs₁_in : s₁ ∈ S_hit :=
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun t ht ↦ (hv_d t (hsub_hit ht)).continuousAt.continuousWithinAt)
      isClosed_Icc isClosed_Iic).csInf_mem
      ⟨s_hit, ⟨hs_hit_pos.le, le_rfl⟩, hs_hit_le⟩ hS_hit_bdd
  have hs₁_J : s₁ ∈ J := hsub_hit hs₁_in.1
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_in.1.1 fun h0eq ↦ by
    have := hs₁_in.2; rw [← h0eq, hv0] at this; linarith
  have hv_gt_neg1 : ∀ s ∈ Ico 0 s₁, -1 < v s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact not_lt.mpr (csInf_le hS_hit_bdd ⟨⟨hs.1, hs.2.le.trans hs₁_in.1.2⟩, hle⟩) hs.2
  have hvs₁ : v s₁ = -1 := le_antisymm hs₁_in.2
    (ge_of_tendsto ((hv_d s₁ hs₁_J).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [Ioo_mem_nhdsLT hs₁_pos] with s hs; exact (hv_gt_neg1 s ⟨hs.1.le, hs.2⟩).le))
  have hIio_sub : Iio s₁ ⊆ J := fun s hs ↦
    if hle : s ≤ 0 then hIic_sub hle else hsub_hit ⟨le_of_not_ge hle, hs.le.trans hs₁_in.1.2⟩
  have hv_in_Ioo : ∀ s ∈ Iio s₁, v s ∈ Ioo (-1 : ℝ) 1 := fun s hs ↦ by
    by_cases hle : s ≤ 0
    · refine ⟨?_, hv_lt_one_left s (hIic_sub hle) hle⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hv0]; norm_num
      · linarith [hv_pos s (hIic_sub hle) hlt]
    · exact ⟨hv_gt_neg1 s ⟨le_of_not_ge hle, hs⟩,
        lt_trans (hv_neg s (hIio_sub hs) (lt_of_not_ge hle)) one_pos⟩
  set z : ℝ → ℝ := fun s ↦ -Real.log (w s)
  set θ : ℝ → ℝ := fun s ↦ Real.arcsin (v s)
  set y : ℝ → ℝ := fun s ↦ y₀ + ∫ τ in (0 : ℝ)..s, exp (z τ) * cos (θ τ)
  have hz_d : ∀ s ∈ Iio s₁, HasDerivAt z (sin (θ s)) s := fun s hs ↦ by
    have hws_pos := hw_pos s (hIio_sub hs)
    rw [Real.sin_arcsin (hv_in_Ioo s hs).1.le (hv_in_Ioo s hs).2.le]
    convert ((hw_d s (hIio_sub hs)).log hws_pos.ne').fun_neg using 1
    field_simp [hws_pos.ne']
  have hθ_d : ∀ s ∈ Iio s₁,
      HasDerivAt θ ((v s ^ 2 + v s * w s - 1) / Real.sqrt (1 - v s ^ 2)) s := fun s hs ↦ by
    have hcomp := (Real.hasDerivAt_arcsin (hv_in_Ioo s hs).1.ne' (hv_in_Ioo s hs).2.ne).comp s
      (hv_d s (hIio_sub hs))
    simpa only [θ, Function.comp_def, div_eq_inv_mul, mul_comm, one_mul] using hcomp
  have hy_d : ∀ s ∈ Iio s₁, HasDerivAt y (exp (z s) * cos (θ s)) s := fun s hs ↦ by
    have hcont : ContinuousOn (fun τ ↦ exp (z τ) * cos (θ τ)) (Iio s₁) := fun τ hτ ↦
      ((Real.continuous_exp.continuousAt.comp (hz_d τ hτ).continuousAt).mul
        (Real.continuous_cos.continuousAt.comp (hθ_d τ hτ).continuousAt)).continuousWithinAt
    have h' := hasDerivAt_integral_of_continuousOn_open isOpen_Iio (convex_Iio s₁) hs₁_pos hs hcont
    simpa [y] using h'.const_add y₀
  have harc : IsF1ArcLengthOn (Iio s₁) y z θ :=
    (isF1ArcLengthOn_iff _ _ _ _).mpr
      ⟨isOpen_Iio, hy_d, hz_d, fun s hs ↦ (hθ_d s hs).differentiableAt⟩
  have hsol : IsExtrinsicSoliton (psiF1 y z) F₂ (Iio s₁ ×ˢ univ) := by
    rw [(prop_f1_inv_f2_soliton_iff harc).1]
    intro s hs
    obtain ⟨hv1, hv2⟩ := hv_in_Ioo s hs
    have h1v : 0 < 1 - v s ^ 2 := by nlinarith
    have hexpz : exp (-z s) = w s := by
      simp only [z, neg_neg]; exact Real.exp_log (hw_pos s (hIio_sub hs))
    rw [(hθ_d s hs).deriv, Real.cos_arcsin (v s), Real.sin_arcsin hv1.le hv2.le,
      hexpz, Real.sq_sqrt h1v.le]
    field_simp [(Real.sqrt_pos.mpr h1v).ne']; ring
  have hy0 : y 0 = y₀ := by simp [y]
  have hz0 : z 0 = z₀ := by simp [z, hw0, Real.log_exp]
  have hθ0 : θ 0 = 0 := by simp [θ, hv0, Real.arcsin_zero]
  have hthm := thm_f1_inv_f2_extrinsic_horizontal_tangent (convex_Iio s₁) hs₁_pos harc hsol hθ0
  have hb_le : s₁ ≤ 1 / min (exp (-z₀)) 1 := by
    rw [← hz0]; exact (hthm.2.2.2.1 s₁ hs₁_pos fun _ hs ↦ hs.2).1
  have hz_tend : Tendsto z (𝓝[<] s₁) (𝓝 (-Real.log (w s₁))) :=
    ((hw_d s₁ hs₁_J).continuousAt.log (hw_pos s₁ hs₁_J).ne').neg.tendsto.mono_left
      nhdsWithin_le_nhds
  have hθ_tend : Tendsto θ (𝓝[<] s₁) (𝓝 (-Real.pi / 2)) := by
    have hv_tend : Tendsto v (𝓝[<] s₁) (𝓝 (-1)) := by
      rw [← hvs₁]; exact (hv_d s₁ hs₁_J).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [θ, Function.comp_def, Real.arcsin_neg, Real.arcsin_one, ← neg_div] using
      (Real.continuous_arcsin.tendsto (-1)).comp hv_tend
  obtain ⟨hz_bot, _, _, hslope_bot, hasymp_bot⟩ :=
    hthm.2.2.2.2 (fun s hs ↦ lt_of_le_of_lt hs hs₁_pos)
  exact ⟨s₁, -Real.log (w s₁), y, z, θ, hs₁_pos, hb_le, harc, hsol, hy0, hz0, hθ0,
    hz_tend, hθ_tend, hz_bot, hslope_bot, hasymp_bot⟩

/-! ### Remark 5.6: Positive-velocity trajectories without horizontal tangent -/

/-- **Remark 5.6**: If `(v, w)` solves Eq. (22) on `[0, ∞)` with `v(s) > 0` and `w(s) > 0`
for all `s ≥ 0`, then `w` is strictly decreasing on `[0, ∞)` and `w(s) → 0` as `s → +∞`. -/
theorem remark_f1_inv_f2_extrinsic_no_horiz_tangent {v w : ℝ → ℝ}
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt v (v s ^ 2 + v s * w s - 1) s)
    (hw : ∀ s ∈ Ici (0 : ℝ), HasDerivAt w (-v s * w s) s)
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < v s ∧ 0 < w s) :
    StrictAntiOn w (Ici (0 : ℝ)) ∧ Tendsto w atTop (𝓝 0) := by
  have hw_anti : StrictAntiOn w (Ici (0 : ℝ)) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ici 0) hw fun s hs ↦
      mul_neg_of_neg_of_pos (neg_neg_of_pos (hpos s (interior_subset hs)).1)
        (hpos s (interior_subset hs)).2
  have hw_bdd : BddBelow (w '' Ici (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hpos s hs).2.le⟩
  set w_inf := sInf (w '' Ici (0 : ℝ))
  have hw_inf_nonneg : 0 ≤ w_inf :=
    le_csInf ⟨w 0, 0, le_rfl, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact (hpos s hs).2.le)
  have hw_ge_inf : ∀ s ≥ 0, w_inf ≤ w s := fun s hs ↦ csInf_le hw_bdd ⟨s, hs, rfl⟩
  have hw_tend : Tendsto w atTop (𝓝 w_inf) := by
    have himg : (fun s ↦ w (-s)) '' Iic (0 : ℝ) = w '' Ici (0 : ℝ) := by
      ext y; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨-s, neg_nonneg.mpr hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨-s, neg_nonpos.mpr hs, by simp⟩
    have hmono : MonotoneOn (fun s ↦ w (-s)) (Iic (0 : ℝ)) := fun a ha b hb hab ↦
      hw_anti.antitoneOn (neg_nonneg.mpr hb) (neg_nonneg.mpr ha) (neg_le_neg hab)
    simpa [Function.comp_def, himg] using
      (tendsto_sInf_of_monotoneOn_Iic hmono (himg ▸ hw_bdd)).comp tendsto_neg_atTop_atBot
  have hw_inf_zero : w_inf = 0 := by
    by_contra hne
    have hinf_pos : 0 < w_inf := lt_of_le_of_ne hw_inf_nonneg (Ne.symm hne)
    have hv_tend_zero : Tendsto v atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hdiff_tend : Tendsto (fun s ↦ w s - w (s + ε / 2)) atTop (𝓝 0) := by
        simpa using hw_tend.sub (hw_tend.comp (tendsto_id.atTop_add tendsto_const_nhds))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_tend.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) * (ε / 2) * w_inf)))
      refine ⟨max N 0, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := le_trans (le_max_right _ _) hs
      rw [Real.dist_eq, sub_zero, abs_of_pos (hpos s hs0).1]
      by_contra hge; push Not at hge
      have hv_ge : ∀ t ∈ Icc s (s + ε / 2), ε / 2 ≤ v t := by
        have hmono : MonotoneOn (fun x ↦ v x + x) (Icc s (s + ε / 2)) :=
          monotoneOn_of_hasDerivAt_nonneg (convex_Icc _ _)
            (fun x hx ↦ (hv x (hs0.trans hx.1)).fun_add (hasDerivAt_id' x))
            (fun x hx ↦ by have := hpos x (hs0.trans (interior_subset hx).1); nlinarith)
        intro t ht; linarith [hmono ⟨le_rfl, by linarith⟩ ht ht.1, ht.2]
      have hw_drop : (ε / 2) * (ε / 2) * w_inf ≤ w s - w (s + ε / 2) := by
        set m := (ε / 2) * w_inf
        have hanti : AntitoneOn (fun x ↦ w x + m * x) (Icc s (s + ε / 2)) :=
          antitoneOn_of_hasDerivAt_nonpos (convex_Icc _ _)
            (fun x hx ↦ (hw x (hs0.trans hx.1)).fun_add
              (by simpa using (hasDerivAt_id' x).const_mul m))
            (fun x hx ↦ by
              have hx' := interior_subset hx
              have hprod : m ≤ v x * w x :=
                mul_le_mul (hv_ge x hx') (hw_ge_inf x (hs0.trans hx'.1)) hinf_pos.le
                  (hpos x (hs0.trans hx'.1)).1.le
              linarith)
        have hstep := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        simp only [m] at hstep; linarith
      linarith [hN s (le_trans (le_max_left _ _) hs)]
    have hv'_tend : Tendsto (fun s ↦ v s ^ 2 + v s * w s - 1) atTop (𝓝 (-1)) := by
      simpa using ((hv_tend_zero.pow 2).add (hv_tend_zero.mul hw_tend)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      (hv'_tend.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2)))
    set S₀ := max S 0
    have hS₀0 : 0 ≤ S₀ := le_max_right _ _
    have hanti_v : AntitoneOn (fun x ↦ v x + (1 / 2 : ℝ) * x) (Ici S₀) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ici S₀)
        (fun x hx ↦ (hv x (hS₀0.trans hx)).fun_add
          (by simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)))
        (fun x hx ↦ by linarith [hS x ((le_max_left S 0).trans (interior_subset hx))])
    set T := S₀ + 2 * v S₀ + 1
    have hT_ge : S₀ ≤ T := by linarith [(hpos S₀ hS₀0).1]
    linarith [hanti_v le_rfl hT_ge hT_ge, (hpos T (hS₀0.trans hT_ge)).1]
  exact ⟨hw_anti, hw_inf_zero ▸ hw_tend⟩

end Papers.arxiv_2605_17097

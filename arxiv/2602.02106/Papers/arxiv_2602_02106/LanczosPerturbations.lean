module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff Murugan, Hendrik J. R. van Zyl, "A
   Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics", arXiv:2602.02106 (v2),
   https://arxiv.org/abs/2602.02106. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2602_02106.SemiclassicalFlow

/-!
# Lanczos Deformations: Marginal and Relevant Regimes

Formalization of Section 6.2, Classes 3 and 4 (marginal `1 / log n` slope deformation and relevant
sublinear `n ^ γ` deformation, lines 953--1028) of Murugan and van Zyl (`arXiv:2602.02106v2`),
*A Schwinger-Keldysh Formulation of Semiclassical Operator Dynamics*, under standard Lean axioms.

## Main Results

- **Class 3 (Marginal `1 / log n` Slope Deformation)**: `marginalLambdaEff`,
  `marginal_eff_exponent_deriv`, `marginal_eff_exponent_ratio_tendsto`, `marginal_ode_equiv`,
  `marginal_implicit_solution`, and `marginal_asymptotic_growth`.
- **Class 4 (Relevant Sublinear Power-Law Deformation)**: `relevant_hasDerivAt`,
  `relevant_deriv_tendsto_zero`, `relevant_angular_freeze`, `relevantRadialSol`,
  `relevantRadialSol_zero`, `relevant_radial_hasDerivAt`, `relevant_radial_trajectory`,
  `relevant_radial_asymptotic`, and `relevant_instability_tendsto_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_02106

open Filter Real
open scoped Topology

/-! ### Internal Calculus Helpers -/

private theorem monotoneOn_Ici_of_deriv {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, a ≤ x → 0 ≤ f' x) :
    MonotoneOn f (Set.Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact fun x hx ↦ by rw [(hf x hx.le).deriv]; exact hf' x hx.le

private theorem antitoneOn_Ici_of_deriv {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f (f' x) x) (hf' : ∀ x, a ≤ x → f' x ≤ 0) :
    AntitoneOn f (Set.Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact fun x hx ↦ by rw [(hf x hx.le).deriv]; exact hf' x hx.le

private theorem const_on_Ici_of_deriv_zero {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivAt f 0 x) {t : ℝ} (ht : a ≤ t) : f t = f a :=
  le_antisymm (antitoneOn_Ici_of_deriv hf (fun _ _ ↦ le_rfl) Set.self_mem_Ici ht ht)
    (monotoneOn_Ici_of_deriv hf (fun _ _ ↦ le_rfl) Set.self_mem_Ici ht ht)

private theorem const_on_Ici_of_hasDerivWithinAt_zero {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f 0 (Set.Ici a) x) {t : ℝ} (ht : a ≤ t) :
    f t = f a := by
  have hcont : ContinuousOn f (Set.Ici a) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici a), HasDerivAt f 0 x := fun x hx ↦ by
    rw [interior_Ici] at hx
    exact (hf x hx.le).hasDerivAt (Ici_mem_nhds hx)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici a)) :=
    fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ici a) :=
    monotoneOn_of_deriv_nonneg (convex_Ici a) hcont hdiff
      fun x hx ↦ by rw [(hderiv x hx).deriv]
  have hanti : AntitoneOn f (Set.Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a) hcont hdiff
      fun x hx ↦ by rw [(hderiv x hx).deriv]
  exact le_antisymm (hanti Set.self_mem_Ici ht ht) (hmono Set.self_mem_Ici ht ht)

/-! ### Class 3: Marginal `1 / log n` Slope Deformation -/

/-- Effective instability exponent `λ_eff(x) = 2 * b'(x)` for
`b(x) = α * x * (1 + ε / log x)`. -/
@[nolint defsWithUnderscore]
def marginalLambdaEff (α ε x : ℝ) : ℝ :=
  2 * (α * (1 + ε / Real.log x - ε / Real.log x ^ 2))

theorem marginalLambdaEff_def :
    marginalLambdaEff =
      fun α ε x ↦ 2 * (α * (1 + ε / Real.log x - ε / Real.log x ^ 2)) := by
  rfl

@[simp]
theorem marginalLambdaEff_apply (α ε x : ℝ) :
    marginalLambdaEff α ε x = 2 * (α * (1 + ε / Real.log x - ε / Real.log x ^ 2)) := by
  rw [marginalLambdaEff]

/-- Derivative `b'(x) = marginalLambdaEff α ε x / 2` for `x > 1`. -/
theorem marginal_eff_exponent_deriv {α ε x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun s ↦ α * s * (1 + ε / Real.log s)) (marginalLambdaEff α ε x / 2) x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hinv := (Real.hasDerivAt_log hx_pos.ne').inv (Real.log_pos hx).ne'
  have hfac : HasDerivAt (fun s ↦ 1 + ε / Real.log s) (ε * (-x⁻¹ / Real.log x ^ 2)) x := by
    simpa [div_eq_mul_inv] using (hinv.const_mul ε).const_add 1
  refine (((hasDerivAt_id x).const_mul α).fun_mul hfac).congr_deriv ?_
  rw [marginalLambdaEff_apply]; simp only [id_eq]; have := hx_pos.ne'; field_simp; ring

/-- Ratio `λ_eff(x) / (2 * α * (1 + ε / log x)) → 1` as `x → ∞` for `α ≠ 0`. -/
theorem marginal_eff_exponent_ratio_tendsto {α ε : ℝ} (hα : α ≠ 0) :
    Tendsto (fun x ↦ marginalLambdaEff α ε x / (2 * α * (1 + ε / Real.log x))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ ε / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ ↦ ε / Real.log x ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa [sq, div_eq_mul_inv, mul_assoc] using h1.mul hinv
  have hnum : Tendsto (fun x ↦ marginalLambdaEff α ε x) atTop (𝓝 (2 * α)) := by
    simpa [marginalLambdaEff_apply] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).add h1).sub h2).const_mul α).const_mul 2
  have hden : Tendsto (fun x ↦ 2 * α * (1 + ε / Real.log x)) atTop (𝓝 (2 * α)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).const_mul (2 * α)
  have h2α : (2 * α : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hα
  have hdiv : Tendsto ((fun x ↦ marginalLambdaEff α ε x) /
      fun x ↦ 2 * α * (1 + ε / Real.log x)) atTop (𝓝 1) := by
    simpa [div_self h2α] using hnum.div hden h2α
  exact hdiv

/-- Exact log-variable ODE equivalence `n(t) = exp(u(t))` for the marginal deformation. -/
theorem marginal_ode_equiv {α ε : ℝ} {u : ℝ → ℝ} (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (u s))
        (2 * α * Real.exp (u t) * (1 + ε / Real.log (Real.exp (u t)))) t ↔
      HasDerivAt u (2 * α * (1 + ε / u t)) t := by
  simp only [Real.log_exp]
  refine ⟨fun hn ↦ ?_, fun hu ↦ hu.exp.congr_deriv (by ring)⟩
  have hlog := hn.log (Real.exp_pos (u t)).ne'
  rw [show (fun s ↦ Real.log (Real.exp (u s))) = u from
    funext fun s ↦ Real.log_exp (u s)] at hlog
  exact hlog.congr_deriv (by have := (Real.exp_pos (u t)).ne'; field_simp)

private theorem mvt_log_shift_lt {ε a b : ℝ} (ha : max 0 (-ε) < a) (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b,
      ((b - ε * Real.log (b + ε)) - (a - ε * Real.log (a + ε))) / (b - a) = ξ / (ξ + ε) := by
  let φ : ℝ → ℝ := fun x ↦ x - ε * Real.log (x + ε)
  have hφ : ∀ x, max 0 (-ε) < x → HasDerivAt φ (x / (x + ε)) x := fun x hx ↦ by
    have hxs : 0 < x + ε := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
    refine ((hasDerivAt_id x).fun_sub
      ((((hasDerivAt_id x).add_const ε).log hxs.ne').const_mul ε)).congr_deriv ?_
    simp only [id_eq]; field_simp; ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x ↦ x / (x + ε)) hab
    (fun x hx ↦ (hφ x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hφ x (lt_trans ha hx.1))
  exact ⟨ξ, hξ, hslope.symm⟩

/-- Exact implicit integral `u(t) - ε * log(u(t) + ε) = 2 * α * t + const` for `t ≥ 0`
along `u' = 2 * α * (1 + ε / u)` on the domain `u(t) > 0, u(t) + ε > 0`. -/
theorem marginal_implicit_solution {α ε : ℝ} {u : ℝ → ℝ}
    (hu_pos : ∀ t : ℝ, 0 ≤ t → 0 < u t) (hu_shift : ∀ t : ℝ, 0 ≤ t → 0 < u t + ε) :
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt u (2 * α * (1 + ε / u t)) (Set.Ici 0) t) ↔
      (∀ t : ℝ, 0 ≤ t → u t - ε * Real.log (u t + ε) =
        2 * α * t + (u 0 - ε * Real.log (u 0 + ε))) := by
  let φ : ℝ → ℝ := fun x ↦ x - ε * Real.log (x + ε)
  have hu_dom : ∀ t : ℝ, 0 ≤ t → max 0 (-ε) < u t :=
    fun t ht ↦ max_lt (hu_pos t ht) (by linarith [hu_shift t ht])
  constructor
  · intro hode t ht
    have hF : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ φ (u r) - 2 * α * r) 0 (Set.Ici 0) s :=
      fun s hs ↦ by
      have hlog := ((hode s hs).add_const ε).log (hu_shift s hs).ne'
      refine (((hode s hs).fun_sub (hlog.const_mul ε)).fun_sub
        ((hasDerivWithinAt_id s (Set.Ici 0)).const_mul (2 * α))).congr_deriv ?_
      have := (hu_pos s hs).ne'; have := (hu_shift s hs).ne'; field_simp; ring
    have hconst := const_on_Ici_of_hasDerivWithinAt_zero hF ht
    simp only [mul_zero, sub_zero] at hconst; dsimp [φ] at hconst; linarith
  · intro himp t ht
    have hφ_mono : StrictMonoOn φ (Set.Ioi (max 0 (-ε))) := fun a ha b hb hab ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := mvt_log_shift_lt ha hab
      have hξ_dom := lt_trans ha hξ.1
      have hpos : 0 < (φ b - φ a) / (b - a) := hslope ▸
        div_pos (lt_of_le_of_lt (le_max_left _ _) hξ_dom)
          (by linarith [lt_of_le_of_lt (le_max_right _ _) hξ_dom])
      linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hpos]
    rcases eq_or_ne α 0 with rfl | hα
    · have hu_const : ∀ r : ℝ, 0 ≤ r → u r = u t := fun r hr ↦
        hφ_mono.injOn (hu_dom r hr) (hu_dom t ht)
          (by have := himp r hr; have := himp t ht; dsimp [φ]; linarith)
      exact ((hasDerivWithinAt_const t (Set.Ici 0) (u t)).congr
        (fun r hr ↦ hu_const r hr) (hu_const t ht)).congr_deriv (by simp)
    · have hu_cont : ContinuousWithinAt u (Set.Ici 0) t :=
        Metric.continuousWithinAt_iff.mpr fun η hη ↦ by
        set δ := min (η / 2) (min (u t) (u t + ε) / 2)
        have hδ : 0 < δ := lt_min (by positivity)
          (half_pos (lt_min (hu_pos t ht) (hu_shift t ht)))
        have hlo_dom : max 0 (-ε) < u t - δ := max_lt
          (by linarith [min_le_right (η / 2) (min (u t) (u t + ε) / 2),
            div_le_div_of_nonneg_right (min_le_left (u t) (u t + ε)) zero_le_two, hu_pos t ht])
          (by linarith [min_le_right (η / 2) (min (u t) (u t + ε) / 2),
            div_le_div_of_nonneg_right (min_le_right (u t) (u t + ε)) zero_le_two, hu_shift t ht])
        have hhi_dom : max 0 (-ε) < u t + δ := lt_trans (hu_dom t ht) (by linarith)
        set m := min (φ (u t) - φ (u t - δ)) (φ (u t + δ) - φ (u t))
        have hm : 0 < m := lt_min (sub_pos.mpr (hφ_mono hlo_dom (hu_dom t ht) (by linarith)))
          (sub_pos.mpr (hφ_mono (hu_dom t ht) hhi_dom (by linarith)))
        refine ⟨m / (2 * |α|), by positivity, fun {r} hr_mem hr ↦ ?_⟩
        rw [Real.dist_eq] at hr ⊢
        have hφ_lt : |φ (u r) - φ (u t)| < m := by
          have h1 : φ (u r) - φ (u t) = 2 * α * (r - t) := by
            have := himp r hr_mem; have := himp t ht; dsimp [φ]; linarith
          rw [h1, abs_mul, abs_mul, abs_two]
          have : 2 * |α| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.mpr hα)
          calc 2 * |α| * |r - t| < 2 * |α| * (m / (2 * |α|)) :=
                mul_lt_mul_of_pos_left hr (by positivity)
            _ = m := by field_simp
        obtain ⟨hlo_φ, hhi_φ⟩ := abs_lt.mp hφ_lt
        have hu_lo : u t - δ < u r := (hφ_mono.lt_iff_lt hlo_dom (hu_dom r hr_mem)).mp
          (by linarith [min_le_left (φ (u t) - φ (u t - δ)) (φ (u t + δ) - φ (u t))])
        have hu_hi : u r < u t + δ := (hφ_mono.lt_iff_lt (hu_dom r hr_mem) hhi_dom).mp
          (by linarith [min_le_right (φ (u t) - φ (u t - δ)) (φ (u t + δ) - φ (u t))])
        exact abs_lt.mpr ⟨by linarith [min_le_left (η / 2) (min (u t) (u t + ε) / 2)],
          by linarith [min_le_left (η / 2) (min (u t) (u t + ε) / 2)]⟩
      have hex_ξ : ∀ r : ℝ, 0 ≤ r → r ≠ t →
          ∃ ξ, |ξ - u t| ≤ |u r - u t| ∧ (u r - u t) / (r - t) = 2 * α * (1 + ε / ξ) :=
        fun r hr_mem hr ↦ by
        have hφ_diff : φ (u r) - φ (u t) = 2 * α * (r - t) := by
          have := himp r hr_mem; have := himp t ht; dsimp [φ]; linarith
        have hu_ne : u r ≠ u t := fun heq ↦ by
          have h0 : 2 * α * (r - t) = 0 := by rw [← hφ_diff, heq, sub_self]
          rcases mul_eq_zero.mp h0 with h2α | hrt
          · exact hα (by linarith)
          · exact hr (sub_eq_zero.mp hrt)
        have hrt : r - t ≠ 0 := sub_ne_zero.mpr hr
        rcases lt_or_gt_of_ne hu_ne with hlt | hgt
        · obtain ⟨ξ, hξ_Ioo, hslope⟩ := mvt_log_shift_lt (hu_dom r hr_mem) hlt
          have hξ_dom := lt_trans (hu_dom r hr_mem) hξ_Ioo.1
          have := (lt_of_le_of_lt (le_max_left _ _) hξ_dom).ne'
          have : ξ + ε ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) hξ_dom]
          have := sub_ne_zero.mpr hlt.ne'
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_neg (sub_neg.mpr hξ_Ioo.2), abs_of_neg (sub_neg.mpr hlt)]
            linarith [hξ_Ioo.1]
          · have h1 : (φ (u t) - φ (u r)) / (u t - u r) = ξ / (ξ + ε) := hslope
            rw [show φ (u t) - φ (u r) = 2 * α * (t - r) by linarith] at h1
            field_simp at h1 ⊢; linarith
        · obtain ⟨ξ, hξ_Ioo, hslope⟩ := mvt_log_shift_lt (hu_dom t ht) hgt
          have hξ_dom := lt_trans (hu_dom t ht) hξ_Ioo.1
          have := (lt_of_le_of_lt (le_max_left _ _) hξ_dom).ne'
          have : ξ + ε ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) hξ_dom]
          have := sub_ne_zero.mpr hgt.ne'
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_pos (sub_pos.mpr hξ_Ioo.1), abs_of_pos (sub_pos.mpr hgt)]
            linarith [hξ_Ioo.2]
          · have h1 : (φ (u r) - φ (u t)) / (u r - u t) = ξ / (ξ + ε) := hslope
            rw [hφ_diff] at h1; field_simp at h1 ⊢; linarith
      classical
      let ξ : ℝ → ℝ := fun r ↦
        if h : 0 ≤ r ∧ r ≠ t then Classical.choose (hex_ξ r h.1 h.2) else u t
      have hξ_eq : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≠ t),
          ξ r = Classical.choose (hex_ξ r hr0 hr) := fun hr0 hr ↦ by
        dsimp [ξ]; split_ifs with h <;> [rfl; exact absurd ⟨hr0, hr⟩ h]
      have hξ_tendsto : Tendsto ξ (𝓝[Set.Ici 0 \ {t}] t) (𝓝 (u t)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
          (tendsto_iff_norm_sub_tendsto_zero.mp
            (hu_cont.tendsto.mono_left (nhdsWithin_mono t Set.sdiff_subset)))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hξ_eq hr.1 hr.2]
        simpa [Real.norm_eq_abs] using (Classical.choose_spec (hex_ξ r hr.1 hr.2)).1
      have hfn_cont : ContinuousAt (fun x : ℝ ↦ 2 * α * (1 + ε / x)) (u t) :=
        (continuousAt_const.add
          (continuousAt_const.div continuousAt_id (hu_pos t ht).ne')).const_mul _
      have hslope_tendsto := (hfn_cont.tendsto.comp hξ_tendsto).congr'
        (eventually_nhdsWithin_of_forall fun r (hr : r ∈ Set.Ici 0 \ {t}) ↦ by
          rw [Function.comp_apply, hξ_eq hr.1 hr.2]
          exact (Classical.choose_spec (hex_ξ r hr.1 hr.2)).2.symm)
      exact hasDerivWithinAt_iff_tendsto_slope.mpr
        (hslope_tendsto.congr fun r ↦ by simp [slope_def_field])

/-- Late-time power-law-dressed exponential growth `n(t) ~ A * exp(2 * α * t) * t ^ ε`
for the marginal `1 / log n` slope deformation. -/
theorem marginal_asymptotic_growth {α ε : ℝ} (hα : 0 < α) {u : ℝ → ℝ}
    (hu_dom : ∀ t : ℝ, 0 ≤ t → max 0 (-ε) < u t)
    (hu_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (2 * α * (1 + ε / u t)) t) :
    Tendsto (fun t ↦ u t - 2 * α * t - ε * Real.log t) atTop
        (𝓝 (u 0 + ε * Real.log (2 * α / (u 0 + ε)))) ∧
      Tendsto
        (fun t ↦ Real.exp (u t) /
          (Real.exp (u 0) * (2 * α / (u 0 + ε)) ^ ε * Real.exp (2 * α * t) * t ^ ε))
        atTop (𝓝 1) := by
  have hu_pos : ∀ t, 0 ≤ t → 0 < u t := fun t ht ↦
    lt_of_le_of_lt (le_max_left _ _) (hu_dom t ht)
  have hu_shift : ∀ t, 0 ≤ t → 0 < u t + ε :=
    fun t ht ↦ by linarith [lt_of_le_of_lt (le_max_right _ _) (hu_dom t ht)]
  have himp : ∀ t, 0 ≤ t →
      u t - ε * Real.log (u t + ε) = 2 * α * t + (u 0 - ε * Real.log (u 0 + ε)) := fun t ht ↦ by
    have hconst := const_on_Ici_of_deriv_zero
      (f := fun s ↦ u s - ε * Real.log (u s + ε) - 2 * α * s)
      (fun s hs ↦ by
        have hlog := ((hu_ode s hs).add_const ε).log (hu_shift s hs).ne'
        refine (((hu_ode s hs).fun_sub (hlog.const_mul ε)).fun_sub
          ((hasDerivAt_id s).const_mul (2 * α))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        have := (hu_pos s hs).ne'; have := (hu_shift s hs).ne'; field_simp; ring) ht
    linarith [hconst]
  have hu_mono := monotoneOn_Ici_of_deriv hu_ode fun s hs ↦ by
    rw [one_add_div (hu_pos s hs).ne']
    exact mul_nonneg (by positivity) (div_pos (hu_shift s hs) (hu_pos s hs)).le
  set c := min (2 * α) (2 * α * ((u 0 + ε) / u 0))
  have hc_pos : 0 < c := by
    have := hu_pos 0 le_rfl; have := hu_shift 0 le_rfl
    exact lt_min (by positivity) (by positivity)
  have hu_lower : ∀ t, 0 ≤ t → u 0 + c * t ≤ u t := fun t ht ↦ by
    have hw := monotoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ u s - c * s)
      (fun s hs ↦ (hu_ode s hs).fun_sub ((hasDerivAt_id s).const_mul c))
      (fun s hs ↦ by
        have hus_ge := hu_mono Set.self_mem_Ici hs hs
        rcases le_total 0 ε with hε | hε
        · have : 1 ≤ 1 + ε / u s := le_add_of_nonneg_right (div_nonneg hε (hu_pos s hs).le)
          nlinarith [min_le_left (2 * α) (2 * α * ((u 0 + ε) / u 0))]
        · have hinv := (inv_le_inv₀ (hu_pos s hs) (hu_pos 0 le_rfl)).mpr hus_ge
          have hdiv : ε / u 0 ≤ ε / u s := by
            rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonpos_left hinv hε
          have hc_le : c ≤ 2 * α * (1 + ε / u 0) :=
            (min_le_right _ _).trans_eq (by have := (hu_pos 0 le_rfl).ne'; field_simp)
          nlinarith)
    linarith [show u 0 - c * 0 ≤ u t - c * t from hw Set.self_mem_Ici ht ht]
  set K := 2 * α * (1 + |ε| / u 0)
  have hu_upper : ∀ t, 0 ≤ t → u t ≤ u 0 + K * t := fun t ht ↦ by
    have hw := antitoneOn_Ici_of_deriv (a := 0) (f := fun s ↦ u s - K * s)
      (fun s hs ↦ (hu_ode s hs).fun_sub ((hasDerivAt_id s).const_mul K))
      (fun s hs ↦ by
        have hdiv : ε / u s ≤ |ε| / u 0 := (le_abs_self _).trans <|
          (by rw [abs_div, abs_of_pos (hu_pos s hs)] : |ε / u s| = |ε| / u s).le.trans
            (div_le_div_of_nonneg_left (abs_nonneg ε) (hu_pos 0 le_rfl)
              (hu_mono Set.self_mem_Ici hs hs))
        dsimp [K]; nlinarith)
    linarith [show u t - K * t ≤ u 0 - K * 0 from hw Set.self_mem_Ici ht ht]
  have hlog_div_t : Tendsto (fun t ↦ Real.log (u t + ε) / t) atTop (𝓝 0) := by
    set M := |u 0 + ε| + K + 1; have hM : 0 < M := by have := (hu_pos 0 le_rfl); positivity
    have hcomp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_id.const_mul_atTop hM)
    have hM_lim : Tendsto (fun t ↦ Real.log (M * t) / t) atTop (𝓝 0) := by
      rw [show (fun t ↦ Real.log (M * t) / t) = (fun t ↦ M * (Real.log (M * t) / (M * t))) by
        ext t; rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · field_simp]
      simpa using hcomp.const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 ((1 - (u 0 + ε)) / c))] with t ht
      have hpos_t : 0 < t := by linarith [le_max_left (1 : ℝ) ((1 - (u 0 + ε)) / c)]
      have h2 : 1 - (u 0 + ε) ≤ c * t := by
        simpa [mul_comm] using (div_le_iff₀ hc_pos).mp (le_trans (le_max_right _ _) ht)
      exact div_nonneg (Real.log_nonneg (by linarith [hu_lower t hpos_t.le])) hpos_t.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
      have hpos_t : 0 < t := by linarith
      have hle_M : u t + ε ≤ M * t := by
        have h1 := hu_upper t hpos_t.le
        have h2 : u 0 + ε ≤ |u 0 + ε| * t := by
          nlinarith [le_abs_self (u 0 + ε), abs_nonneg (u 0 + ε)]
        dsimp [M]; nlinarith
      exact div_le_div_of_nonneg_right (Real.log_le_log (hu_shift t hpos_t.le) hle_M) hpos_t.le
  have hu_div_t : Tendsto (fun t ↦ (u t + ε) / t) atTop (𝓝 (2 * α)) := by
    have hlim : Tendsto (fun t : ℝ ↦
        2 * α + (u 0 - ε * Real.log (u 0 + ε) + ε) / t + ε * (Real.log (u t + ε) / t))
        atTop (𝓝 (2 * α)) := by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).add
        (hlog_div_t.const_mul ε))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have := himp t ht.le; have := ht.ne'; field_simp; linarith
  have hu_asymp : Tendsto (fun t ↦ u t - 2 * α * t - ε * Real.log t) atTop
      (𝓝 (u 0 + ε * Real.log (2 * α / (u 0 + ε)))) := by
    have hlim_val : u 0 - ε * Real.log (u 0 + ε) + ε * Real.log (2 * α) =
        u 0 + ε * Real.log (2 * α / (u 0 + ε)) := by
      rw [Real.log_div (by positivity) (hu_shift 0 le_rfl).ne']; ring
    have hlim : Tendsto (fun t ↦ u 0 - ε * Real.log (u 0 + ε) + ε * Real.log ((u t + ε) / t))
        atTop (𝓝 (u 0 + ε * Real.log (2 * α / (u 0 + ε)))) := by
      rw [← hlim_val]
      exact (((Real.continuousAt_log (by positivity : (2 * α : ℝ) ≠ 0)).tendsto.comp
        hu_div_t).const_mul ε).const_add (u 0 - ε * Real.log (u 0 + ε))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_div (hu_shift t ht.le).ne' ht.ne']; linarith [himp t ht.le]
  refine ⟨hu_asymp, ?_⟩
  have hexp0 : Tendsto (fun t ↦ Real.exp
      ((u t - 2 * α * t - ε * Real.log t) - (u 0 + ε * Real.log (2 * α / (u 0 + ε)))))
      atTop (𝓝 1) := by
    simpa [Real.exp_zero, Function.comp_def, sub_self] using
      Real.continuous_exp.continuousAt.tendsto.comp
        (hu_asymp.sub_const (u 0 + ε * Real.log (2 * α / (u 0 + ε))))
  refine hexp0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_def_of_pos (div_pos (by positivity) (hu_shift 0 le_rfl)),
    Real.rpow_def_of_pos ht,
    show Real.exp (u 0) * Real.exp (Real.log (2 * α / (u 0 + ε)) * ε) *
        Real.exp (2 * α * t) * Real.exp (Real.log t * ε) =
      Real.exp (u 0 + ε * Real.log (2 * α / (u 0 + ε)) + 2 * α * t + ε * Real.log t) by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring,
    ← Real.exp_sub]
  congr 1; ring

/-! ### Class 4: Relevant Sublinear Power-Law Deformation `b(n) = α * n ^ γ` (`0 < γ < 1`) -/

/-- Derivative `b'(x) = α * γ * x ^ (γ - 1)` of `b(x) = α * x ^ γ` for `x > 0`. -/
theorem relevant_hasDerivAt {α γ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s ↦ α * s ^ γ) (α * γ * x ^ (γ - 1)) x := by
  have hr : HasDerivAt (fun s : ℝ ↦ s ^ γ) (1 * γ * x ^ (γ - 1)) x :=
    (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  convert hr.const_mul α using 1; ring

/-- Vanishing slope `α * γ * x ^ (γ - 1) → 0` as `x → ∞` for `γ < 1`. -/
theorem relevant_deriv_tendsto_zero {α γ : ℝ} (hγ : γ < 1) :
    Tendsto (fun x : ℝ ↦ α * γ * x ^ (γ - 1)) atTop (𝓝 0) := by
  rw [show (fun x : ℝ ↦ α * γ * x ^ (γ - 1)) = (fun x : ℝ ↦ (α * γ) * x ^ (-(1 - γ))) by
    ext x; congr 2; ring]
  simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).const_mul (α * γ)

/-- Angular freeze: `-2 * b'(n(t)) * cos(p(t)) → 0` whenever `n(t) → ∞` and `γ < 1`. -/
theorem relevant_angular_freeze {α γ : ℝ} (hγ : γ < 1) {n p : ℝ → ℝ}
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun t ↦ -2 * (α * γ * n t ^ (γ - 1)) * Real.cos (p t)) atTop (𝓝 0) := by
  have habs : Tendsto (fun t ↦ 2 * |α * γ * n t ^ (γ - 1)|) atTop (𝓝 0) := by
    simpa using ((relevant_deriv_tendsto_zero hγ).comp hn).abs.const_mul 2
  refine squeeze_zero_norm (fun t ↦ ?_) habs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two]
  calc 2 * |α * γ * n t ^ (γ - 1)| * |Real.cos (p t)|
      ≤ 2 * |α * γ * n t ^ (γ - 1)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (p t)) (by positivity)
    _ = 2 * |α * γ * n t ^ (γ - 1)| := mul_one _

/-- Exact radial solution along `p = -π / 2` for `b(n) = α * n ^ γ`:
`n(t) = (n₀ ^ (1 - γ) + 2 * α * (1 - γ) * t) ^ (1 / (1 - γ))`. -/
@[nolint defsWithUnderscore]
def relevantRadialSol (α γ n₀ t : ℝ) : ℝ :=
  (n₀ ^ (1 - γ) + 2 * α * (1 - γ) * t) ^ (1 / (1 - γ))

theorem relevantRadialSol_def :
    relevantRadialSol =
      fun α γ n₀ t ↦ (n₀ ^ (1 - γ) + 2 * α * (1 - γ) * t) ^ (1 / (1 - γ)) := by
  rfl

@[simp]
theorem relevantRadialSol_apply (α γ n₀ t : ℝ) :
    relevantRadialSol α γ n₀ t = (n₀ ^ (1 - γ) + 2 * α * (1 - γ) * t) ^ (1 / (1 - γ)) := by
  rw [relevantRadialSol]

theorem relevantRadialSol_zero {α γ n₀ : ℝ} (hγ : γ ≠ 1) (hn₀ : 0 ≤ n₀) :
    relevantRadialSol α γ n₀ 0 = n₀ := by
  simp only [relevantRadialSol_apply, mul_zero, add_zero, one_div]
  exact Real.rpow_rpow_inv hn₀ (sub_ne_zero.mpr hγ.symm)

/-- `relevantRadialSol` solves `n' = 2 * α * n ^ γ` for all `t ≥ 0`. -/
theorem relevant_radial_hasDerivAt {α γ n₀ t : ℝ} (hα : 0 < α) (hγ : γ < 1)
    (hn₀ : 0 < n₀) (ht : 0 ≤ t) :
    HasDerivAt (relevantRadialSol α γ n₀) (2 * α * relevantRadialSol α γ n₀ t ^ γ) t := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hbase_pos : 0 < n₀ ^ (1 - γ) + 2 * α * (1 - γ) * t := by
    have := Real.rpow_pos_of_pos hn₀ (1 - γ); positivity
  have hlin :
      HasDerivAt (fun s ↦ n₀ ^ (1 - γ) + 2 * α * (1 - γ) * s) (2 * α * (1 - γ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * α * (1 - γ))).const_add (n₀ ^ (1 - γ))
  have hr : HasDerivAt (fun s ↦ (n₀ ^ (1 - γ) + 2 * α * (1 - γ) * s) ^ (1 / (1 - γ)))
      ((2 * α * (1 - γ)) * (1 / (1 - γ)) *
        (n₀ ^ (1 - γ) + 2 * α * (1 - γ) * t) ^ (1 / (1 - γ) - 1)) t :=
    hlin.rpow_const (Or.inl hbase_pos.ne')
  refine (hr.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [relevantRadialSol_apply])).congr_deriv ?_
  have := h1γ.ne'
  rw [show (2 * α * (1 - γ)) * (1 / (1 - γ)) = 2 * α by field_simp,
    show 1 / (1 - γ) - 1 = (1 / (1 - γ)) * γ by field_simp; ring,
    Real.rpow_mul hbase_pos.le, relevantRadialSol_apply]

/-- Along `p = -π / 2`, `relevantRadialSol` satisfies the semiclassical trajectory equations
for all `t ≥ 0`. -/
theorem relevant_radial_trajectory {α γ n₀ t : ℝ} (hα : 0 < α) (hγ : γ < 1)
    (hn₀ : 0 < n₀) (ht : 0 ≤ t) :
    HasDerivAt (relevantRadialSol α γ n₀)
        (-2 * (α * relevantRadialSol α γ n₀ t ^ γ) * Real.sin (-Real.pi / 2)) t ∧
      HasDerivAt (fun _ ↦ -Real.pi / 2)
        (-2 * (α * γ * relevantRadialSol α γ n₀ t ^ (γ - 1)) * Real.cos (-Real.pi / 2)) t :=
  ⟨(relevant_radial_hasDerivAt hα hγ hn₀ ht).congr_deriv (by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring),
   (hasDerivAt_const t (-Real.pi / 2)).congr_deriv (by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]; ring)⟩

/-- Late-time polynomial growth `n(t) ~ (2 * α * (1 - γ) * t) ^ (1 / (1 - γ))` for
relevant sublinear perturbations `b(n) = α * n ^ γ` (`0 < γ < 1`). -/
theorem relevant_radial_asymptotic {α γ n₀ : ℝ} (hα : 0 < α) (hγ : γ < 1) (hn₀ : 0 < n₀) :
    Tendsto
      (fun t ↦ relevantRadialSol α γ n₀ t /
        ((2 * α * (1 - γ)) ^ (1 / (1 - γ)) * t ^ (1 / (1 - γ))))
      atTop (𝓝 1) := by
  set c := 2 * α * (1 - γ); set q := 1 / (1 - γ)
  have hc_pos : 0 < c := mul_pos (by positivity) (sub_pos.mpr hγ)
  have h1 : Tendsto (fun t : ℝ ↦ 1 + n₀ ^ (1 - γ) / (c * t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc_pos)).const_add 1
  have hrpow : Tendsto (fun t : ℝ ↦ (1 + n₀ ^ (1 - γ) / (c * t)) ^ q) atTop (𝓝 1) := by
    have hcomp :
        Tendsto (fun t : ℝ ↦ (1 + n₀ ^ (1 - γ) / (c * t)) ^ q) atTop (𝓝 ((1 : ℝ) ^ q)) :=
      (Real.continuousAt_rpow_const 1 q (Or.inl one_ne_zero)).tendsto.comp h1
    simpa [Real.one_rpow] using hcomp
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hct_pos : 0 < c * t := mul_pos hc_pos ht
  have hfac_pos : 0 < 1 + n₀ ^ (1 - γ) / (c * t) := by
    have := Real.rpow_nonneg hn₀.le (1 - γ); positivity
  have hbase_eq : n₀ ^ (1 - γ) + c * t = (c * t) * (1 + n₀ ^ (1 - γ) / (c * t)) := by
    field_simp; ring
  rw [relevantRadialSol_apply]
  change (1 + n₀ ^ (1 - γ) / (c * t)) ^ q = (n₀ ^ (1 - γ) + c * t) ^ q / (c ^ q * t ^ q)
  rw [hbase_eq, Real.mul_rpow hct_pos.le hfac_pos.le, Real.mul_rpow hc_pos.le ht.le]
  have := (Real.rpow_pos_of_pos hc_pos q).ne'; have := (Real.rpow_pos_of_pos ht q).ne'
  field_simp

/-- Vanishing effective instability exponent `2 * b'(n(t)) → 0` as `t → ∞` along
`relevantRadialSol`. -/
theorem relevant_instability_tendsto_zero {α γ n₀ : ℝ} (hα : 0 < α) (hγ : γ < 1)
    (hn₀ : 0 ≤ n₀) :
    Tendsto (fun t ↦ 2 * α * γ * relevantRadialSol α γ n₀ t ^ (γ - 1)) atTop (𝓝 0) := by
  have h0 : 0 ≤ n₀ ^ (1 - γ) := Real.rpow_nonneg hn₀ (1 - γ)
  have hbase := tendsto_atTop_add_const_left atTop (n₀ ^ (1 - γ))
    (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * α * (1 - γ)))
  have hmain := (relevant_deriv_tendsto_zero (α := α) hγ).comp
    ((tendsto_rpow_atTop (one_div_pos.mpr (sub_pos.mpr hγ))).comp hbase)
  rw [show (fun t ↦ 2 * α * γ * relevantRadialSol α γ n₀ t ^ (γ - 1)) =
      (fun t ↦ 2 * (α * γ * relevantRadialSol α γ n₀ t ^ (γ - 1))) by ext t; ring]
  simpa using hmain.const_mul 2

end Papers.arxiv_2602_02106

end
end

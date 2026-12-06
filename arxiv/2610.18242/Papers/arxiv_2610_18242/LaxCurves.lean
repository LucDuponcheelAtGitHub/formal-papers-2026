module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lax Curve Geometry and Rankine-Hugoniot Structure

Analytical properties of the isothermal Euler characteristic speeds, Rankine-Hugoniot shock
curves, rarefaction curves, and forward and backward Lax curves (symmetry, $C^2$ regularity,
boundary limits, strict concavity/convexity, mutual ordering, and curve intersections), formalized
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».charSpeed_one_lt_charSpeed_two`,
  `Papers.«arxiv-2610.18242».rankineHugoniot_shockCurve`,
  `Papers.«arxiv-2610.18242».rankineHugoniot_symm`,
  `Papers.«arxiv-2610.18242».rankineHugoniot_shockCurve_symm`,
  `Papers.«arxiv-2610.18242».rankineHugoniot_shockGraph_iff`: strict hyperbolicity and
  Rankine-Hugoniot characterization of shock curves.
* `Papers.«arxiv-2610.18242».rarefactionCurve_one_neg_snd`,
  `Papers.«arxiv-2610.18242».shockCurve_one_neg_snd`,
  `Papers.«arxiv-2610.18242».forwardLaxCurve_one_neg_snd`,
  `Papers.«arxiv-2610.18242».backwardLaxCurve_one_neg_snd`,
  `Papers.«arxiv-2610.18242».contDiffOn_two_forwardLaxCurve`,
  `Papers.«arxiv-2610.18242».contDiffOn_two_backwardLaxCurve`,
  `Papers.«arxiv-2610.18242».strictConcaveOn_forwardLaxCurve_one`,
  `Papers.«arxiv-2610.18242».strictConvexOn_backwardLaxCurve_two`,
  `Papers.«arxiv-2610.18242».laxCurves_order_of_lt`,
  `Papers.«arxiv-2610.18242».laxCurves_order_of_gt`,
  `Papers.«arxiv-2610.18242».rarefactionGraph_inter_nonempty_iff`,
  `Papers.«arxiv-2610.18242».shockGraph_inter_eq_pair`: symmetry, $C^2$ regularity, boundary
  limits, strict concavity/convexity, pointwise ordering, and graph intersection identities
  from Lemma 2.3.

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.1–2.2 (`\label{s:basic}`): strict hyperbolicity,
  `\label{e:RH1}`, `\label{e:RH2}`, `\label{e:laxRS}`, `\label{l:JSatriani}` (items (a)–(e)).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open Set Filter Topology
open scoped NNReal

/-! ### Private calculus and gluing helpers -/

private def rDeriv (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  velocity u₀ + (-1 : ℝ) ^ i * a * (Real.log (ρ / u₀.1) + 1)
private def sDeriv (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  velocity u₀ + (-1 : ℝ) ^ i * a * (3 / 2 * Real.sqrt (ρ / u₀.1) - 1 / 2 * Real.sqrt (u₀.1 / ρ))
private def rDeriv2 (a : ℝ) (i : ℕ) (ρ : ℝ) : ℝ := (-1 : ℝ) ^ i * a / ρ
private def sDeriv2 (a : ℝ) (i : ℕ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  (-1 : ℝ) ^ i * a * (3 / 4 * (1 / (Real.sqrt u₀.1 * Real.sqrt ρ)) +
    1 / 4 * (Real.sqrt u₀.1 / (ρ * Real.sqrt ρ)))

private lemma rarefactionCurve_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    rarefactionCurve a i u₀ u₀.1 = u₀.2 := by
  have h := mem_stateDomain_iff.mp hu₀
  rw [rarefactionCurve_def, velocity_def, div_self h.ne', Real.log_one, mul_zero, add_zero,
    div_mul_cancel₀ _ h.ne']

private lemma shockCurve_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    shockCurve a i u₀ u₀.1 = u₀.2 := by
  have h := mem_stateDomain_iff.mp hu₀
  rw [shockCurve_def, velocity_def, div_self h.ne', sub_self, mul_zero, add_zero,
    div_mul_cancel₀ _ h.ne']

private lemma rDeriv_eq_sDeriv_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    rDeriv a i u₀ u₀.1 = sDeriv a i u₀ u₀.1 := by
  have h := mem_stateDomain_iff.mp hu₀
  simp only [rDeriv, sDeriv, div_self h.ne', Real.log_one, Real.sqrt_one]; ring

private lemma rDeriv2_eq_sDeriv2_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    rDeriv2 a i u₀.1 = sDeriv2 a i u₀ u₀.1 := by
  have h := mem_stateDomain_iff.mp hu₀
  have hrt₀ : Real.sqrt u₀.1 ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  simp only [rDeriv2, sDeriv2, Real.mul_self_sqrt h.le]; field_simp [h.ne', hrt₀]; ring

private lemma hasDerivAt_rarefactionCurve {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    HasDerivAt (rarefactionCurve a i u₀) (rDeriv a i u₀ ρ) ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hlog : HasDerivAt (fun r ↦ Real.log (r / u₀.1)) ρ⁻¹ ρ := by
    refine ((Real.hasDerivAt_log hρ.ne').sub_const (Real.log u₀.1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact Real.log_div (Set.mem_Ioi.mp hr).ne' hu₀'.ne'
  have hmul := ((hasDerivAt_const ρ (velocity u₀)).add
    (hlog.const_mul ((-1 : ℝ) ^ i * a))).mul (hasDerivAt_id ρ)
  have heq : (((fun _ ↦ velocity u₀) + fun r ↦ (-1 : ℝ) ^ i * a * Real.log (r / u₀.1)) * id) =
      rarefactionCurve a i u₀ := funext fun r ↦ (rarefactionCurve_def a i u₀ r).symm
  rw [heq] at hmul; exact hmul.congr_deriv (by dsimp [rDeriv]; field_simp [hρ.ne']; ring)

private lemma hasDerivAt_rDeriv {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    HasDerivAt (rDeriv a i u₀) (rDeriv2 a i ρ) ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hlog : HasDerivAt (fun r ↦ Real.log (r / u₀.1)) ρ⁻¹ ρ := by
    refine ((Real.hasDerivAt_log hρ.ne').sub_const (Real.log u₀.1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact Real.log_div (Set.mem_Ioi.mp hr).ne' hu₀'.ne'
  exact ((hasDerivAt_const ρ (velocity u₀)).add
    ((hlog.add_const (1 : ℝ)).const_mul ((-1 : ℝ) ^ i * a))).congr_deriv
    (by simp only [rDeriv2, zero_add, div_eq_mul_inv])

private lemma shockCurve_eq_sqrt_poly {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    shockCurve a i u₀ ρ = velocity u₀ * ρ + (-1 : ℝ) ^ i * a *
      (ρ * Real.sqrt ρ / Real.sqrt u₀.1 - Real.sqrt u₀.1 * Real.sqrt ρ) := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  obtain ⟨x, hxpos, hxsq⟩ : ∃ x > 0, x ^ 2 = ρ :=
    ⟨Real.sqrt ρ, Real.sqrt_pos.mpr hρ, Real.sq_sqrt hρ.le⟩
  obtain ⟨x₀, hx₀pos, hx₀sq⟩ : ∃ x₀ > 0, x₀ ^ 2 = u₀.1 :=
    ⟨Real.sqrt u₀.1, Real.sqrt_pos.mpr hu₀', Real.sq_sqrt hu₀'.le⟩
  rw [shockCurve_def, ← hxsq, ← hx₀sq, Real.sqrt_div (sq_nonneg x),
    Real.sqrt_div (sq_nonneg x₀), Real.sqrt_sq hxpos.le, Real.sqrt_sq hx₀pos.le]
  field_simp [hxpos.ne', hx₀pos.ne']

private lemma hasDerivAt_shockCurve {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    HasDerivAt (shockCurve a i u₀) (sDeriv a i u₀ ρ) ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hs := Real.hasDerivAt_sqrt hρ.ne'
  have htot := ((hasDerivAt_id ρ).const_mul (velocity u₀)).add
    (((((hasDerivAt_id ρ).mul hs).div_const (Real.sqrt u₀.1)).sub
      (hs.const_mul (Real.sqrt u₀.1))).const_mul ((-1 : ℝ) ^ i * a))
  have hev : shockCurve a i u₀ =ᶠ[𝓝 ρ] fun r ↦ velocity u₀ * r + (-1 : ℝ) ^ i * a *
      (r * Real.sqrt r / Real.sqrt u₀.1 - Real.sqrt u₀.1 * Real.sqrt r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr using shockCurve_eq_sqrt_poly hu₀ hr
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [sDeriv]; rw [Real.sqrt_div hρ.le, Real.sqrt_div hu₀'.le]
  field_simp [(Real.sqrt_pos.mpr hρ).ne', (Real.sqrt_pos.mpr hu₀').ne']
  rw [Real.sq_sqrt hρ.le]; ring

private lemma hasDerivAt_sDeriv {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    HasDerivAt (sDeriv a i u₀) (sDeriv2 a i u₀ ρ) ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hrt := (Real.sqrt_pos.mpr hρ).ne'
  have hs := Real.hasDerivAt_sqrt hρ.ne'
  have htot := (hasDerivAt_const ρ (velocity u₀)).add
    ((((hs.div_const (Real.sqrt u₀.1)).const_mul (3 / 2)).sub
      (((hasDerivAt_const ρ (Real.sqrt u₀.1)).div hs hrt).const_mul (1 / 2))).const_mul
      ((-1 : ℝ) ^ i * a))
  have hev : sDeriv a i u₀ =ᶠ[𝓝 ρ] fun r ↦ velocity u₀ + (-1 : ℝ) ^ i * a *
      (3 / 2 * (Real.sqrt r / Real.sqrt u₀.1) - 1 / 2 * (Real.sqrt u₀.1 / Real.sqrt r)) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    simp only [sDeriv, Real.sqrt_div hr.le, Real.sqrt_div hu₀'.le]
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [sDeriv2]; field_simp [hrt, (Real.sqrt_pos.mpr hu₀').ne', hρ.ne']
  rw [show Real.sqrt ρ ^ 3 = Real.sqrt ρ ^ 2 * Real.sqrt ρ by ring, Real.sq_sqrt hρ.le]; ring

private lemma continuousOn_rDeriv2 (a : ℝ) (i : ℕ) : ContinuousOn (rDeriv2 a i) (Ioi 0) :=
  continuousOn_const.div continuousOn_id fun _ hρ ↦ (Set.mem_Ioi.mp hρ).ne'

private lemma continuousOn_sDeriv2 {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    ContinuousOn (sDeriv2 a i u₀) (Ioi 0) := by
  have hrt₀ := (Real.sqrt_pos.mpr (mem_stateDomain_iff.mp hu₀)).ne'
  exact continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
    fun _ hr ↦ mul_ne_zero hrt₀ (Real.sqrt_pos.mpr hr).ne')).add
    (continuousOn_const.mul (continuousOn_const.div
      (continuousOn_id.mul Real.continuous_sqrt.continuousOn)
      fun _ hr ↦ mul_ne_zero (Set.mem_Ioi.mp hr).ne' (Real.sqrt_pos.mpr hr).ne')))

private lemma continuousOn_ite_le {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) (hfc : f c = g c) :
    ContinuousOn (fun x ↦ if x ≤ c then f x else g x) (Ioi 0) := by
  intro x hx
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · refine (hf x hx).congr_of_eventuallyEq ?_ (by simp [hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r hr; simp [le_of_lt hr]
  · have hL : ContinuousWithinAt (fun r ↦ if r ≤ x then f r else g r) (Iic x) x :=
      ((hf x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt.congr
        (fun _ hr ↦ by simp [Set.mem_Iic.mp hr]) (by simp)
    have hR : ContinuousWithinAt (fun r ↦ if r ≤ x then f r else g r) (Ici x) x :=
      ((hg x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt.congr
        (fun r hr ↦ by
          by_cases hrx : r ≤ x
          · simp [le_antisymm hrx (Set.mem_Ici.mp hr), hfc]
          · simp [hrx]) (by simp [hfc])
    have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hU.mono (subset_univ _)
  · refine (hg x hx).congr_of_eventuallyEq ?_ (by simp [not_le.mpr hgt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r hr; simp [not_le.mpr hr]

private lemma hasDerivAt_ite_le {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hg : ∀ x > 0, HasDerivAt g (g' x) x)
    (hfc : f c = g c) (hf'c : f' c = g' c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r ↦ if r ≤ c then f r else g r) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]; refine (hf x hx).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with r hr; simp [le_of_lt hr]
  · simp only [le_refl, ↓reduceIte]
    have hL : HasDerivWithinAt (fun r ↦ if r ≤ x then f r else g r) (f' x) (Iic x) x :=
      (hf x hx).hasDerivWithinAt.congr (fun _ hr ↦ by simp [Set.mem_Iic.mp hr]) (by simp)
    have hR : HasDerivWithinAt (fun r ↦ if r ≤ x then f r else g r) (f' x) (Ici x) x := by
      rw [hf'c]; refine (hg x hx).hasDerivWithinAt.congr (fun r hr ↦ ?_) (by simp [hfc])
      by_cases hrx : r ≤ x
      · simp [le_antisymm hrx (Set.mem_Ici.mp hr), hfc]
      · simp [hrx]
    have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU
  · simp only [not_le.mpr hgt, ↓reduceIte]; refine (hg x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with r hr; simp [not_le.mpr hr]

private lemma contDiffOn_two_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hf' : ∀ x > 0, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Ioi 0)) : ContDiffOn ℝ 2 f (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp,
    ContDiffOn.congr ?_ (fun x hx ↦ (hf x hx).deriv)⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun x hx ↦ (hf' x hx).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hf''.congr fun x hx ↦ (hf' x hx).deriv)⟩

private lemma strictConcaveOn_Ioi_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hf' : ∀ x > 0, HasDerivAt f' (f'' x) x)
    (hneg : ∀ x > 0, f'' x < 0) : StrictConcaveOn ℝ (Ioi 0) f := by
  have hanti := strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; rw [(hf' x hx).deriv]; exact hneg x hx)
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]; exact hanti.congr fun x hx ↦ (hf x hx).deriv.symm

private lemma strictConvexOn_Ioi_of_hasDerivAt {f f' f'' : ℝ → ℝ}
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hf' : ∀ x > 0, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x > 0, 0 < f'' x) : StrictConvexOn ℝ (Ioi 0) f := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx; rw [(hf' x hx).deriv]; exact hpos x hx)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]; exact hmono.congr fun x hx ↦ (hf x hx).deriv.symm

private lemma hasDerivAt_rsCurve {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ if r ≤ u₀.1 then rarefactionCurve a i u₀ r else shockCurve a i u₀ r)
      (if ρ ≤ u₀.1 then rDeriv a i u₀ ρ else sDeriv a i u₀ ρ) ρ :=
  hasDerivAt_ite_le (fun _ ↦ hasDerivAt_rarefactionCurve hu₀) (fun _ ↦ hasDerivAt_shockCurve hu₀)
    (rarefactionCurve_self hu₀ ▸ (shockCurve_self hu₀).symm) (rDeriv_eq_sDeriv_self hu₀) hρ

private lemma hasDerivAt_srCurve {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ if r ≤ u₀.1 then shockCurve a i u₀ r else rarefactionCurve a i u₀ r)
      (if ρ ≤ u₀.1 then sDeriv a i u₀ ρ else rDeriv a i u₀ ρ) ρ :=
  hasDerivAt_ite_le (fun _ ↦ hasDerivAt_shockCurve hu₀) (fun _ ↦ hasDerivAt_rarefactionCurve hu₀)
    (shockCurve_self hu₀ ▸ (rarefactionCurve_self hu₀).symm) (rDeriv_eq_sDeriv_self hu₀).symm hρ

private lemma hasDerivAt_rsDeriv {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ if r ≤ u₀.1 then rDeriv a i u₀ r else sDeriv a i u₀ r)
      (if ρ ≤ u₀.1 then rDeriv2 a i ρ else sDeriv2 a i u₀ ρ) ρ :=
  hasDerivAt_ite_le (fun _ ↦ hasDerivAt_rDeriv hu₀) (fun _ ↦ hasDerivAt_sDeriv hu₀)
    (rDeriv_eq_sDeriv_self hu₀) (rDeriv2_eq_sDeriv2_self hu₀) hρ

private lemma hasDerivAt_srDeriv {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ if r ≤ u₀.1 then sDeriv a i u₀ r else rDeriv a i u₀ r)
      (if ρ ≤ u₀.1 then sDeriv2 a i u₀ ρ else rDeriv2 a i ρ) ρ :=
  hasDerivAt_ite_le (fun _ ↦ hasDerivAt_sDeriv hu₀) (fun _ ↦ hasDerivAt_rDeriv hu₀)
    (rDeriv_eq_sDeriv_self hu₀).symm (rDeriv2_eq_sDeriv2_self hu₀).symm hρ

private lemma forwardLaxCurve_eq_ite_le {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    forwardLaxCurve a i u₀ = fun r ↦ if r ≤ u₀.1 then
      (if i = 1 then rarefactionCurve a i u₀ r else shockCurve a i u₀ r)
    else (if i = 1 then shockCurve a i u₀ r else rarefactionCurve a i u₀ r) := by
  funext r; rw [forwardLaxCurve_def]
  by_cases hi : i = 1
  · subst hi; simp
  · simp only [hi, ↓reduceIte]
    rcases lt_trichotomy r u₀.1 with h | rfl | h
    · simp [h, h.le]
    · simp [rarefactionCurve_self hu₀, shockCurve_self hu₀]
    · simp [not_lt.mpr h.le, not_le.mpr h]

private lemma backwardLaxCurve_eq_ite_le {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    backwardLaxCurve a i u₀ = fun r ↦ if r ≤ u₀.1 then
      (if i = 1 then shockCurve a i u₀ r else rarefactionCurve a i u₀ r)
    else (if i = 1 then rarefactionCurve a i u₀ r else shockCurve a i u₀ r) := by
  funext r; rw [backwardLaxCurve_def]
  by_cases hi : i = 1
  · subst hi; simp only [↓reduceIte]
    rcases lt_trichotomy r u₀.1 with h | rfl | h
    · simp [h, h.le]
    · simp [rarefactionCurve_self hu₀, shockCurve_self hu₀]
    · simp [not_lt.mpr h.le, not_le.mpr h]
  · simp [hi]

private lemma sDeriv2_factor_pos {u₀ : ℝ × ℝ} {ρ : ℝ} (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    0 < 3 / 4 * (1 / (Real.sqrt u₀.1 * Real.sqrt ρ)) +
      1 / 4 * (Real.sqrt u₀.1 / (ρ * Real.sqrt ρ)) := by
  have h1 := Real.sqrt_pos.mpr (mem_stateDomain_iff.mp hu₀)
  have h2 := Real.sqrt_pos.mpr hρ
  positivity

private lemma rDeriv2_neg_one {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) : rDeriv2 a 1 ρ < 0 := by
  rw [rDeriv2, pow_one]; exact div_neg_of_neg_of_pos (by linarith) hρ

private lemma rDeriv2_pos_two {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) : 0 < rDeriv2 a 2 ρ := by
  rw [rDeriv2, show (-1 : ℝ) ^ 2 * a = a by ring]; exact div_pos ha hρ

private lemma sDeriv2_neg_one {a : ℝ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (ha : 0 < a) (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) : sDeriv2 a 1 u₀ ρ < 0 := by
  rw [sDeriv2, pow_one]; exact mul_neg_of_neg_of_pos (by linarith) (sDeriv2_factor_pos hu₀ hρ)

private lemma sDeriv2_pos_two {a : ℝ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (ha : 0 < a) (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) : 0 < sDeriv2 a 2 u₀ ρ := by
  rw [sDeriv2, show (-1 : ℝ) ^ 2 * a = a by ring]; exact mul_pos ha (sDeriv2_factor_pos hu₀ hρ)

private lemma tendsto_mul_id_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun ρ ↦ f ρ * ρ) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf ⊢; intro b
  obtain ⟨R, hR⟩ := hf (max b 0)
  refine ⟨max R 1, fun ρ hρ ↦ ?_⟩
  have hfρ := hR ρ ((le_max_left R 1).trans hρ)
  nlinarith [(le_max_right R 1).trans hρ, (le_max_left b 0).trans hfρ, (le_max_right b 0).trans hfρ]

private lemma tendsto_mul_id_atBot {f : ℝ → ℝ} (hf : Tendsto f atTop atBot) :
    Tendsto (fun ρ ↦ f ρ * ρ) atTop atBot :=
  (tendsto_neg_atTop_atBot.comp (tendsto_mul_id_atTop (tendsto_neg_atBot_atTop.comp hf))).congr
    fun _ ↦ by simp

private lemma tendsto_sqrt_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ ↦ Real.sqrt (ρ / c)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  refine ⟨c * (max b 0) ^ 2, fun ρ hρ ↦ ?_⟩
  have hsq : max b 0 ≤ Real.sqrt (ρ / c) := by
    rw [← Real.sqrt_sq (le_max_right b 0)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr (by linarith))
  exact (le_max_left b 0).trans hsq

private lemma tendsto_sqrt_div_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ ↦ Real.sqrt (c / ρ)) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro b; set M := max b 0
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hc (by positivity : 0 < M ^ 2 + 1))),
    self_mem_nhdsWithin] with ρ hlt hpos
  have hsq := Real.sqrt_le_sqrt ((le_div_iff₀ hpos).mpr
    (by nlinarith [(lt_div_iff₀ (by positivity : 0 < M ^ 2 + 1)).mp hlt] : M ^ 2 * ρ ≤ c))
  rw [Real.sqrt_sq (le_max_right b 0)] at hsq; exact (le_max_left b 0).trans hsq

private lemma tendsto_sqrt_div_atTop_zero {c : ℝ} :
    Tendsto (fun ρ ↦ Real.sqrt (c / ρ)) atTop (𝓝 0) :=
  (((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)).congr
    fun _ ↦ rfl).trans (by simp)

private lemma log_gt_sqrt_sub_inv_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt x - Real.sqrt x⁻¹ < Real.log x := by
  set t := Real.log x / 2
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (Real.log_neg hx0 hx1) two_pos
  have hexp : Real.exp t = Real.sqrt x := by
    rw [← Real.sqrt_sq (Real.exp_pos t).le, sq, ← Real.exp_add,
      show t + t = Real.log x by dsimp [t]; ring, Real.exp_log hx0]
  have hexp_neg : Real.exp (-t) = Real.sqrt x⁻¹ := by rw [Real.exp_neg, hexp, Real.sqrt_inv]
  rw [← hexp, ← hexp_neg, show Real.log x = 2 * t by dsimp [t]; ring]
  let g : ℝ → ℝ := fun s ↦ 2 * s - (Real.exp s - Real.exp (-s))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 - (Real.exp s + Real.exp (-s))) s := fun s ↦
    (((hasDerivAt_id s).const_mul 2).sub ((Real.hasDerivAt_exp s).sub
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)))).congr_deriv (by ring)
  have hg_anti : StrictAntiOn g (Iic 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic 0)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Iic] at hs; rw [(hg_deriv s).deriv]
    have hs_lt : s < 0 := hs
    have hne : Real.exp (s / 2) ≠ Real.exp (-(s / 2)) :=
      fun h ↦ by linarith [Real.exp_injective h]
    have hsq : 0 < (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have h1 : Real.exp (s / 2) ^ 2 = Real.exp s := by rw [sq, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by rw [sq, ← Real.exp_add]; ring_nf
    have h3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hlt := hg_anti ht_neg.le (le_refl 0) ht_neg
  dsimp [g] at hlt; simp only [mul_zero, neg_zero, Real.exp_zero, sub_self] at hlt; linarith

private lemma log_lt_sqrt_sub_inv_sqrt {x : ℝ} (hx1 : 1 < x) :
    Real.log x < Real.sqrt x - Real.sqrt x⁻¹ := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have h := log_gt_sqrt_sub_inv_sqrt (inv_pos.mpr hx0) (inv_lt_one_of_one_lt₀ hx1)
  rw [Real.log_inv, inv_inv] at h; linarith

/-! ### Section 1: Strict hyperbolicity and Rankine-Hugoniot characterization -/

/-- Strict hyperbolicity of the isothermal Euler system: $\lambda_1(u) < \lambda_2(u)$ for $a > 0$.
-/
theorem charSpeed_one_lt_charSpeed_two {a : ℝ} (ha : 0 < a) (u : ℝ × ℝ) :
    charSpeed a 1 u < charSpeed a 2 u := by
  rw [charSpeed_one, charSpeed_two]; linarith

/-- Any state $(\rho, \mathcal{S}_i^{u_o}(\rho))$ on the $i$-shock curve through $u_o \in \Omega$
satisfies the Rankine-Hugoniot jump conditions with $u_o$ at speed $s_i^{u_o}(\rho)$. -/
theorem rankineHugoniot_shockCurve {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    RankineHugoniot a u₀ (ρ, shockCurve a i u₀ ρ) (shockSpeed a i u₀ ρ) := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  obtain ⟨x, hxpos, hxsq⟩ : ∃ x > 0, x ^ 2 = ρ :=
    ⟨Real.sqrt ρ, Real.sqrt_pos.mpr hρ, Real.sq_sqrt hρ.le⟩
  obtain ⟨x₀, hx₀pos, hx₀sq⟩ : ∃ x₀ > 0, x₀ ^ 2 = u₀.1 :=
    ⟨Real.sqrt u₀.1, Real.sqrt_pos.mpr hu₀', Real.sq_sqrt hu₀'.le⟩
  rw [rankineHugoniot_iff, shockCurve_def, shockSpeed_def, dynamicPressure_apply,
    dynamicPressure_apply, velocity_def, ← hxsq, ← hx₀sq, Real.sqrt_div (sq_nonneg x),
    Real.sqrt_div (sq_nonneg x₀), Real.sqrt_sq hxpos.le, Real.sqrt_sq hx₀pos.le]
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h1]
    exact ⟨by field_simp [hxpos.ne', hx₀pos.ne']; ring,
      by field_simp [hxpos.ne', hx₀pos.ne']; ring⟩
  · have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [h1]
    exact ⟨by field_simp [hxpos.ne', hx₀pos.ne']; ring,
      by field_simp [hxpos.ne', hx₀pos.ne']; ring⟩

/-- Symmetry of the Rankine-Hugoniot jump relation under exchanging left and right states. -/
theorem rankineHugoniot_symm {a : ℝ} {uMinus uPlus : ℝ × ℝ} {σ : ℝ}
    (h : RankineHugoniot a uMinus uPlus σ) : RankineHugoniot a uPlus uMinus σ := by
  rw [rankineHugoniot_iff] at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Symmetric Rankine-Hugoniot jump relation from $(\rho, \mathcal{S}_i^{u_o}(\rho))$ to $u_o$. -/
theorem rankineHugoniot_shockCurve_symm {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} {ρ : ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hρ : 0 < ρ) :
    RankineHugoniot a (ρ, shockCurve a i u₀ ρ) u₀ (shockSpeed a i u₀ ρ) :=
  rankineHugoniot_symm (rankineHugoniot_shockCurve hu₀ hρ)

/-- Complete characterization of non-trivial Rankine-Hugoniot pairs through $u_o \in \Omega$:
for $u \in \Omega$ with $u_1 \neq (u_o)_1$, there exists $\sigma$ satisfying `RankineHugoniot`
between $u_o$ and $u$ if and only if $u \in \mathsf{S}_1^{u_o} \cup \mathsf{S}_2^{u_o}$. -/
theorem rankineHugoniot_shockGraph_iff {a : ℝ} {u₀ u : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hu : u ∈ stateDomain) (hne : u.1 ≠ u₀.1) :
    (∃ σ, RankineHugoniot a u₀ u σ) ↔ u ∈ shockGraph a 1 u₀ ∪ shockGraph a 2 u₀ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀; have hu' := mem_stateDomain_iff.mp hu
  constructor
  · rintro ⟨σ, hRH⟩; rw [rankineHugoniot_iff] at hRH
    have hdiff : u.1 - u₀.1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 := hRH.2
    rw [show σ = (u.2 - u₀.2) / (u.1 - u₀.1) by rw [eq_div_iff hdiff, mul_comm]; exact hRH.1,
      dynamicPressure_apply, dynamicPressure_apply] at h2
    have hfac : (u.2 / u.1 - u₀.2 / u₀.1) ^ 2 =
        (a * (Real.sqrt (u.1 / u₀.1) - Real.sqrt (u₀.1 / u.1))) ^ 2 := by
      obtain ⟨x, hxpos, hxsq⟩ : ∃ x > 0, x ^ 2 = u.1 :=
        ⟨Real.sqrt u.1, Real.sqrt_pos.mpr hu', Real.sq_sqrt hu'.le⟩
      obtain ⟨x₀, hx₀pos, hx₀sq⟩ : ∃ x₀ > 0, x₀ ^ 2 = u₀.1 :=
        ⟨Real.sqrt u₀.1, Real.sqrt_pos.mpr hu₀', Real.sq_sqrt hu₀'.le⟩
      rw [← hxsq, ← hx₀sq] at h2 hdiff ⊢
      rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_div (sq_nonneg x₀), Real.sqrt_sq hxpos.le,
        Real.sqrt_sq hx₀pos.le]
      field_simp [hxpos.ne', hx₀pos.ne', hdiff] at h2 ⊢; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfac with hpos | hneg
    · right; rw [mem_shockGraph_iff]; refine ⟨hu', ?_⟩
      rw [shockCurve_def, velocity_def]
      have hvel : u.2 / u.1 = u₀.2 / u₀.1 +
          (-1 : ℝ) ^ 2 * a * (Real.sqrt (u.1 / u₀.1) - Real.sqrt (u₀.1 / u.1)) := by
        rw [show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num, one_mul]; linarith
      calc u.2 = (u.2 / u.1) * u.1 := (div_mul_cancel₀ u.2 hu'.ne').symm
        _ = _ := by rw [hvel]
    · left; rw [mem_shockGraph_iff]; refine ⟨hu', ?_⟩
      rw [shockCurve_def, velocity_def]
      have hvel : u.2 / u.1 = u₀.2 / u₀.1 +
          (-1 : ℝ) ^ 1 * a * (Real.sqrt (u.1 / u₀.1) - Real.sqrt (u₀.1 / u.1)) := by
        rw [pow_one]; linarith
      calc u.2 = (u.2 / u.1) * u.1 := (div_mul_cancel₀ u.2 hu'.ne').symm
        _ = _ := by rw [hvel]
  · rintro (h1 | h2)
    · rw [mem_shockGraph_iff] at h1
      have hRH := rankineHugoniot_shockCurve (a := a) (i := 1) hu₀ hu'
      rw [← h1.2] at hRH; exact ⟨_, hRH⟩
    · rw [mem_shockGraph_iff] at h2
      have hRH := rankineHugoniot_shockCurve (a := a) (i := 2) hu₀ hu'
      rw [← h2.2] at hRH; exact ⟨_, hRH⟩

/-! ### Section 2: Symmetry, regularity, limits, convexity, and intersections (Lemma 2.3) -/

/-- Lemma 2.3(a): symmetry of the rarefaction curve under $q_o \mapsto -q_o$ and family swap. -/
theorem rarefactionCurve_one_neg_snd (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    rarefactionCurve a 1 (u₀.1, -u₀.2) ρ = -rarefactionCurve a 2 u₀ ρ := by
  simp only [rarefactionCurve_def, velocity_def]; ring

/-- Lemma 2.3(a): symmetry of the shock curve under $q_o \mapsto -q_o$ and family swap. -/
theorem shockCurve_one_neg_snd (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    shockCurve a 1 (u₀.1, -u₀.2) ρ = -shockCurve a 2 u₀ ρ := by
  simp only [shockCurve_def, velocity_def]; ring

/-- Symmetry of the forward/backward 1- and 2-Lax curves under $q_o \mapsto -q_o$. -/
theorem forwardLaxCurve_one_neg_snd (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    forwardLaxCurve a 1 (u₀.1, -u₀.2) ρ = -backwardLaxCurve a 2 u₀ ρ := by
  rw [forwardLaxCurve_one, backwardLaxCurve_two]
  by_cases h : ρ ≤ u₀.1
  · simp [h, rarefactionCurve_one_neg_snd]
  · simp [h, shockCurve_one_neg_snd]

/-- Symmetry of the backward/forward 1- and 2-Lax curves under $q_o \mapsto -q_o$. -/
theorem backwardLaxCurve_one_neg_snd (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) :
    backwardLaxCurve a 1 (u₀.1, -u₀.2) ρ = -forwardLaxCurve a 2 u₀ ρ := by
  rw [backwardLaxCurve_one, forwardLaxCurve_two]
  by_cases h : ρ < u₀.1
  · simp [h, shockCurve_one_neg_snd]
  · simp [h, rarefactionCurve_one_neg_snd]

/-- Value of $\mathcal{R}_i^{u_o}$ at the base density $\rho_o$. -/
theorem rarefactionCurve_eq_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    rarefactionCurve a i u₀ u₀.1 = u₀.2 := rarefactionCurve_self hu₀

/-- Value of $\mathcal{S}_i^{u_o}$ at the base density $\rho_o$. -/
theorem shockCurve_eq_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    shockCurve a i u₀ u₀.1 = u₀.2 := shockCurve_self hu₀

/-- Value of $\mathcal{FL}_i^{u_o}$ at the base density $\rho_o$. -/
theorem forwardLaxCurve_eq_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    forwardLaxCurve a i u₀ u₀.1 = u₀.2 := by
  rw [forwardLaxCurve_def]; split_ifs <;> simp [rarefactionCurve_self hu₀, shockCurve_self hu₀]

/-- Value of $\mathcal{BL}_i^{u_o}$ at the base density $\rho_o$. -/
theorem backwardLaxCurve_eq_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    backwardLaxCurve a i u₀ u₀.1 = u₀.2 := by
  rw [backwardLaxCurve_def]; split_ifs <;> simp [rarefactionCurve_self hu₀, shockCurve_self hu₀]

/-- Lemma 2.3(b): $\mathcal{R}_i^{u_o} \in \mathbf{C^2}(0, +\infty)$. -/
theorem contDiffOn_two_rarefactionCurve (a : ℝ) (i : ℕ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    ContDiffOn ℝ 2 (rarefactionCurve a i u₀) (Ioi 0) :=
  contDiffOn_two_of_hasDerivAt (fun _ h ↦ hasDerivAt_rarefactionCurve hu₀ h)
    (fun _ h ↦ hasDerivAt_rDeriv hu₀ h) (continuousOn_rDeriv2 a i)

/-- Lemma 2.3(b): $\mathcal{S}_i^{u_o} \in \mathbf{C^2}(0, +\infty)$. -/
theorem contDiffOn_two_shockCurve (a : ℝ) (i : ℕ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    ContDiffOn ℝ 2 (shockCurve a i u₀) (Ioi 0) :=
  contDiffOn_two_of_hasDerivAt (fun _ h ↦ hasDerivAt_shockCurve hu₀ h)
    (fun _ h ↦ hasDerivAt_sDeriv hu₀ h) (continuousOn_sDeriv2 hu₀)

/-- Lemma 2.3(b): $\mathcal{FL}_i^{u_o} \in \mathbf{C^2}(0, +\infty)$ for $i \in \{1, 2\}$. -/
theorem contDiffOn_two_forwardLaxCurve (a : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    ContDiffOn ℝ 2 (forwardLaxCurve a i u₀) (Ioi 0) := by
  rw [forwardLaxCurve_eq_ite_le hu₀]
  rcases hi with rfl | rfl
  · simp only [↓reduceIte]
    exact contDiffOn_two_of_hasDerivAt (fun _ ↦ hasDerivAt_rsCurve hu₀)
      (fun _ ↦ hasDerivAt_rsDeriv hu₀) (continuousOn_ite_le (continuousOn_rDeriv2 a 1)
        (continuousOn_sDeriv2 hu₀) (rDeriv2_eq_sDeriv2_self hu₀))
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    exact contDiffOn_two_of_hasDerivAt (fun _ ↦ hasDerivAt_srCurve hu₀)
      (fun _ ↦ hasDerivAt_srDeriv hu₀) (continuousOn_ite_le (continuousOn_sDeriv2 hu₀)
        (continuousOn_rDeriv2 a 2) (rDeriv2_eq_sDeriv2_self hu₀).symm)

/-- Lemma 2.3(b): $\mathcal{BL}_i^{u_o} \in \mathbf{C^2}(0, +\infty)$ for $i \in \{1, 2\}$. -/
theorem contDiffOn_two_backwardLaxCurve (a : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    ContDiffOn ℝ 2 (backwardLaxCurve a i u₀) (Ioi 0) := by
  rw [backwardLaxCurve_eq_ite_le hu₀]
  rcases hi with rfl | rfl
  · simp only [↓reduceIte]
    exact contDiffOn_two_of_hasDerivAt (fun _ ↦ hasDerivAt_srCurve hu₀)
      (fun _ ↦ hasDerivAt_srDeriv hu₀) (continuousOn_ite_le (continuousOn_sDeriv2 hu₀)
        (continuousOn_rDeriv2 a 1) (rDeriv2_eq_sDeriv2_self hu₀).symm)
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    exact contDiffOn_two_of_hasDerivAt (fun _ ↦ hasDerivAt_rsCurve hu₀)
      (fun _ ↦ hasDerivAt_rsDeriv hu₀) (continuousOn_ite_le (continuousOn_rDeriv2 a 2)
        (continuousOn_sDeriv2 hu₀) (rDeriv2_eq_sDeriv2_self hu₀))

/-- Lemma 2.3(b): $\mathcal{R}_i^{u_o}$ has derivative $\lambda_i(u_o)$ at $\rho_o$. -/
theorem hasDerivAt_rarefactionCurve_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    HasDerivAt (rarefactionCurve a i u₀) (charSpeed a i u₀) u₀.1 := by
  have h := hasDerivAt_rarefactionCurve (a := a) (i := i) hu₀ (mem_stateDomain_iff.mp hu₀)
  refine h.congr_deriv ?_
  dsimp [rDeriv]
  rw [div_self (mem_stateDomain_iff.mp hu₀).ne', Real.log_one, zero_add, mul_one, charSpeed_def]

/-- Lemma 2.3(b): $\mathcal{S}_i^{u_o}$ has derivative $\lambda_i(u_o)$ at $\rho_o$. -/
theorem hasDerivAt_shockCurve_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    HasDerivAt (shockCurve a i u₀) (charSpeed a i u₀) u₀.1 := by
  have h := hasDerivAt_shockCurve (a := a) (i := i) hu₀ (mem_stateDomain_iff.mp hu₀)
  refine h.congr_deriv ?_
  dsimp [sDeriv]
  rw [div_self (mem_stateDomain_iff.mp hu₀).ne', Real.sqrt_one, charSpeed_def]; ring

/-- Lemma 2.3(b): $\frac{d}{d\rho} \mathcal{R}_i^{u_o}(\rho_o) = \lambda_i(u_o)$. -/
theorem deriv_rarefactionCurve_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    deriv (rarefactionCurve a i u₀) u₀.1 = charSpeed a i u₀ :=
  (hasDerivAt_rarefactionCurve_self hu₀).deriv

/-- Lemma 2.3(b): $\frac{d}{d\rho} \mathcal{S}_i^{u_o}(\rho_o) = \lambda_i(u_o)$. -/
theorem deriv_shockCurve_self {a : ℝ} {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    deriv (shockCurve a i u₀) u₀.1 = charSpeed a i u₀ :=
  (hasDerivAt_shockCurve_self hu₀).deriv

/-- Lemma 2.3(b): $\frac{d}{d\rho} \mathcal{FL}_i^{u_o}(\rho_o) = \lambda_i(u_o)$. -/
theorem deriv_forwardLaxCurve_self {a : ℝ} {i : ℕ} (hi : i = 1 ∨ i = 2) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    deriv (forwardLaxCurve a i u₀) u₀.1 = charSpeed a i u₀ := by
  have hρ₀ := mem_stateDomain_iff.mp hu₀
  rw [forwardLaxCurve_eq_ite_le hu₀]
  rcases hi with rfl | rfl
  · refine (hasDerivAt_ite_le (fun _ ↦ hasDerivAt_rarefactionCurve hu₀)
      (fun _ ↦ hasDerivAt_shockCurve hu₀)
      (rarefactionCurve_self hu₀ ▸ (shockCurve_self hu₀).symm)
      (rDeriv_eq_sDeriv_self hu₀) hρ₀).deriv.trans ?_
    simp only [le_refl, ↓reduceIte, rDeriv, div_self hρ₀.ne', Real.log_one, zero_add, mul_one,
      charSpeed_def]
  · refine (hasDerivAt_ite_le (fun _ ↦ hasDerivAt_shockCurve hu₀)
      (fun _ ↦ hasDerivAt_rarefactionCurve hu₀)
      (shockCurve_self hu₀ ▸ (rarefactionCurve_self hu₀).symm)
      (rDeriv_eq_sDeriv_self hu₀).symm hρ₀).deriv.trans ?_
    simp only [le_refl, ↓reduceIte, sDeriv, div_self hρ₀.ne', Real.sqrt_one, charSpeed_def]; ring

/-- Lemma 2.3(b): $\frac{d}{d\rho} \mathcal{BL}_i^{u_o}(\rho_o) = \lambda_i(u_o)$. -/
theorem deriv_backwardLaxCurve_self {a : ℝ} {i : ℕ} (hi : i = 1 ∨ i = 2) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    deriv (backwardLaxCurve a i u₀) u₀.1 = charSpeed a i u₀ := by
  have hρ₀ := mem_stateDomain_iff.mp hu₀
  rw [backwardLaxCurve_eq_ite_le hu₀]
  rcases hi with rfl | rfl
  · refine (hasDerivAt_ite_le (fun _ ↦ hasDerivAt_shockCurve hu₀)
      (fun _ ↦ hasDerivAt_rarefactionCurve hu₀)
      (shockCurve_self hu₀ ▸ (rarefactionCurve_self hu₀).symm)
      (rDeriv_eq_sDeriv_self hu₀).symm hρ₀).deriv.trans ?_
    simp only [le_refl, ↓reduceIte, sDeriv, div_self hρ₀.ne', Real.sqrt_one, charSpeed_def]; ring
  · refine (hasDerivAt_ite_le (fun _ ↦ hasDerivAt_rarefactionCurve hu₀)
      (fun _ ↦ hasDerivAt_shockCurve hu₀)
      (rarefactionCurve_self hu₀ ▸ (shockCurve_self hu₀).symm)
      (rDeriv_eq_sDeriv_self hu₀) hρ₀).deriv.trans ?_
    simp only [le_refl, ↓reduceIte, rDeriv, div_self hρ₀.ne', Real.log_one, zero_add, mul_one,
      charSpeed_def]

/-- Lemma 2.3(b): $\mathcal{R}_i^{u_o}(0^+) = 0$. -/
theorem tendsto_rarefactionCurve_zero (a : ℝ) (i : ℕ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (rarefactionCurve a i u₀) (𝓝[>] 0) (𝓝 0) := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hmul_log : Tendsto (fun ρ : ℝ ↦ Real.log ρ * ρ) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [Real.rpow_one]
  have hid : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) :=
    continuousWithinAt_id.tendsto
  have hmain : Tendsto (fun ρ : ℝ ↦ velocity u₀ * ρ + (-1 : ℝ) ^ i * a *
      (Real.log ρ * ρ - Real.log u₀.1 * ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul (velocity u₀)).add
      ((hmul_log.sub (hid.const_mul (Real.log u₀.1))).const_mul ((-1 : ℝ) ^ i * a))
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [rarefactionCurve_def, Real.log_div (Set.mem_Ioi.mp hρ).ne' hu₀'.ne']; ring

/-- Lemma 2.3(b): $\mathcal{S}_i^{u_o}(0^+) = 0$. -/
theorem tendsto_shockCurve_zero (a : ℝ) (i : ℕ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (shockCurve a i u₀) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hmain : Tendsto (fun ρ : ℝ ↦ velocity u₀ * ρ + (-1 : ℝ) ^ i * a *
      (ρ * Real.sqrt ρ / Real.sqrt u₀.1 - Real.sqrt u₀.1 * Real.sqrt ρ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul (velocity u₀)).add
      ((((hid.mul hsqrt).div_const (Real.sqrt u₀.1)).sub
        (hsqrt.const_mul (Real.sqrt u₀.1))).const_mul ((-1 : ℝ) ^ i * a))
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (shockCurve_eq_sqrt_poly hu₀ hρ).symm

/-- Lemma 2.3(b): $(\mathcal{R}_1^{u_o})'(0^+) = +\infty$. -/
theorem tendsto_deriv_rarefactionCurve_zero_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (deriv (rarefactionCurve a 1 u₀)) (𝓝[>] 0) atTop := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hdiv0 : Tendsto (fun ρ : ℝ ↦ ρ / u₀.1) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [zero_div] using ((continuous_id.div_const u₀.1).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ using div_pos hρ hu₀'
  have hlog : Tendsto (fun ρ : ℝ ↦ -Real.log (ρ / u₀.1)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv0)
  have hmain : Tendsto (fun ρ : ℝ ↦ velocity u₀ - a + a * (-Real.log (ρ / u₀.1)))
      (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop (hlog.const_mul_atTop ha)
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [(hasDerivAt_rarefactionCurve hu₀ hρ).deriv]
  dsimp [rDeriv]; rw [pow_one]; ring

/-- Lemma 2.3(b): $(\mathcal{R}_2^{u_o})'(0^+) = -\infty$. -/
theorem tendsto_deriv_rarefactionCurve_zero_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (deriv (rarefactionCurve a 2 u₀)) (𝓝[>] 0) atBot := by
  have hu₀_neg : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  have h1 := tendsto_deriv_rarefactionCurve_zero_one ha hu₀_neg
  refine (tendsto_neg_atTop_atBot.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  dsimp only [Function.comp_apply]
  rw [(hasDerivAt_rarefactionCurve hu₀_neg hρ).deriv, (hasDerivAt_rarefactionCurve hu₀ hρ).deriv]
  dsimp [rDeriv]; simp only [velocity_def, pow_one]; ring

/-- Lemma 2.3(b): $(\mathcal{S}_1^{u_o})'(0^+) = +\infty$. -/
theorem tendsto_deriv_shockCurve_zero_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (deriv (shockCurve a 1 u₀)) (𝓝[>] 0) atTop := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hsqrt0 : Tendsto (fun ρ : ℝ ↦ Real.sqrt (ρ / u₀.1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ρ : ℝ ↦ Real.sqrt (ρ / u₀.1)) :=
      Real.continuous_sqrt.comp (continuous_id.div_const u₀.1)
    simpa [zero_div, Real.sqrt_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun ρ : ℝ ↦ velocity u₀ - 3 / 2 * a * Real.sqrt (ρ / u₀.1))
      (𝓝[>] 0) (𝓝 (velocity u₀)) := by
    simpa using tendsto_const_nhds.sub (hsqrt0.const_mul (3 / 2 * a))
  have hinf : Tendsto (fun ρ : ℝ ↦ velocity u₀ - 3 / 2 * a * Real.sqrt (ρ / u₀.1) +
      (1 / 2 * a) * Real.sqrt (u₀.1 / ρ)) (𝓝[>] 0) atTop :=
    Filter.Tendsto.add_atTop hcomb ((tendsto_sqrt_div_zero_atTop hu₀').const_mul_atTop
      (by positivity))
  refine hinf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [(hasDerivAt_shockCurve hu₀ hρ).deriv]
  dsimp [sDeriv]; rw [pow_one]; ring

/-- Lemma 2.3(b): $(\mathcal{S}_2^{u_o})'(0^+) = -\infty$. -/
theorem tendsto_deriv_shockCurve_zero_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (deriv (shockCurve a 2 u₀)) (𝓝[>] 0) atBot := by
  have hu₀_neg : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  have h1 := tendsto_deriv_shockCurve_zero_one ha hu₀_neg
  refine (tendsto_neg_atTop_atBot.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  dsimp only [Function.comp_apply]
  rw [(hasDerivAt_shockCurve hu₀_neg hρ).deriv, (hasDerivAt_shockCurve hu₀ hρ).deriv]
  dsimp [sDeriv]; simp only [velocity_def, pow_one]; ring

/-- Lemma 2.3(b): $\mathcal{R}_1^{u_o}(\infty) = -\infty$. -/
theorem tendsto_rarefactionCurve_atTop_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (rarefactionCurve a 1 u₀) atTop atBot := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hlog : Tendsto (fun ρ : ℝ ↦ Real.log (ρ / u₀.1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hu₀')
  have hvel : Tendsto (fun ρ : ℝ ↦ velocity u₀ + (-1 : ℝ) ^ 1 * a * Real.log (ρ / u₀.1))
      atTop atBot := by
    have := (tendsto_const_nhds (x := velocity u₀)).add_atBot
      (tendsto_neg_atTop_atBot.comp (hlog.const_mul_atTop ha))
    refine this.congr fun ρ ↦ by dsimp only [Function.comp_apply]; rw [pow_one]; ring
  exact (tendsto_mul_id_atBot hvel).congr fun ρ ↦ (rarefactionCurve_def a 1 u₀ ρ).symm

/-- Lemma 2.3(b): $\mathcal{R}_2^{u_o}(\infty) = +\infty$. -/
theorem tendsto_rarefactionCurve_atTop_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (rarefactionCurve a 2 u₀) atTop atTop := by
  have hu₀_neg : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  have h1 := tendsto_rarefactionCurve_atTop_one ha hu₀_neg
  refine (tendsto_neg_atBot_atTop.comp h1).congr fun ρ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [rarefactionCurve_one_neg_snd]; ring

/-- Lemma 2.3(b): $\mathcal{S}_1^{u_o}(\infty) = -\infty$. -/
theorem tendsto_shockCurve_atTop_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (shockCurve a 1 u₀) atTop atBot := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hdiff : Tendsto (fun ρ : ℝ ↦ Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ)) atTop atTop := by
    rw [tendsto_atTop]; intro b
    filter_upwards [(tendsto_sqrt_div_atTop hu₀').eventually_ge_atTop (b + 1),
      tendsto_sqrt_div_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)] with r hr1 hr2
    linarith [Set.mem_Iio.mp hr2]
  have hvel : Tendsto (fun ρ : ℝ ↦ velocity u₀ + (-1 : ℝ) ^ 1 * a *
      (Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ))) atTop atBot := by
    have := (tendsto_const_nhds (x := velocity u₀)).add_atBot
      (tendsto_neg_atTop_atBot.comp (hdiff.const_mul_atTop ha))
    refine this.congr fun ρ ↦ by dsimp only [Function.comp_apply]; rw [pow_one]; ring
  exact (tendsto_mul_id_atBot hvel).congr fun ρ ↦ (shockCurve_def a 1 u₀ ρ).symm

/-- Lemma 2.3(b): $\mathcal{S}_2^{u_o}(\infty) = +\infty$. -/
theorem tendsto_shockCurve_atTop_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    Tendsto (shockCurve a 2 u₀) atTop atTop := by
  have hu₀_neg : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  have h1 := tendsto_shockCurve_atTop_one ha hu₀_neg
  refine (tendsto_neg_atBot_atTop.comp h1).congr fun ρ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [shockCurve_one_neg_snd]; ring

/-- Lemma 2.3(c): $\mathcal{R}_1^{u_o}$ is strictly concave on $(0, +\infty)$. -/
theorem strictConcaveOn_rarefactionCurve_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConcaveOn ℝ (Ioi 0) (rarefactionCurve a 1 u₀) :=
  strictConcaveOn_Ioi_of_hasDerivAt (fun _ h ↦ hasDerivAt_rarefactionCurve hu₀ h)
    (fun _ h ↦ hasDerivAt_rDeriv hu₀ h) (fun _ h ↦ rDeriv2_neg_one ha h)

/-- Lemma 2.3(c): $\mathcal{S}_1^{u_o}$ is strictly concave on $(0, +\infty)$. -/
theorem strictConcaveOn_shockCurve_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConcaveOn ℝ (Ioi 0) (shockCurve a 1 u₀) :=
  strictConcaveOn_Ioi_of_hasDerivAt (fun _ h ↦ hasDerivAt_shockCurve hu₀ h)
    (fun _ h ↦ hasDerivAt_sDeriv hu₀ h) (fun _ h ↦ sDeriv2_neg_one ha hu₀ h)

/-- Lemma 2.3(c): $\mathcal{FL}_1^{u_o}$ is strictly concave on $(0, +\infty)$. -/
theorem strictConcaveOn_forwardLaxCurve_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConcaveOn ℝ (Ioi 0) (forwardLaxCurve a 1 u₀) := by
  rw [forwardLaxCurve_eq_ite_le hu₀]; simp only [↓reduceIte]
  refine strictConcaveOn_Ioi_of_hasDerivAt (fun _ ↦ hasDerivAt_rsCurve hu₀)
    (fun _ ↦ hasDerivAt_rsDeriv hu₀) fun ρ hρ ↦ by
      by_cases h : ρ ≤ u₀.1
      · simp [h, rDeriv2_neg_one ha hρ]
      · simp [h, sDeriv2_neg_one ha hu₀ hρ]

/-- Lemma 2.3(c): $\mathcal{BL}_1^{u_o}$ is strictly concave on $(0, +\infty)$. -/
theorem strictConcaveOn_backwardLaxCurve_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConcaveOn ℝ (Ioi 0) (backwardLaxCurve a 1 u₀) := by
  rw [backwardLaxCurve_eq_ite_le hu₀]; simp only [↓reduceIte]
  refine strictConcaveOn_Ioi_of_hasDerivAt (fun _ ↦ hasDerivAt_srCurve hu₀)
    (fun _ ↦ hasDerivAt_srDeriv hu₀) fun ρ hρ ↦ by
      by_cases h : ρ ≤ u₀.1
      · simp [h, sDeriv2_neg_one ha hu₀ hρ]
      · simp [h, rDeriv2_neg_one ha hρ]

/-- Lemma 2.3(c): $\mathcal{R}_2^{u_o}$ is strictly convex on $(0, +\infty)$. -/
theorem strictConvexOn_rarefactionCurve_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConvexOn ℝ (Ioi 0) (rarefactionCurve a 2 u₀) :=
  strictConvexOn_Ioi_of_hasDerivAt (fun _ h ↦ hasDerivAt_rarefactionCurve hu₀ h)
    (fun _ h ↦ hasDerivAt_rDeriv hu₀ h) (fun _ h ↦ rDeriv2_pos_two ha h)

/-- Lemma 2.3(c): $\mathcal{S}_2^{u_o}$ is strictly convex on $(0, +\infty)$. -/
theorem strictConvexOn_shockCurve_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConvexOn ℝ (Ioi 0) (shockCurve a 2 u₀) :=
  strictConvexOn_Ioi_of_hasDerivAt (fun _ h ↦ hasDerivAt_shockCurve hu₀ h)
    (fun _ h ↦ hasDerivAt_sDeriv hu₀ h) (fun _ h ↦ sDeriv2_pos_two ha hu₀ h)

/-- Lemma 2.3(c): $\mathcal{FL}_2^{u_o}$ is strictly convex on $(0, +\infty)$. -/
theorem strictConvexOn_forwardLaxCurve_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConvexOn ℝ (Ioi 0) (forwardLaxCurve a 2 u₀) := by
  rw [forwardLaxCurve_eq_ite_le hu₀]; simp only [OfNat.ofNat_ne_one, ↓reduceIte]
  refine strictConvexOn_Ioi_of_hasDerivAt (fun _ ↦ hasDerivAt_srCurve hu₀)
    (fun _ ↦ hasDerivAt_srDeriv hu₀) fun ρ hρ ↦ by
      by_cases h : ρ ≤ u₀.1
      · simp [h, sDeriv2_pos_two ha hu₀ hρ]
      · simp [h, rDeriv2_pos_two ha hρ]

/-- Lemma 2.3(c): $\mathcal{BL}_2^{u_o}$ is strictly convex on $(0, +\infty)$. -/
theorem strictConvexOn_backwardLaxCurve_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) :
    StrictConvexOn ℝ (Ioi 0) (backwardLaxCurve a 2 u₀) := by
  rw [backwardLaxCurve_eq_ite_le hu₀]; simp only [OfNat.ofNat_ne_one, ↓reduceIte]
  refine strictConvexOn_Ioi_of_hasDerivAt (fun _ ↦ hasDerivAt_rsCurve hu₀)
    (fun _ ↦ hasDerivAt_rsDeriv hu₀) fun ρ hρ ↦ by
      by_cases h : ρ ≤ u₀.1
      · simp [h, rDeriv2_pos_two ha hρ]
      · simp [h, sDeriv2_pos_two ha hu₀ hρ]

/-- Lemma 2.3(d): ordering of shock, rarefaction, and Lax curves on $(0, \rho_o)$. -/
theorem laxCurves_order_of_lt {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρlt : ρ < u₀.1) :
    shockCurve a 2 u₀ ρ = forwardLaxCurve a 2 u₀ ρ ∧
      forwardLaxCurve a 2 u₀ ρ < rarefactionCurve a 2 u₀ ρ ∧
      rarefactionCurve a 2 u₀ ρ = backwardLaxCurve a 2 u₀ ρ ∧
      backwardLaxCurve a 2 u₀ ρ < rarefactionCurve a 1 u₀ ρ ∧
      rarefactionCurve a 1 u₀ ρ = forwardLaxCurve a 1 u₀ ρ ∧
      forwardLaxCurve a 1 u₀ ρ < shockCurve a 1 u₀ ρ ∧
      shockCurve a 1 u₀ ρ = backwardLaxCurve a 1 u₀ ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hlog : Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ) < Real.log (ρ / u₀.1) := by
    have h := log_gt_sqrt_sub_inv_sqrt (div_pos hρ0 hu₀') ((div_lt_one hu₀').mpr hρlt)
    rwa [inv_div] at h
  have hlog_neg : Real.log (ρ / u₀.1) < 0 :=
    Real.log_neg (div_pos hρ0 hu₀') ((div_lt_one hu₀').mpr hρlt)
  have hf2 : forwardLaxCurve a 2 u₀ ρ = shockCurve a 2 u₀ ρ := by
    rw [forwardLaxCurve_two, ite_eq_left hρlt]
  have hb2 : backwardLaxCurve a 2 u₀ ρ = rarefactionCurve a 2 u₀ ρ := by
    rw [backwardLaxCurve_two, ite_eq_left hρlt.le]
  have hf1 : forwardLaxCurve a 1 u₀ ρ = rarefactionCurve a 1 u₀ ρ := by
    rw [forwardLaxCurve_one, ite_eq_left hρlt.le]
  have hb1 : backwardLaxCurve a 1 u₀ ρ = shockCurve a 1 u₀ ρ := by
    rw [backwardLaxCurve_one, ite_eq_left hρlt]
  have hs2r2 : shockCurve a 2 u₀ ρ < rarefactionCurve a 2 u₀ ρ := by
    rw [shockCurve_def, rarefactionCurve_def, show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num, one_mul]
    refine mul_lt_mul_of_pos_right ?_ hρ0
    linarith [mul_lt_mul_of_pos_left hlog ha]
  have hr2r1 : rarefactionCurve a 2 u₀ ρ < rarefactionCurve a 1 u₀ ρ := by
    rw [rarefactionCurve_def, rarefactionCurve_def, pow_one,
      show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num]
    refine mul_lt_mul_of_pos_right ?_ hρ0
    nlinarith
  have hr1s1 : rarefactionCurve a 1 u₀ ρ < shockCurve a 1 u₀ ρ := by
    rw [rarefactionCurve_def, shockCurve_def, pow_one]
    refine mul_lt_mul_of_pos_right ?_ hρ0
    nlinarith
  exact ⟨hf2.symm, hf2 ▸ hs2r2, hb2.symm, hb2 ▸ hr2r1, hf1.symm, hf1 ▸ hr1s1, hb1.symm⟩

/-- Lemma 2.3(d): ordering of shock, rarefaction, and Lax curves on $(\rho_o, +\infty)$. -/
theorem laxCurves_order_of_gt {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρgt : u₀.1 < ρ) :
    shockCurve a 1 u₀ ρ = forwardLaxCurve a 1 u₀ ρ ∧
      forwardLaxCurve a 1 u₀ ρ < rarefactionCurve a 1 u₀ ρ ∧
      rarefactionCurve a 1 u₀ ρ = backwardLaxCurve a 1 u₀ ρ ∧
      backwardLaxCurve a 1 u₀ ρ < rarefactionCurve a 2 u₀ ρ ∧
      rarefactionCurve a 2 u₀ ρ = forwardLaxCurve a 2 u₀ ρ ∧
      forwardLaxCurve a 2 u₀ ρ < shockCurve a 2 u₀ ρ ∧
      shockCurve a 2 u₀ ρ = backwardLaxCurve a 2 u₀ ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hρ0 : 0 < ρ := hu₀'.trans hρgt
  have hlog : Real.log (ρ / u₀.1) < Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ) := by
    have h := log_lt_sqrt_sub_inv_sqrt ((one_lt_div hu₀').mpr hρgt)
    rwa [inv_div] at h
  have hlog_pos : 0 < Real.log (ρ / u₀.1) := Real.log_pos ((one_lt_div hu₀').mpr hρgt)
  have hf1 : forwardLaxCurve a 1 u₀ ρ = shockCurve a 1 u₀ ρ := by
    rw [forwardLaxCurve_one, ite_eq_right (not_le.mpr hρgt)]
  have hb1 : backwardLaxCurve a 1 u₀ ρ = rarefactionCurve a 1 u₀ ρ := by
    rw [backwardLaxCurve_one, ite_eq_right (not_lt.mpr hρgt.le)]
  have hf2 : forwardLaxCurve a 2 u₀ ρ = rarefactionCurve a 2 u₀ ρ := by
    rw [forwardLaxCurve_two, ite_eq_right (not_lt.mpr hρgt.le)]
  have hb2 : backwardLaxCurve a 2 u₀ ρ = shockCurve a 2 u₀ ρ := by
    rw [backwardLaxCurve_two, ite_eq_right (not_le.mpr hρgt)]
  have hs1r1 : shockCurve a 1 u₀ ρ < rarefactionCurve a 1 u₀ ρ := by
    rw [shockCurve_def, rarefactionCurve_def, pow_one]
    refine mul_lt_mul_of_pos_right ?_ hρ0
    nlinarith
  have hr1r2 : rarefactionCurve a 1 u₀ ρ < rarefactionCurve a 2 u₀ ρ := by
    rw [rarefactionCurve_def, rarefactionCurve_def, pow_one,
      show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num]
    refine mul_lt_mul_of_pos_right ?_ hρ0
    nlinarith
  have hr2s2 : rarefactionCurve a 2 u₀ ρ < shockCurve a 2 u₀ ρ := by
    rw [rarefactionCurve_def, shockCurve_def, show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num, one_mul]
    refine mul_lt_mul_of_pos_right ?_ hρ0
    linarith [mul_lt_mul_of_pos_left hlog ha]
  exact ⟨hf1.symm, hf1 ▸ hs1r1, hb1.symm, hb1 ▸ hr1r2, hf2.symm, hf2 ▸ hr2s2, hb2.symm⟩

/-- Lemma 2.3(e), first part: two $i$-rarefaction curves intersect iff they coincide. -/
theorem rarefactionGraph_inter_nonempty_iff {a : ℝ} {i : ℕ} {u₀ u₁ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hu₁ : u₁ ∈ stateDomain) :
    (rarefactionGraph a i u₀ ∩ rarefactionGraph a i u₁).Nonempty ↔
      rarefactionGraph a i u₀ = rarefactionGraph a i u₁ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hu₁' := mem_stateDomain_iff.mp hu₁
  constructor
  · rintro ⟨w, hw₀, hw₁⟩
    rw [mem_rarefactionGraph_iff] at hw₀ hw₁
    have hvel_eq : rarefactionCurve a i u₀ w.1 / w.1 = rarefactionCurve a i u₁ w.1 / w.1 := by
      rw [← hw₀.2, ← hw₁.2]
    rw [rarefactionCurve_def, rarefactionCurve_def, mul_div_cancel_right₀ _ hw₀.1.ne',
      mul_div_cancel_right₀ _ hw₀.1.ne', Real.log_div hw₀.1.ne' hu₀'.ne',
      Real.log_div hw₀.1.ne' hu₁'.ne'] at hvel_eq
    have hinv : velocity u₀ - (-1 : ℝ) ^ i * a * Real.log u₀.1 =
        velocity u₁ - (-1 : ℝ) ^ i * a * Real.log u₁.1 := by linarith
    ext z; simp only [mem_rarefactionGraph_iff]; refine and_congr_right fun hz ↦ ?_
    have heq : rarefactionCurve a i u₀ z.1 = rarefactionCurve a i u₁ z.1 := by
      rw [rarefactionCurve_def, rarefactionCurve_def,
        Real.log_div hz.ne' hu₀'.ne', Real.log_div hz.ne' hu₁'.ne']
      linear_combination z.1 * hinv
    rw [heq]
  · intro heq; refine ⟨u₀, ?_, heq ▸ ?_⟩
    · rw [mem_rarefactionGraph_iff]; exact ⟨hu₀', (rarefactionCurve_self hu₀).symm⟩
    · rw [mem_rarefactionGraph_iff]; exact ⟨hu₀', (rarefactionCurve_self hu₀).symm⟩

/-- Lemma 2.3(e), second part: if $u^o \in \mathsf{S}_i^{u_o}$ with $u^o \neq u_o$ ($a \neq 0$),
then $\mathsf{S}_i^{u_o} \cap \mathsf{S}_i^{u^o} = \{u_o, u^o\}$. -/
theorem shockGraph_inter_eq_pair {a : ℝ} {i : ℕ} {u₀ u₁ : ℝ × ℝ} (ha : a ≠ 0)
    (hu₀ : u₀ ∈ stateDomain) (hu₁ : u₁ ∈ shockGraph a i u₀) (hne : u₁ ≠ u₀) :
    shockGraph a i u₀ ∩ shockGraph a i u₁ = {u₀, u₁} := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  rw [mem_shockGraph_iff] at hu₁
  have hu₁' : 0 < u₁.1 := hu₁.1
  have hu₁_dom : u₁ ∈ stateDomain := mem_stateDomain_iff.mpr hu₁'
  have hρ_ne : u₁.1 ≠ u₀.1 := fun heq ↦ hne (Prod.ext heq (by
    rw [hu₁.2, heq, shockCurve_self hu₀]))
  set x₀ := Real.sqrt u₀.1; set x₁ := Real.sqrt u₁.1
  have hx₀ : x₀ ≠ 0 := (Real.sqrt_pos.mpr hu₀').ne'
  have hx₁ : x₁ ≠ 0 := (Real.sqrt_pos.mpr hu₁').ne'
  have hx_ne : x₁ ≠ x₀ := fun h ↦ hρ_ne (by
    rw [← Real.sq_sqrt hu₁'.le, ← Real.sq_sqrt hu₀'.le]; exact congrArg (· ^ 2) h)
  ext z; simp only [mem_inter_iff, mem_shockGraph_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hz, hz0⟩, ⟨_, hz1⟩⟩
    set x := Real.sqrt z.1
    have hx : x ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    have h0 : z.2 / z.1 = velocity u₀ + (-1 : ℝ) ^ i * a * (x / x₀ - x₀ / x) := by
      rw [hz0, shockCurve_def, mul_div_cancel_right₀ _ hz.ne',
        Real.sqrt_div hz.le, Real.sqrt_div hu₀'.le]
    have h1 : z.2 / z.1 = velocity u₁ + (-1 : ℝ) ^ i * a * (x / x₁ - x₁ / x) := by
      rw [hz1, shockCurve_def, mul_div_cancel_right₀ _ hz.ne',
        Real.sqrt_div hz.le, Real.sqrt_div hu₁'.le]
    have h10 : velocity u₁ = velocity u₀ + (-1 : ℝ) ^ i * a * (x₁ / x₀ - x₀ / x₁) := by
      rw [velocity_def, hu₁.2, shockCurve_def, mul_div_cancel_right₀ _ hu₁'.ne',
        Real.sqrt_div hu₁'.le, Real.sqrt_div hu₀'.le]
    have hs : (-1 : ℝ) ^ i * a ≠ 0 := mul_ne_zero (pow_ne_zero i (by norm_num)) ha
    have hdiff : (x / x₀ - x₀ / x) - (x / x₁ - x₁ / x) - (x₁ / x₀ - x₀ / x₁) = 0 := by
      apply mul_left_cancel₀ hs; linear_combination h0.symm + h1 + h10
    have hprod : (x - x₀) * (x - x₁) * (x₁ - x₀) = 0 := by
      have := congrArg (· * (x * x₀ * x₁)) hdiff
      field_simp [hx, hx₀, hx₁] at this ⊢; linarith
    rcases mul_eq_zero.mp hprod with h01 | hne'
    · rcases mul_eq_zero.mp h01 with hzx₀ | hzx₁
      · have hzx : z.1 = u₀.1 := by
          rw [← Real.sq_sqrt hz.le, ← Real.sq_sqrt hu₀'.le]
          exact congrArg (· ^ 2) (sub_eq_zero.mp hzx₀)
        left; exact Prod.ext hzx (by rw [hz0, hzx, shockCurve_self hu₀])
      · have hzx : z.1 = u₁.1 := by
          rw [← Real.sq_sqrt hz.le, ← Real.sq_sqrt hu₁'.le]
          exact congrArg (· ^ 2) (sub_eq_zero.mp hzx₁)
        right; exact Prod.ext hzx (by rw [hz1, hzx, shockCurve_self hu₁_dom])
    · exact absurd (sub_eq_zero.mp hne') hx_ne
  · rintro (rfl | rfl)
    · refine ⟨⟨hu₀', (shockCurve_self hu₀).symm⟩, ⟨hu₀', ?_⟩⟩
      rw [shockCurve_def, velocity_def, hu₁.2, shockCurve_def, velocity_def,
        mul_div_cancel_right₀ _ hu₁'.ne', Real.sqrt_div hu₁'.le, Real.sqrt_div hu₀'.le]
      field_simp [hx₀, hx₁, hu₀'.ne']; ring
    · exact ⟨⟨hu₁', hu₁.2⟩, ⟨hu₁', (shockCurve_self hu₁_dom).symm⟩⟩

end Papers.arxiv_2610_18242

end


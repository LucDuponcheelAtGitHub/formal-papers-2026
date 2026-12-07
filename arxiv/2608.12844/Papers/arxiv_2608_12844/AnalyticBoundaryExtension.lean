module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchwarzFunction
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Papers.arxiv_2608_12844.JordanSeparation
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Schwarz Reflection Boundary Extensions for Analytic Jordan Domains

This module establishes the boundary holomorphic extension theorems and unit-circle Hausdorff
measure identity used in Section 3 of Paata Ivanisvili's paper
*"The Hayman--Wu constant is $\pi^2$"* (`arXiv:2608.12844`), formalized under standard Lean axioms:

1. **One-dimensional Hausdorff measure of the unit circle**:
   `hausdorffMeasure_one_sphere_unit` proves `μH[1] (Metric.sphere (0 : ℂ) 1) = 2π`.
2. **Holomorphic extension across real intervals mapped to an analytic Jordan boundary**:
   `exists_differentiableOn_nhd_interval_of_mapsTo_analytic_frontier` extends a map `G` that is
   holomorphic on the upper half-plane, continuous up to `ℝ`, and maps an open set `J ⊆ ℝ` into the
   regular analytic boundary `frontier D` of a Jordan domain `D` to a holomorphic map on an open
   neighborhood of `ℍ ∪ J`.
3. **Global holomorphic extension across the closure of an analytic Jordan domain**:
   `exists_differentiableOn_nhd_closure_of_isRegularAnalyticCurve` combines Carathéodory's
   homeomorphic boundary extension with local Schwarz reflection in flattening charts to extend any
   conformal bijection `f : Ω → 𝔻` on an analytic Jordan domain `Ω` holomorphically to an open
   neighborhood `W` of `closure Ω`, mapping `closure Ω` and `frontier Ω` bijectively onto
   `closedBall 0 1` and `sphere 0 1`.

## Main declarations

* `Papers.«arxiv-2608.12844».hausdorffMeasure_one_sphere_unit`
* `Papers.«arxiv-2608.12844».exists_differentiableOn_nhd_interval_of_mapsTo_analytic_frontier`
* `Papers.«arxiv-2608.12844».exists_differentiableOn_nhd_closure_of_isRegularAnalyticCurve`

## Source correspondence

Corresponds to Section 3 ("The analytic Jordan case") of `S-V3.tex`:
* Schwarz reflection of `G_k` across each open boundary interval:
  `exists_differentiableOn_nhd_interval_of_mapsTo_analytic_frontier`.
* Carathéodory homeomorphic boundary correspondence and Schwarz reflection of `f : Ω → 𝔻` across
  `∂Ω`: `exists_differentiableOn_nhd_closure_of_isRegularAnalyticCurve`.
* Arc length `ℋ¹(𝕋) = 2π` of the unit circle: `hausdorffMeasure_one_sphere_unit`.

-/

public section

namespace Papers.arxiv_2608_12844

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### One-Dimensional Hausdorff Measure of the Unit Circle -/

/-- Decomposition of the unit circle in `ℂ` into the injective open-interval arc `(0, 2π)` under
`circleMap 0 1` and the single point `1`. -/
private lemma sphere_zero_one_eq_image_circleMap_union_singleton :
    Metric.sphere (0 : ℂ) 1 = circleMap (0 : ℂ) 1 '' Set.Ioo 0 (2 * Real.pi) ∪ {(1 : ℂ)} := by
  ext z
  simp only [mem_sphere_zero_iff_norm, mem_union, mem_image, mem_Ioo, mem_singleton_iff]
  constructor
  · intro hz
    by_cases hz1 : z = 1
    · exact Or.inr hz1
    · left
      have hexp : circleMap (0 : ℂ) 1 (Complex.arg z) = z := by
        rw [circleMap_zero, ofReal_one, one_mul]
        simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
      have harg_mem : Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
      have harg_ne : Complex.arg z ≠ 0 := by
        intro h0
        apply hz1
        rw [← hexp, h0, circleMap_zero]
        simp
      rcases lt_trichotomy (Complex.arg z) 0 with hneg | hzero | hpos
      · refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith [harg_mem.1], by linarith⟩, ?_⟩
        rw [periodic_circleMap (0 : ℂ) 1 (Complex.arg z), hexp]
      · exact absurd hzero harg_ne
      · exact ⟨Complex.arg z, ⟨hpos, by linarith [harg_mem.2, Real.pi_pos]⟩, hexp⟩
  · rintro (⟨θ, -, rfl⟩ | rfl)
    · simp
    · exact norm_one

/-- The one-dimensional Hausdorff measure of the unit circle `Metric.sphere (0 : ℂ) 1` is `2π`. -/
theorem hausdorffMeasure_one_sphere_unit :
    MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) =
      ENNReal.ofReal (2 * Real.pi) := by
  have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  rw [sphere_zero_one_eq_image_circleMap_union_singleton,
    ← MeasureTheory.hausdorffMeasure_one_image_circleMap_unit]
  exact le_antisymm ((measure_union_le _ _).trans (by rw [measure_singleton, add_zero]))
    (measure_mono subset_union_left)

/-! ### Schwarz Reflection Across Open Intervals Mapped to an Analytic Frontier -/

/-- Open balls centered at real points in `ℂ` are invariant under complex conjugation. -/
private lemma mapsTo_conj_ball_ofReal (x r : ℝ) :
    Set.MapsTo (starRingEnd ℂ) (Metric.ball (x : ℂ) r) (Metric.ball (x : ℂ) r) := by
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  calc dist (starRingEnd ℂ z) (x : ℂ)
      = dist (starRingEnd ℂ z) (starRingEnd ℂ (x : ℂ)) := by rw [Complex.conj_ofReal]
    _ = dist z (x : ℂ) := Complex.dist_conj_conj z (x : ℂ)
    _ < r := hz

/-- Projecting a point in an open ball centered on `ℝ` onto its real part stays in that ball. -/
private lemma ofReal_re_mem_ball_ofReal {x r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (x : ℂ) r) :
    (z.re : ℂ) ∈ Metric.ball (x : ℂ) r := by
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have h1 : ‖(z.re : ℂ) - (x : ℂ)‖ = |(z - (x : ℂ)).re| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.sub_re,
      Complex.ofReal_re]
  exact (h1.trans_le (Complex.abs_re_le_norm (z - (x : ℂ)))).trans_lt hz

/-- Local Schwarz reflection at a single real point `x ∈ J` where `G` maps `ℍ` into an analytic
Jordan domain `D` and maps `J` into `frontier D`. -/
private lemma exists_local_extension_at_real_point
    {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    (hD_an : Complex.IsRegularAnalyticCurve (frontier D))
    {G : ℂ → ℂ} (hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hG_diff : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet)
    (hG_maps : Set.MapsTo G UpperHalfPlane.upperHalfPlaneSet D)
    {J : Set ℝ} (hJ_open : IsOpen J)
    (hGJ : Set.MapsTo (fun t : ℝ => G (t : ℂ)) J (frontier D))
    {x : ℝ} (hx : x ∈ J) :
    ∃ (δ : ℝ) (G_loc : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ G_loc (Metric.ball (x : ℂ) δ) ∧
      Set.EqOn G_loc G (Metric.ball (x : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im}) := by
  obtain ⟨r, W, φ, hr, hWo, hpW, hφd, _, _, hφbij, hWD, hWfr, _⟩ :=
    exists_halfPlane_chart_of_isJordanDomain hD hD_an (hGJ hx)
  let e := hφd.toOpenPartialHomeomorph Metric.isOpen_ball hφbij.injOn
  have he_src : e.source = Metric.ball (0 : ℂ) r :=
    DifferentiableOn.toOpenPartialHomeomorph_source hφd Metric.isOpen_ball hφbij.injOn
  have he_tgt : e.target = W := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφbij.image_eq]
  have he_app : ∀ w, e w = φ w :=
    DifferentiableOn.toOpenPartialHomeomorph_apply hφd Metric.isOpen_ball hφbij.injOn
  have he_symm_diff : DifferentiableOn ℂ e.symm W := by
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_coe_symm, hφbij.image_eq] using
      hφd.differentiableOn_toOpenPartialHomeomorph_symm Metric.isOpen_ball hφbij.injOn
  obtain ⟨δ₁, hδ₁, hδ₁J⟩ := Metric.isOpen_iff.mp hJ_open x hx
  have hx_nonneg : (x : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  obtain ⟨εW, hεW, hballW⟩ := Metric.isOpen_iff.mp hWo (G (x : ℂ)) hpW
  obtain ⟨δ₂, hδ₂, hδ₂W⟩ :=
    Metric.continuousWithinAt_iff.mp (hG_cont (x : ℂ) hx_nonneg) εW hεW
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let B := Metric.ball (x : ℂ) δ
  have hG_B_W : ∀ z ∈ B ∩ {z : ℂ | 0 ≤ z.im}, G z ∈ W := fun z ⟨hzB, hzim⟩ =>
    hballW (hδ₂W hzim (lt_of_lt_of_le (Metric.mem_ball.mp hzB) (min_le_right _ _)))
  have hcoord : ∀ z ∈ B ∩ {z : ℂ | 0 ≤ z.im},
      e.symm (G z) ∈ Metric.ball (0 : ℂ) r ∧ (z.im = 0 → (e.symm (G z)).im = 0) := by
    intro z ⟨hzB, hzim⟩
    have hzW : G z ∈ W := hG_B_W z ⟨hzB, hzim⟩
    have hinv : φ (e.symm (G z)) = G z := by simpa [he_app] using e.right_inv (he_tgt ▸ hzW)
    have hmem_src : e.symm (G z) ∈ Metric.ball (0 : ℂ) r := he_src ▸ e.map_target (he_tgt ▸ hzW)
    rcases lt_or_eq_of_le (show 0 ≤ z.im from hzim) with hpos | hzero
    · have hGD : G z ∈ W ∩ D := ⟨hzW, hG_maps hpos⟩
      rw [hWD] at hGD
      obtain ⟨w, ⟨hwB, _⟩, hw_eq⟩ := hGD
      have heq_w : e.symm (G z) = w := hφbij.injOn hmem_src hwB (hinv.trans hw_eq.symm)
      exact ⟨heq_w ▸ hwB, fun h0 => absurd h0 hpos.ne'⟩
    · have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzero])
      have hz_re_J : z.re ∈ J := by
        apply hδ₁J
        have hreB := ofReal_re_mem_ball_ofReal (Metric.ball_subset_ball (min_le_left _ _) hzB)
        rwa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ← Real.dist_eq, ← Metric.mem_ball] at hreB
      have hGfr : G z ∈ W ∩ frontier D := ⟨hzW, hz_real ▸ hGJ hz_re_J⟩
      rw [hWfr] at hGfr
      obtain ⟨w, ⟨hwB, hwim⟩, hw_eq⟩ := hGfr
      have heq_w : e.symm (G z) = w := hφbij.injOn hmem_src hwB (hinv.trans hw_eq.symm)
      exact ⟨heq_w ▸ hwB, fun _ => heq_w.symm ▸ hwim⟩
  let g : ℂ → ℂ := fun z => e.symm (G z)
  have hg_cont : ContinuousOn g (B ∩ {z : ℂ | 0 ≤ z.im}) :=
    he_symm_diff.continuousOn.comp (hG_cont.mono inter_subset_right) hG_B_W
  have hg_diff : DifferentiableOn ℂ g (B ∩ {z : ℂ | 0 < z.im}) :=
    he_symm_diff.comp (hG_diff.mono inter_subset_right) fun z ⟨hzB, hzim⟩ =>
      hG_B_W z ⟨hzB, le_of_lt (show 0 < z.im from hzim)⟩
  have hg_real : ∀ z ∈ B, z.im = 0 → (g z).im = 0 := fun z hzB hzim =>
    (hcoord z ⟨hzB, hzim.ge⟩).2 hzim
  have hrefl_diff : DifferentiableOn ℂ (TauCeti.schwarzReflection g) B :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric Metric.isOpen_ball
      (mapsTo_conj_ball_ofReal x δ) hg_cont hg_diff hg_real
  have hrefl_maps : Set.MapsTo (TauCeti.schwarzReflection g) B (Metric.ball (0 : ℂ) r) := by
    intro z hzB
    by_cases hzim : 0 ≤ z.im
    · rw [TauCeti.schwarzReflection_of_im_nonneg hzim]
      exact (hcoord z ⟨hzB, hzim⟩).1
    · have hneg : z.im < 0 := lt_of_not_ge hzim
      rw [TauCeti.schwarzReflection_of_im_neg hneg]
      have hconjB : starRingEnd ℂ z ∈ B := mapsTo_conj_ball_ofReal x δ hzB
      have hconjim : 0 ≤ (starRingEnd ℂ z).im := by simp [hneg.le]
      have hmem := (hcoord (starRingEnd ℂ z) ⟨hconjB, hconjim⟩).1
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hmem
  refine ⟨δ, fun z => φ (TauCeti.schwarzReflection g z), hδ, hφd.comp hrefl_diff hrefl_maps, ?_⟩
  intro z ⟨hzB, hzim⟩
  dsimp only
  rw [TauCeti.schwarzReflection_of_im_nonneg hzim]
  simpa [g, he_app] using e.right_inv (he_tgt ▸ hG_B_W z ⟨hzB, hzim⟩)

/-- If `G : ℂ → ℂ` is continuous on the closed upper half-plane, holomorphic on the open upper
half-plane `ℍ`, maps `ℍ` into an analytic Jordan domain `D`, and maps an open set `J ⊆ ℝ` into
`frontier D`, then `G` extends holomorphically to an open neighborhood of `ℍ ∪ J`. -/
theorem exists_differentiableOn_nhd_interval_of_mapsTo_analytic_frontier
    {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    (hD_an : Complex.IsRegularAnalyticCurve (frontier D))
    {G : ℂ → ℂ} (hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.im})
    (hG_diff : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet)
    (hG_maps : Set.MapsTo G UpperHalfPlane.upperHalfPlaneSet D)
    {J : Set ℝ} (hJ_open : IsOpen J)
    (hGJ : Set.MapsTo (fun x : ℝ => G (x : ℂ)) J (frontier D)) :
    ∃ (U_J : Set ℂ) (G_J : ℂ → ℂ),
      IsOpen U_J ∧
      UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' J) ⊆ U_J ∧
      DifferentiableOn ℂ G_J U_J ∧
      Set.EqOn G_J G (UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' J)) := by
  classical
  have hloc : ∀ x : J, ∃ (δ : ℝ) (G_loc : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ G_loc (Metric.ball ((x : ℝ) : ℂ) δ) ∧
      Set.EqOn G_loc G (Metric.ball ((x : ℝ) : ℂ) δ ∩ {z : ℂ | 0 ≤ z.im}) :=
    fun x => exists_local_extension_at_real_point hD hD_an hG_cont hG_diff hG_maps hJ_open hGJ x.2
  choose δ G_loc hδ hG_loc_diff hG_loc_eq using hloc
  let B : J → Set ℂ := fun x => Metric.ball ((x : ℝ) : ℂ) (δ x)
  have hcompat : ∀ (x y : J) {z : ℂ}, z ∈ B x → z ∈ B y → G_loc x z = G_loc y z := by
    intro x y z hzBx hzBy
    have hre : (z.re : ℂ) ∈ B x ∩ B y :=
      ⟨ofReal_re_mem_ball_ofReal hzBx, ofReal_re_mem_ball_ofReal hzBy⟩
    have hBxy_open : IsOpen (B x ∩ B y) := Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hBxy_open (z.re : ℂ) hre
    let w₀ : ℂ := (z.re : ℂ) + ((ε / 2 : ℝ) : ℂ) * I
    have hw₀_ball : w₀ ∈ Metric.ball (z.re : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
      linarith
    have hw₀_Bxy : w₀ ∈ B x ∩ B y := hball_sub hw₀_ball
    have hw₀_im : 0 < w₀.im := by simp [w₀]; linarith
    have hU_open : IsOpen ((B x ∩ B y) ∩ UpperHalfPlane.upperHalfPlaneSet) :=
      hBxy_open.inter UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hev : ∀ᶠ w in 𝓝[≠] w₀, G_loc x w = G_loc y w := by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds ⟨hw₀_Bxy, hw₀_im⟩)] with w ⟨hwB, hwH⟩
      have hw_nonneg : 0 ≤ w.im := le_of_lt hwH
      exact (hG_loc_eq x ⟨hwB.1, hw_nonneg⟩).trans (hG_loc_eq y ⟨hwB.2, hw_nonneg⟩).symm
    exact ((hG_loc_diff x).mono inter_subset_left |>.analyticOnNhd hBxy_open)
      |>.eqOn_of_preconnected_of_frequently_eq
        ((hG_loc_diff y).mono inter_subset_right |>.analyticOnNhd hBxy_open)
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hw₀_Bxy hev.frequently
        ⟨hzBx, hzBy⟩
  let U_J : Set ℂ := UpperHalfPlane.upperHalfPlaneSet ∪ ⋃ x : J, B x
  let G_J : ℂ → ℂ := fun z =>
    if z ∈ UpperHalfPlane.upperHalfPlaneSet then G z
    else if h : ∃ x : J, z ∈ B x then G_loc (Classical.choose h) z
    else 0
  have hG_J_on_H : Set.EqOn G_J G UpperHalfPlane.upperHalfPlaneSet := fun z hz => by
    simp only [G_J, hz, ↓reduceIte]
  have hG_J_on_B : ∀ x : J, Set.EqOn G_J (G_loc x) (B x) := by
    intro x z hzBx
    by_cases hzH : z ∈ UpperHalfPlane.upperHalfPlaneSet
    · have hzim : 0 ≤ z.im := le_of_lt hzH
      simp only [G_J, hzH, ↓reduceIte]
      exact (hG_loc_eq x ⟨hzBx, hzim⟩).symm
    · have hex : ∃ y : J, z ∈ B y := ⟨x, hzBx⟩
      simp only [G_J, hzH, ↓reduceIte, hex, ↓reduceDIte]
      exact hcompat (Classical.choose hex) x (Classical.choose_spec hex) hzBx
  refine ⟨U_J, G_J,
    UpperHalfPlane.isOpen_upperHalfPlaneSet.union (isOpen_iUnion fun _ => Metric.isOpen_ball),
    ?_, ?_, ?_⟩
  · rintro z (hzH | ⟨x, hxJ, rfl⟩)
    · exact Or.inl hzH
    · exact Or.inr (mem_iUnion.mpr ⟨⟨x, hxJ⟩, Metric.mem_ball_self (hδ ⟨x, hxJ⟩)⟩)
  · rintro z (hzH | hzU)
    · exact ((hG_diff.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzH)).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzH) hG_J_on_H)).differentiableWithinAt
    · obtain ⟨x, hzBx⟩ := mem_iUnion.mp hzU
      exact (((hG_loc_diff x).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzBx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds hzBx) (hG_J_on_B x))).differentiableWithinAt
  · rintro z (hzH | ⟨x, hxJ, rfl⟩)
    · exact hG_J_on_H hzH
    · let x' : J := ⟨x, hxJ⟩
      have hxB : (x : ℂ) ∈ B x' := Metric.mem_ball_self (hδ x')
      have hxim : 0 ≤ (x : ℂ).im := by simp
      exact (hG_J_on_B x' hxB).trans (hG_loc_eq x' ⟨hxB, hxim⟩)

/-! ### Global Holomorphic Extension Across the Closure of an Analytic Jordan Domain -/

/-- If `f` maps `A` bijectively onto `B` and maps a subset `A₀ ⊆ A` bijectively onto `B₀ ⊆ B`,
then `f` maps `A \ A₀` bijectively onto `B \ B₀`. -/
private lemma bijOn_sdiff_of_bijOn {α β : Type*} {f : α → β} {A A₀ : Set α} {B B₀ : Set β}
    (hAB : Set.BijOn f A B) (hA₀ : A₀ ⊆ A) (h0 : Set.BijOn f A₀ B₀) :
    Set.BijOn f (A \ A₀) (B \ B₀) := by
  refine ⟨fun x ⟨hxA, hxA₀⟩ => ⟨hAB.mapsTo hxA, fun hfx => ?_⟩, hAB.injOn.mono Set.sdiff_subset,
    fun y ⟨hyB, hyB₀⟩ => ?_⟩
  · obtain ⟨x₀, hx₀, heq⟩ := h0.surjOn hfx
    exact hxA₀ (hAB.injOn (hA₀ hx₀) hxA heq ▸ hx₀)
  · obtain ⟨x, hxA, rfl⟩ := hAB.surjOn hyB
    exact ⟨x, ⟨hxA, fun hxA₀ => hyB₀ (h0.mapsTo hxA₀)⟩, rfl⟩

/-- Carathéodory homeomorphic boundary extension of a conformal bijection `f : Ω → ball 0 1` on a
Jordan domain `Ω`. -/
private lemma exists_continuousOn_closure_bijOn_closedBall_of_isJordanDomain
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_bij : Set.BijOn f Ω (Metric.ball (0 : ℂ) 1)) :
    ∃ f_cl : ℂ → ℂ,
      ContinuousOn f_cl (closure Ω) ∧
      Set.EqOn f_cl f Ω ∧
      Set.BijOn f_cl (closure Ω) (Metric.closedBall (0 : ℂ) 1) ∧
      Set.BijOn f_cl (frontier Ω) (Metric.sphere (0 : ℂ) 1) := by
  classical
  let e := hf_diff.toOpenPartialHomeomorph hΩ.isOpen hf_bij.injOn
  have he_src : e.source = Ω :=
    DifferentiableOn.toOpenPartialHomeomorph_source hf_diff hΩ.isOpen hf_bij.injOn
  have he_tgt : e.target = Metric.ball (0 : ℂ) 1 := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hf_bij.image_eq]
  have he_app : ∀ z, e z = f z :=
    DifferentiableOn.toOpenPartialHomeomorph_apply hf_diff hΩ.isOpen hf_bij.injOn
  have hg_diff : DifferentiableOn ℂ e.symm (Metric.ball (0 : ℂ) 1) := by
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_coe_symm, hf_bij.image_eq] using
      hf_diff.differentiableOn_toOpenPartialHomeomorph_symm hΩ.isOpen hf_bij.injOn
  have hg_bij : Set.BijOn e.symm (Metric.ball (0 : ℂ) 1) Ω := by
    simpa only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
      he_src, he_tgt] using e.symm.bijOn
  have hg_img : e.symm '' Metric.ball (0 : ℂ) 1 = Ω := hg_bij.image_eq
  have : LocallyConnectedSpace (frontier (e.symm '' Metric.ball (0 : ℂ) 1)) := by
    rw [hg_img]; exact hΩ.locallyConnectedSpace_frontier
  obtain ⟨G, hGc, hGg⟩ :=
    TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
      hg_diff hg_bij.injOn (hg_img.symm ▸ hΩ.isBounded)
  have hGi : Set.InjOn G (Metric.closedBall (0 : ℂ) 1) :=
    (hg_img.symm ▸ hΩ).injOn_closedBall_of_conformal hg_diff hg_bij.injOn hGc hGg
  have hcl_ball : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball 0 one_ne_zero
  have hGc' : ContinuousOn G (closure (Metric.ball (0 : ℂ) 1)) := by rwa [hcl_ball]
  have hGi' : Set.InjOn G (closure (Metric.ball (0 : ℂ) 1)) := by rwa [hcl_ball]
  have himg_cl : closure (e.symm '' Metric.ball (0 : ℂ) 1) = closure Ω := by rw [hg_img]
  let E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure Ω :=
    (Homeomorph.setCongr hcl_ball.symm).trans
      ((TauCeti.closureHomeomorph isBounded_ball hGc' hGg hGi').trans
        (Homeomorph.setCongr himg_cl))
  have hE_apply : ∀ w : Metric.closedBall (0 : ℂ) 1, (E w : ℂ) = G w := fun w =>
    TauCeti.coe_closureHomeomorph_apply isBounded_ball hGc' hGg hGi' ⟨w.1, hcl_ball.symm ▸ w.2⟩
  let f_cl : ℂ → ℂ := fun z => if hz : z ∈ closure Ω then (E.symm ⟨z, hz⟩ : ℂ) else 0
  have hf_cl_cont : ContinuousOn f_cl (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrest : (closure Ω).domRestrict f_cl = fun x : closure Ω => (E.symm x : ℂ) := by
      ext ⟨z, hz⟩; simp only [Set.domRestrict, f_cl, hz, ↓reduceDIte]
    rw [hrest]
    exact continuous_subtype_val.comp E.symm.continuous
  have hf_cl_eq : Set.EqOn f_cl f Ω := by
    intro z hz
    have hfz : f z ∈ Metric.ball (0 : ℂ) 1 := hf_bij.mapsTo hz
    have hfz_cl : f z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hfz
    have hEfz : E ⟨f z, hfz_cl⟩ = ⟨z, subset_closure hz⟩ := by
      apply Subtype.ext
      rw [hE_apply, hGg hfz]
      simpa only [he_app] using e.left_inv (he_src ▸ hz)
    have hsymm : E.symm ⟨z, subset_closure hz⟩ = ⟨f z, hfz_cl⟩ := by
      rw [← hEfz, E.symm_apply_apply]
    simp [f_cl, subset_closure hz, hsymm]
  have hf_cl_bij : Set.BijOn f_cl (closure Ω) (Metric.closedBall (0 : ℂ) 1) := by
    refine ⟨fun z hz => by simp only [f_cl, hz, ↓reduceDIte]; exact (E.symm ⟨z, hz⟩).2,
      fun z₁ hz₁ z₂ hz₂ heq => ?_, fun w hw => ?_⟩
    · simp only [f_cl, hz₁, hz₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (E.symm.injective (Subtype.ext heq))
    · refine ⟨(E ⟨w, hw⟩ : ℂ), (E ⟨w, hw⟩).2, ?_⟩
      simp [f_cl, (E ⟨w, hw⟩).2]
  have hf_cl_fr : Set.BijOn f_cl (frontier Ω) (Metric.sphere (0 : ℂ) 1) := by
    rw [hΩ.isOpen.frontier_eq, ← closedBall_sdiff_ball]
    exact bijOn_sdiff_of_bijOn hf_cl_bij subset_closure (hf_bij.congr hf_cl_eq.symm)
  exact ⟨f_cl, hf_cl_cont, hf_cl_eq, hf_cl_bij, hf_cl_fr⟩

/-- Local Schwarz reflection from a half-disc into the unit circle via the rotated Cayley
transform centered at `h 0 ∈ sphere 0 1`. -/
private lemma exists_differentiableOn_ball_eqOn_of_mapsTo_sphere
    {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 ≤ w.im}))
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}))
    (hh_sph : ∀ w ∈ Metric.ball (0 : ℂ) r, w.im = 0 → h w ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ (s : ℝ) (H : ℂ → ℂ), 0 < s ∧ s ≤ r ∧
      DifferentiableOn ℂ H (Metric.ball (0 : ℂ) s) ∧
      Set.EqOn H h (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 ≤ w.im}) := by
  let ζ₀ : ℂ := h 0
  have hζ₀_norm : ‖ζ₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hh_sph 0 (Metric.mem_ball_self hr) Complex.zero_im)
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ₀_norm]; exact one_ne_zero)
  have hζ₀_conj : ζ₀ * starRingEnd ℂ ζ₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ₀_norm, one_pow, ofReal_one]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 ≤ w.im} :=
    ⟨Metric.mem_ball_self hr, by simp⟩
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hh_cont 0 h0_mem) 1 zero_lt_one
  let s := min r δ₀
  have hs0 : 0 < s := lt_min hr hδ₀
  have hsr : s ≤ r := min_le_left r δ₀
  let Bs := Metric.ball (0 : ℂ) s
  have hh_dist : ∀ w ∈ Bs ∩ {w : ℂ | 0 ≤ w.im}, ‖h w - ζ₀‖ < 1 := fun w ⟨hwB, hwim⟩ => by
    have hw_r : w ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hsr hwB
    have hw_δ₀ : dist w 0 < δ₀ := lt_of_lt_of_le (Metric.mem_ball.mp hwB) (min_le_right r δ₀)
    simpa only [dist_eq_norm] using hδ₀_ball ⟨hw_r, hwim⟩ hw_δ₀
  let C : ℂ → ℂ := fun ζ => I * (ζ₀ - ζ) / (ζ₀ + ζ)
  let C_inv : ℂ → ℂ := fun u => ζ₀ * (I - u) / (I + u)
  have hC_den_gt : ∀ {ζ : ℂ}, ‖ζ - ζ₀‖ < 1 → 1 < ‖ζ₀ + ζ‖ := by
    intro ζ hζ
    have h2 : (2 : ℝ) = ‖(ζ₀ + ζ) - (ζ - ζ₀)‖ := by
      have heq : (ζ₀ + ζ) - (ζ - ζ₀) = (2 : ℂ) * ζ₀ := by ring
      rw [heq, norm_mul, Complex.norm_ofNat, hζ₀_norm, mul_one]
    have htri : ‖(ζ₀ + ζ) - (ζ - ζ₀)‖ ≤ ‖ζ₀ + ζ‖ + ‖ζ - ζ₀‖ := norm_sub_le _ _
    linarith
  have hC_maps : Set.MapsTo C (Metric.ball ζ₀ 1) (Metric.ball (0 : ℂ) 1) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    have hden : 1 < ‖ζ₀ + ζ‖ := hC_den_gt hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [C]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev,
      div_lt_one (zero_lt_one.trans hden)]
    exact hζ.trans hden
  have hC_diff : DifferentiableOn ℂ C (Metric.ball ζ₀ 1) := by
    refine ((differentiableOn_const ζ₀).sub differentiableOn_id |>.const_mul I).div
      ((differentiableOn_const ζ₀).add differentiableOn_id) fun ζ hζ => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    exact norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans (hC_den_gt hζ)))
  have hC_real : ∀ {ζ : ℂ}, ‖ζ‖ = 1 → ζ₀ + ζ ≠ 0 → (C ζ).im = 0 := by
    intro ζ hζ hsum
    have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, ofReal_one]
    apply Complex.conj_eq_iff_im.mp
    dsimp only [C]
    simp only [map_div₀, map_mul, Complex.conj_I, map_sub, map_add]
    have hcsum : starRingEnd ℂ ζ₀ + starRingEnd ℂ ζ ≠ 0 := by
      intro hc
      apply hsum
      apply (starRingEnd ℂ).injective
      simpa only [map_add, map_zero] using hc
    rw [div_eq_div_iff hcsum hsum]
    linear_combination (-2 * I) * hζ₀_conj + (2 * I) * hζ_conj
  have hCinv_diff : DifferentiableOn ℂ C_inv (Metric.ball (0 : ℂ) 1) := by
    refine ((differentiableOn_const I).sub differentiableOn_id |>.const_mul ζ₀).div
      ((differentiableOn_const I).add differentiableOn_id) fun u hu hsum => ?_
    have hu_eq : u = -I := eq_neg_of_add_eq_zero_right hsum
    have hu_norm : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [hu_eq, norm_neg, Complex.norm_I] at hu_norm
    exact lt_irrefl 1 hu_norm
  have hCinv_C : ∀ {ζ : ℂ}, ζ₀ + ζ ≠ 0 → C_inv (C ζ) = ζ := by
    intro ζ hsum
    have hIu : I + C ζ ≠ 0 := by
      dsimp only [C]
      intro h0
      have hmul := congrArg (· * (ζ₀ + ζ)) h0
      simp only [zero_mul, add_mul, div_mul_cancel₀ _ hsum] at hmul
      have h2 : (2 : ℂ) * I * ζ₀ = 0 := by linear_combination hmul
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hζ₀_ne h2
    dsimp only [C_inv, C]
    field_simp [hsum, hIu, hζ₀_ne]
    ring
  let g : ℂ → ℂ := fun w => C (h w)
  have hh_maps_ball : Set.MapsTo h (Bs ∩ {w : ℂ | 0 ≤ w.im}) (Metric.ball ζ₀ 1) :=
    fun w hw => Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hh_dist w hw)
  have hg_cont : ContinuousOn g (Bs ∩ {w : ℂ | 0 ≤ w.im}) :=
    hC_diff.continuousOn.comp
      (hh_cont.mono (inter_subset_inter_left _ (Metric.ball_subset_ball hsr))) hh_maps_ball
  have hg_diff : DifferentiableOn ℂ g (Bs ∩ {w : ℂ | 0 < w.im}) :=
    hC_diff.comp
      (hh_diff.mono (inter_subset_inter_left _ (Metric.ball_subset_ball hsr)))
      fun w ⟨hwB, hwim⟩ => hh_maps_ball ⟨hwB, le_of_lt (show 0 < w.im from hwim)⟩
  have hg_real : ∀ w ∈ Bs, w.im = 0 → (g w).im = 0 := by
    intro w hwB hwim
    have hnorm : ‖h w‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hh_sph w (Metric.ball_subset_ball hsr hwB) hwim)
    have hden : ζ₀ + h w ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans (hC_den_gt (hh_dist w ⟨hwB, hwim.ge⟩))))
    exact hC_real hnorm hden
  have hBs_symm : Set.MapsTo (starRingEnd ℂ) Bs Bs := by
    simpa using mapsTo_conj_ball_ofReal 0 s
  have hrefl_diff : DifferentiableOn ℂ (TauCeti.schwarzReflection g) Bs :=
    TauCeti.differentiableOn_schwarzReflection_of_symmetric Metric.isOpen_ball hBs_symm
      hg_cont hg_diff hg_real
  have hrefl_maps : Set.MapsTo (TauCeti.schwarzReflection g) Bs (Metric.ball (0 : ℂ) 1) := by
    intro w hwB
    by_cases hwim : 0 ≤ w.im
    · rw [TauCeti.schwarzReflection_of_im_nonneg hwim]
      exact hC_maps (hh_maps_ball ⟨hwB, hwim⟩)
    · have hneg : w.im < 0 := lt_of_not_ge hwim
      rw [TauCeti.schwarzReflection_of_im_neg hneg]
      have hconj : starRingEnd ℂ w ∈ Bs ∩ {u : ℂ | 0 ≤ u.im} :=
        ⟨hBs_symm hwB, by simp [hneg.le]⟩
      have hmem := hC_maps (hh_maps_ball hconj)
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hmem
  refine ⟨s, fun w => C_inv (TauCeti.schwarzReflection g w), hs0, hsr,
    hCinv_diff.comp hrefl_diff hrefl_maps, ?_⟩
  intro w ⟨hwB, hwim⟩
  dsimp only
  rw [TauCeti.schwarzReflection_of_im_nonneg hwim]
  have hden : ζ₀ + h w ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans (hC_den_gt (hh_dist w ⟨hwB, hwim⟩))))
  exact hCinv_C hden

/-- Local holomorphic extension of `f_cl` at a boundary point `p ∈ frontier Ω` of an analytic
Jordan domain `Ω`. -/
private lemma exists_local_extension_at_frontier_point
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {f f_cl : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_cl_cont : ContinuousOn f_cl (closure Ω))
    (hf_cl_eq : Set.EqOn f_cl f Ω)
    (hf_cl_fr : Set.MapsTo f_cl (frontier Ω) (Metric.sphere (0 : ℂ) 1))
    {p : ℂ} (hp : p ∈ frontier Ω) :
    ∃ (U_p : Set ℂ) (F_p : ℂ → ℂ),
      IsOpen U_p ∧ p ∈ U_p ∧
      DifferentiableOn ℂ F_p U_p ∧
      Set.EqOn F_p f_cl (U_p ∩ closure Ω) := by
  obtain ⟨r, W_p, φ, hr, _, _, hφd, hφ0, _, hφbij, hWΩ, hWfr, hWext⟩ :=
    exists_halfPlane_chart_of_isJordanDomain hΩ hΩ_an hp
  have hφ_upper_Ω : Set.MapsTo φ (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) Ω :=
    fun w hw => (hWΩ.ge ⟨w, hw, rfl⟩).2
  have hφ_zero_fr : Set.MapsTo φ (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}) (frontier Ω) :=
    fun w hw => (hWfr.ge ⟨w, hw, rfl⟩).2
  have hφ_nonneg_cl : Set.MapsTo φ (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 ≤ w.im}) (closure Ω) := by
    intro w ⟨hwB, hwim⟩
    rcases lt_or_eq_of_le (show 0 ≤ w.im from hwim) with hpos | hzero
    · exact subset_closure (hφ_upper_Ω ⟨hwB, hpos⟩)
    · exact frontier_subset_closure (hφ_zero_fr ⟨hwB, hzero.symm⟩)
  let h : ℂ → ℂ := fun w => f_cl (φ w)
  have hh_cont : ContinuousOn h (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 ≤ w.im}) :=
    hf_cl_cont.comp (hφd.continuousOn.mono inter_subset_left) hφ_nonneg_cl
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) :=
    (hf_diff.comp (hφd.mono inter_subset_left) hφ_upper_Ω).congr
      fun w hw => hf_cl_eq (hφ_upper_Ω hw)
  have hh_sph : ∀ w ∈ Metric.ball (0 : ℂ) r, w.im = 0 → h w ∈ Metric.sphere (0 : ℂ) 1 :=
    fun w hwB hwim => hf_cl_fr (hφ_zero_fr ⟨hwB, hwim⟩)
  obtain ⟨s, H, hs0, hsr, hH_diff, hH_eq⟩ :=
    exists_differentiableOn_ball_eqOn_of_mapsTo_sphere hr hh_cont hh_diff hh_sph
  obtain ⟨hUo, hpU, _, hφds, hφbijs, _, _, hUext⟩ :=
    shrink_halfPlane_chart hs0 hsr hφd hφ0 hφbij hWΩ hWfr hWext
  let U_p := φ '' Metric.ball (0 : ℂ) s
  let e_s := hφds.toOpenPartialHomeomorph Metric.isOpen_ball hφbijs.injOn
  have he_src : e_s.source = Metric.ball (0 : ℂ) s :=
    DifferentiableOn.toOpenPartialHomeomorph_source hφds Metric.isOpen_ball hφbijs.injOn
  have he_tgt : e_s.target = U_p := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφbijs.image_eq]
  have he_app : ∀ w, e_s w = φ w :=
    DifferentiableOn.toOpenPartialHomeomorph_apply hφds Metric.isOpen_ball hφbijs.injOn
  have he_symm_diff : DifferentiableOn ℂ e_s.symm U_p := by
    simpa only [e_s, DifferentiableOn.toOpenPartialHomeomorph_coe_symm, hφbijs.image_eq] using
      hφds.differentiableOn_toOpenPartialHomeomorph_symm Metric.isOpen_ball hφbijs.injOn
  have he_symm_maps : Set.MapsTo e_s.symm U_p (Metric.ball (0 : ℂ) s) :=
    fun z hzU => he_src ▸ e_s.map_target (he_tgt ▸ hzU)
  refine ⟨U_p, fun z => H (e_s.symm z), hUo, hpU, hH_diff.comp he_symm_diff he_symm_maps, ?_⟩
  intro z ⟨hzU, hzcl⟩
  have hwB : e_s.symm z ∈ Metric.ball (0 : ℂ) s := he_symm_maps hzU
  have hφw : φ (e_s.symm z) = z := by simpa [he_app] using e_s.right_inv (he_tgt ▸ hzU)
  have hwim : 0 ≤ (e_s.symm z).im := by
    by_contra hneg
    have hmem : z ∈ U_p ∩ (closure Ω)ᶜ :=
      hUext.ge ⟨e_s.symm z, ⟨hwB, lt_of_not_ge hneg⟩, hφw⟩
    exact hmem.2 hzcl
  dsimp only
  rw [hH_eq ⟨hwB, hwim⟩]
  simp only [h, hφw]

/-- **Schwarz reflection boundary extension for analytic Jordan domains**: Any conformal bijection
`f : Ω → Metric.ball (0 : ℂ) 1` on a Jordan domain `Ω` with regular analytic boundary `frontier Ω`
extends holomorphically to an open neighborhood `W` of `closure Ω` such that `f_ext` maps
`closure Ω` bijectively onto `Metric.closedBall (0 : ℂ) 1` and `frontier Ω` bijectively onto
`Metric.sphere (0 : ℂ) 1`. -/
theorem exists_differentiableOn_nhd_closure_of_isRegularAnalyticCurve
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_bij : Set.BijOn f Ω (Metric.ball (0 : ℂ) 1)) :
    ∃ (W : Set ℂ) (f_ext : ℂ → ℂ),
      IsOpen W ∧ closure Ω ⊆ W ∧
      DifferentiableOn ℂ f_ext W ∧
      Set.EqOn f_ext f Ω ∧
      Set.BijOn f_ext (closure Ω) (Metric.closedBall (0 : ℂ) 1) ∧
      Set.BijOn f_ext (frontier Ω) (Metric.sphere (0 : ℂ) 1) ∧
      Set.InjOn f_ext (closure Ω) := by
  classical
  obtain ⟨f_cl, hf_cl_cont, hf_cl_eq, hf_cl_bij, hf_cl_fr⟩ :=
    exists_continuousOn_closure_bijOn_closedBall_of_isJordanDomain hΩ hf_diff hf_bij
  have hloc : ∀ p : frontier Ω, ∃ (U_p : Set ℂ) (F_p : ℂ → ℂ),
      IsOpen U_p ∧ (p : ℂ) ∈ U_p ∧
      DifferentiableOn ℂ F_p U_p ∧
      Set.EqOn F_p f_cl (U_p ∩ closure Ω) :=
    fun p => exists_local_extension_at_frontier_point hΩ hΩ_an hf_diff hf_cl_cont hf_cl_eq
      hf_cl_fr.mapsTo p.2
  choose U_p F_p hU_open hp_mem hF_diff hF_eq using hloc
  have hρ_ex : ∀ p : frontier Ω, ∃ ρ > 0, Metric.ball (p : ℂ) ρ ⊆ U_p p :=
    fun p => Metric.isOpen_iff.mp (hU_open p) (p : ℂ) (hp_mem p)
  choose ρ hρ_pos hρ_sub using hρ_ex
  let B : frontier Ω → Set ℂ := fun p => Metric.ball (p : ℂ) (ρ p / 3)
  have hB_pos : ∀ p : frontier Ω, 0 < ρ p / 3 := fun p => div_pos (hρ_pos p) (by norm_num)
  have hB_sub_U : ∀ p : frontier Ω, B p ⊆ U_p p := fun p =>
    (Metric.ball_subset_ball (by linarith [hρ_pos p])).trans (hρ_sub p)
  have hcompat_le : ∀ (p q : frontier Ω) {z : ℂ},
      ρ p ≤ ρ q → z ∈ B p → z ∈ B q → F_p p z = F_p q z := by
    intro p q z hle hzBp hzBq
    have hBp_sub_Uq : B p ⊆ U_p q := by
      intro w hwBp
      apply hρ_sub q
      rw [Metric.mem_ball] at hwBp hzBp hzBq ⊢
      have h1 : dist w (q : ℂ) ≤ dist w (p : ℂ) + dist (p : ℂ) z + dist z (q : ℂ) :=
        dist_triangle4 w (p : ℂ) z (q : ℂ)
      rw [dist_comm (p : ℂ) z] at h1
      linarith
    obtain ⟨w₀, hw₀Bp, hw₀Ω⟩ :=
      mem_closure_iff.mp p.2.1 (B p) Metric.isOpen_ball (Metric.mem_ball_self (hB_pos p))
    have hBpΩ_open : IsOpen (B p ∩ Ω) := Metric.isOpen_ball.inter hΩ.isOpen
    have hev : ∀ᶠ w in 𝓝[≠] w₀, F_p p w = F_p q w := by
      filter_upwards [nhdsWithin_le_nhds (hBpΩ_open.mem_nhds ⟨hw₀Bp, hw₀Ω⟩)] with w ⟨hwBp, hwΩ⟩
      exact (hF_eq p ⟨hB_sub_U p hwBp, subset_closure hwΩ⟩).trans
        (hF_eq q ⟨hBp_sub_Uq hwBp, subset_closure hwΩ⟩).symm
    exact ((hF_diff p).mono (hB_sub_U p) |>.analyticOnNhd Metric.isOpen_ball)
      |>.eqOn_of_preconnected_of_frequently_eq
        ((hF_diff q).mono hBp_sub_Uq |>.analyticOnNhd Metric.isOpen_ball)
        (convex_ball _ _).isPreconnected hw₀Bp hev.frequently hzBp
  have hcompat : ∀ (p q : frontier Ω) {z : ℂ}, z ∈ B p → z ∈ B q → F_p p z = F_p q z := by
    intro p q z hzBp hzBq
    rcases le_total (ρ p) (ρ q) with hle | hge
    · exact hcompat_le p q hle hzBp hzBq
    · exact (hcompat_le q p hge hzBq hzBp).symm
  let W : Set ℂ := Ω ∪ ⋃ p : frontier Ω, B p
  let f_ext : ℂ → ℂ := fun z =>
    if z ∈ Ω then f z
    else if h : ∃ p : frontier Ω, z ∈ B p then F_p (Classical.choose h) z
    else 0
  have hf_ext_on_Ω : Set.EqOn f_ext f Ω := fun z hz => by simp [f_ext, hz]
  have hf_ext_on_B : ∀ p : frontier Ω, Set.EqOn f_ext (F_p p) (B p) := by
    intro p z hzBp
    by_cases hzΩ : z ∈ Ω
    · simp only [f_ext, hzΩ, ↓reduceIte]
      exact (hf_cl_eq hzΩ).symm.trans (hF_eq p ⟨hB_sub_U p hzBp, subset_closure hzΩ⟩).symm
    · have hex : ∃ q : frontier Ω, z ∈ B q := ⟨p, hzBp⟩
      simp only [f_ext, hzΩ, ↓reduceIte, hex, ↓reduceDIte]
      exact hcompat (Classical.choose hex) p (Classical.choose_spec hex) hzBp
  have hf_ext_eq_cl : Set.EqOn f_ext f_cl (closure Ω) := by
    intro z hzcl
    by_cases hzΩ : z ∈ Ω
    · exact (hf_ext_on_Ω hzΩ).trans (hf_cl_eq hzΩ).symm
    · have hzfr : z ∈ frontier Ω := by rw [hΩ.isOpen.frontier_eq]; exact ⟨hzcl, hzΩ⟩
      let p : frontier Ω := ⟨z, hzfr⟩
      have hzBp : z ∈ B p := Metric.mem_ball_self (hB_pos p)
      exact (hf_ext_on_B p hzBp).trans (hF_eq p ⟨hp_mem p, hzcl⟩)
  have hf_ext_bij_cl : Set.BijOn f_ext (closure Ω) (Metric.closedBall (0 : ℂ) 1) :=
    hf_cl_bij.congr hf_ext_eq_cl.symm
  refine ⟨W, f_ext,
    hΩ.isOpen.union (isOpen_iUnion fun _ => Metric.isOpen_ball),
    ?_, ?_, hf_ext_on_Ω, hf_ext_bij_cl,
    hf_cl_fr.congr (hf_ext_eq_cl.mono frontier_subset_closure).symm,
    hf_ext_bij_cl.injOn⟩
  · intro z hzcl
    by_cases hzΩ : z ∈ Ω
    · exact Or.inl hzΩ
    · have hzfr : z ∈ frontier Ω := by rw [hΩ.isOpen.frontier_eq]; exact ⟨hzcl, hzΩ⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨z, hzfr⟩, Metric.mem_ball_self (hB_pos ⟨z, hzfr⟩)⟩)
  · rintro z (hzΩ | hzU)
    · exact ((hf_diff.differentiableAt (hΩ.isOpen.mem_nhds hzΩ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hzΩ) hf_ext_on_Ω)).differentiableWithinAt
    · obtain ⟨p, hzBp⟩ := mem_iUnion.mp hzU
      exact ((((hF_diff p).mono (hB_sub_U p)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzBp)).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (Metric.isOpen_ball.mem_nhds hzBp) (hf_ext_on_B p))).differentiableWithinAt

end Papers.arxiv_2608_12844

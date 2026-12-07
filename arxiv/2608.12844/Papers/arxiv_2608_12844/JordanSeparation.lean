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
public import Mathlib.Data.Set.Card
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.Analysis.Complex.SymmetricJordanMap
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Inverse.BoundaryCluster
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.Separation
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.JordanCurve.Separation

/-!
# Analytic-Jordan Domain Decomposition and Boundary Separation

This module formalizes the boundary intersection finiteness, real-slice component finiteness,
regular analytic chart flattening, Jordan curve-cutting, and frontier local connectedness lemmas
used in Section 3 of Paata Ivanisvili, *The Hayman--Wu constant is $\pi^2$*
(`arXiv:2608.12844`). For a bounded analytic Jordan domain `Ω ⊆ ℂ`, let `Ω* = conj '' Ω` and
`U = Ω ∩ Ω*`.

## Main declarations

* `Papers.«arxiv-2608.12844».finite_frontier_inter_conj_of_ne`: when `Ω ≠ Ω*`, the intersection
  `frontier Ω ∩ frontier Ω*` is finite.
* `Papers.«arxiv-2608.12844».finite_connectedComponents_inter_real`: the real slice
  `{x : ℝ | (x : ℂ) ∈ Ω}` has finitely many connected components.
* `Papers.«arxiv-2608.12844».exists_halfPlane_chart_of_isJordanDomain`,
  `Papers.«arxiv-2608.12844».shrink_halfPlane_chart`: local biholomorphic flattening charts along
  `frontier Ω`.
* `Papers.«arxiv-2608.12844».isJordanDomain_halfDisc`,
  `Papers.«arxiv-2608.12844».isJordanDomain_sdiff_range_path`,
  `Papers.«arxiv-2608.12844».exists_injective_path_of_frontier_pair`: Jordan domain splitting along
  an interior arc joining two boundary points.
* `Papers.«arxiv-2608.12844».locallyConnectedSpace_frontier_component`,
  `Papers.«arxiv-2608.12844».local_nbhd_at_nonintersection`: local connectedness of `frontier V`
  and approach-region connectedness off `frontier Ω ∩ frontier Ω*`.

## Source correspondence

* Section 3, finiteness of `∂Ω ∩ ∂Ω*` and of the components `L_k` of `Ω ∩ ℝ`:
  `finite_frontier_inter_conj_of_ne`, `finite_connectedComponents_inter_real`.

-/

public section

namespace Papers.arxiv_2608_12844

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Conjugation and Regular Analytic Charts -/

/-- Complex conjugation maps open balls centered at `0` onto themselves. -/
private lemma conj_image_ball_zero (r : ℝ) :
    starRingEnd ℂ '' Metric.ball (0 : ℂ) r = Metric.ball (0 : ℂ) r := by
  ext w
  simp only [mem_image, mem_ball, dist_zero_right]
  refine ⟨?_, fun hw => ⟨starRingEnd ℂ w, ?_, starRingEnd_self_apply w⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [Complex.norm_conj] using hz
  · simpa [Complex.norm_conj] using hw

/-- Complex conjugation preserves regular analytic curves. -/
lemma isRegularAnalyticCurve_conj {Γ : Set ℂ}
    (hΓ : Complex.IsRegularAnalyticCurve Γ) :
    Complex.IsRegularAnalyticCurve (starRingEnd ℂ '' Γ) := by
  rintro z₀ ⟨w₀, hw₀, rfl⟩
  obtain ⟨r, V, φ, hr, hVo, hw₀V, hφd, hφ0, hφ'0, hφbij, hVΓ⟩ := hΓ w₀ hw₀
  let φ' : ℂ → ℂ := fun w => starRingEnd ℂ (φ (starRingEnd ℂ w))
  have hφ'd : DifferentiableOn ℂ φ' (Metric.ball (0 : ℂ) r) := by
    rw [← conj_image_ball_zero r]; exact TauCeti.differentiableOn_conj_conj hφd
  have hφ'0' : deriv φ' 0 ≠ 0 := by
    have heq : deriv φ' 0 = starRingEnd ℂ (deriv φ 0) := by
      simpa [φ', Function.comp_def] using congrFun (deriv_conj_conj (f := φ)) 0
    rw [heq]; exact fun h => hφ'0 (by simpa using congrArg (starRingEnd ℂ) h)
  have hbij_ball : BijOn (starRingEnd ℂ) (Metric.ball (0 : ℂ) r) (Metric.ball (0 : ℂ) r) :=
    ⟨fun _ hw => by simpa [mem_ball, dist_zero_right, Complex.norm_conj] using hw,
      (starRingEnd ℂ).injective.injOn,
      fun w hw => ⟨starRingEnd ℂ w,
        by simpa [mem_ball, dist_zero_right, Complex.norm_conj] using hw,
        starRingEnd_self_apply w⟩⟩
  refine ⟨r, starRingEnd ℂ '' V, φ', hr,
    Complex.conjCLE.toHomeomorph.isOpen_image.mpr hVo, ⟨w₀, hw₀V, rfl⟩, hφ'd,
    by simp [φ', hφ0], hφ'0',
    (starRingEnd ℂ).injective.injOn.bijOn_image.comp (hφbij.comp hbij_ball), ?_⟩
  ext y; constructor
  · rintro ⟨⟨z, hzV, rfl⟩, ⟨w, hwΓ, hwz⟩⟩
    obtain rfl : z = w := (starRingEnd ℂ).injective hwz.symm
    have hmem : z ∈ V ∩ Γ := ⟨hzV, hwΓ⟩
    rw [hVΓ] at hmem; obtain ⟨u, ⟨huB, huim⟩, rfl⟩ := hmem
    exact ⟨starRingEnd ℂ u, ⟨by simpa [mem_ball, dist_zero_right, Complex.norm_conj] using huB,
      by simpa [Set.mem_ofPred_eq] using huim⟩, by simp [φ']⟩
  · rintro ⟨u, ⟨huB, huim⟩, rfl⟩
    have hmem : φ (starRingEnd ℂ u) ∈ V ∩ Γ := hVΓ ▸ ⟨starRingEnd ℂ u,
      ⟨by simpa [mem_ball, dist_zero_right, Complex.norm_conj] using huB,
        by simpa [Set.mem_ofPred_eq] using huim⟩, rfl⟩
    exact ⟨⟨_, hmem.1, rfl⟩, ⟨_, hmem.2, rfl⟩⟩

/-- Every Jordan domain with a regular analytic boundary admits at each boundary point a local
biholomorphic chart mapping the upper half-disc onto the domain, the real diameter onto the
boundary, and the lower half-disc outside the closure of the domain. -/
lemma exists_halfPlane_chart_of_isJordanDomain {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    {p : ℂ} (hp : p ∈ frontier Ω) :
    ∃ (r : ℝ) (W : Set ℂ) (φ : ℂ → ℂ),
      0 < r ∧ IsOpen W ∧ p ∈ W ∧
      DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r) ∧
      φ 0 = p ∧ deriv φ 0 ≠ 0 ∧
      BijOn φ (Metric.ball (0 : ℂ) r) W ∧
      W ∩ Ω = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}) ∧
      W ∩ frontier Ω = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}) ∧
      W ∩ (closure Ω)ᶜ = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0}) := by
  obtain ⟨r, W, φ₀, hr, hWo, hpW, hφd, hφ0, hφ'0, hφbij, hWfr⟩ := hΩ_an p hp
  let Bpos : Set ℂ := Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}
  let Bneg : Set ℂ := Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0}
  let Bzero : Set ℂ := Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}
  have hdisj_of : ∀ {S : Set ℂ}, S ⊆ Metric.ball (0 : ℂ) r →
      (∀ w ∈ S, w.im ≠ 0) → Disjoint (φ₀ '' S) (frontier Ω) := by
    intro S hSB hSne; refine disjoint_left.mpr ?_; rintro _ ⟨w, hwS, rfl⟩ hfr
    have hmem : φ₀ w ∈ W ∩ frontier Ω := ⟨hφbij.mapsTo (hSB hwS), hfr⟩
    rw [hWfr] at hmem; obtain ⟨u, ⟨huB, huim⟩, hu_eq⟩ := hmem
    change u.im = 0 at huim
    exact hSne w hwS (hφbij.injOn huB (hSB hwS) hu_eq ▸ huim)
  have hside : ∀ {P : ℂ → Prop}, Convex ℝ {w : ℂ | P w} → (∀ w, P w → w.im ≠ 0) →
      φ₀ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | P w}) ⊆ Ω ∨
        φ₀ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | P w}) ⊆ (closure Ω)ᶜ := by
    intro P hPconv hPne
    have h := (((convex_ball (0 : ℂ) r).inter hPconv).isPreconnected.image φ₀
      (hφd.continuousOn.mono inter_subset_left)).subset_interior_or_subset_compl_closure
        (hdisj_of inter_subset_left fun w hw => hPne w hw.2)
    rwa [hΩ.isOpen.interior_eq] at h
  have hside_pos := hside ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm) fun _ h => ne_of_gt h
  have hside_neg := hside ((convex_Iio (0 : ℝ)).linear_preimage Complex.imLm) fun _ h => ne_of_lt h
  have hcov : ∀ {φ : ℂ → ℂ}, BijOn φ (Metric.ball (0 : ℂ) r) W →
      W = φ '' Bpos ∪ φ '' Bzero ∪ φ '' Bneg := by
    intro φ hφb; ext z; constructor
    · intro hzW; obtain ⟨w, hwB, rfl⟩ := hφb.surjOn hzW
      rcases lt_trichotomy w.im 0 with hw | hw | hw
      · exact Or.inr ⟨w, ⟨hwB, hw⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨w, ⟨hwB, hw⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨w, ⟨hwB, hw⟩, rfl⟩)
    · rintro ((⟨w, ⟨hwB, _⟩, rfl⟩ | ⟨w, ⟨hwB, _⟩, rfl⟩) | ⟨w, ⟨hwB, _⟩, rfl⟩) <;>
        exact hφb.mapsTo hwB
  have hW_cov := hcov hφbij
  have hnot_both_out : ¬ (φ₀ '' Bpos ⊆ (closure Ω)ᶜ ∧ φ₀ '' Bneg ⊆ (closure Ω)ᶜ) := by
    rintro ⟨hp1, hp2⟩; obtain ⟨z, hzW, hzΩ⟩ := mem_closure_iff.mp hp.1 W hWo hpW
    rw [hW_cov] at hzW
    rcases hzW with (h | h) | h
    · exact hp1 h (subset_closure hzΩ)
    · exact absurd (hWfr.ge h).2 (by rw [hΩ.isOpen.frontier_eq]; exact fun h' => h'.2 hzΩ)
    · exact hp2 h (subset_closure hzΩ)
  have hnot_both_in : ¬ (φ₀ '' Bpos ⊆ Ω ∧ φ₀ '' Bneg ⊆ Ω) := by
    rintro ⟨hp1, hp2⟩
    have hΩ_eq := hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
      hΩ.isOpen hΩ.isBounded
    have hfill : W ⊆ TauCeti.filledHull (frontier Ω) := fun z hzW => by
      rw [hW_cov] at hzW
      rcases hzW with (h | h) | h
      · exact (hΩ_eq ▸ hp1 h).1
      · exact TauCeti.subset_filledHull (hWfr.ge h).2
      · exact (hΩ_eq ▸ hp2 h).1
    exact (hΩ.isJordanCurve_frontier.disjoint_of_isOpen_of_subset_filledHull hWo hfill)
      |>.notMem_of_mem_left hpW hp
  have heq_parts :
      ∀ {φ : ℂ → ℂ}, BijOn φ (Metric.ball (0 : ℂ) r) W → W ∩ frontier Ω = φ '' Bzero →
        φ '' Bpos ⊆ Ω → φ '' Bneg ⊆ (closure Ω)ᶜ →
        W ∩ Ω = φ '' Bpos ∧ W ∩ (closure Ω)ᶜ = φ '' Bneg := by
    intro φ hφb hfr hpos hneg; have hWcov' := hcov hφb
    refine ⟨subset_antisymm ?_ ?_, subset_antisymm ?_ ?_⟩
    · rintro z ⟨hzW, hzΩ⟩; rw [hWcov'] at hzW; rcases hzW with (h | h) | h
      · exact h
      · exact absurd (hfr.ge h).2 (by rw [hΩ.isOpen.frontier_eq]; exact fun h' => h'.2 hzΩ)
      · exact absurd (subset_closure hzΩ) (hneg h)
    · rintro _ ⟨w, hw, rfl⟩; exact ⟨hφb.mapsTo hw.1, hpos ⟨w, hw, rfl⟩⟩
    · rintro z ⟨hzW, hzc⟩; rw [hWcov'] at hzW; rcases hzW with (h | h) | h
      · exact absurd (subset_closure (hpos h)) hzc
      · exact absurd (frontier_subset_closure (hfr.ge h).2) hzc
      · exact h
    · rintro _ ⟨w, hw, rfl⟩; exact ⟨hφb.mapsTo hw.1, hneg ⟨w, hw, rfl⟩⟩
  rcases hside_pos with hpos | hpos <;> rcases hside_neg with hneg | hneg
  · exact absurd ⟨hpos, hneg⟩ hnot_both_in
  · obtain ⟨h1, h2⟩ := heq_parts hφbij hWfr hpos hneg
    exact ⟨r, W, φ₀, hr, hWo, hpW, hφd, hφ0, hφ'0, hφbij, h1, hWfr, h2⟩
  · let φ : ℂ → ℂ := fun w => φ₀ (-w)
    have hBall_neg :
        BijOn (Neg.neg : ℂ → ℂ) (Metric.ball (0 : ℂ) r) (Metric.ball (0 : ℂ) r) :=
      ⟨fun w hw => by simpa [mem_ball, dist_zero_right] using hw, neg_injective.injOn,
        fun w hw => ⟨-w, by simpa [mem_ball, dist_zero_right] using hw, neg_neg w⟩⟩
    have hφ_bij : BijOn φ (Metric.ball (0 : ℂ) r) W := hφbij.comp hBall_neg
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r) :=
      hφd.comp differentiable_neg.differentiableOn hBall_neg.mapsTo
    have hφ_deriv : deriv φ 0 ≠ 0 := by
      have h0 : HasDerivAt φ₀ (deriv φ₀ 0) (-0) := by
        rw [neg_zero]
        exact (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
      have h1 := h0.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
      change deriv (φ₀ ∘ Neg.neg) 0 ≠ 0; rw [h1.deriv]; exact mul_ne_zero hφ'0 (by norm_num)
    have hneg_img : ∀ P : ℂ → Prop, φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | P w}) =
        φ₀ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | P (-w)}) := fun P => by
      ext z; constructor <;> rintro ⟨w, ⟨hwB, hwP⟩, rfl⟩
      · exact ⟨-w, ⟨by simpa [mem_ball, dist_zero_right] using hwB, by simpa using hwP⟩, rfl⟩
      · exact ⟨-w, ⟨by simpa [mem_ball, dist_zero_right] using hwB, by simpa using hwP⟩,
          by simp [φ]⟩
    have hBpos_eq : φ '' Bpos = φ₀ '' Bneg := by
      simpa [Bpos, Bneg, neg_im] using hneg_img (0 < ·.im)
    have hBneg_eq : φ '' Bneg = φ₀ '' Bpos := by
      simpa [Bpos, Bneg, neg_im] using hneg_img (·.im < 0)
    have hBzero_eq : φ '' Bzero = φ₀ '' Bzero := by
      simpa [Bzero, neg_im, neg_eq_zero] using hneg_img (·.im = 0)
    have hfr' : W ∩ frontier Ω = φ '' Bzero := by rw [hBzero_eq, hWfr]
    obtain ⟨h1, h2⟩ := heq_parts hφ_bij hfr' (hBpos_eq ▸ hneg) (hBneg_eq ▸ hpos)
    exact ⟨r, W, φ, hr, hWo, hpW, hφ_diff, by simp [φ, hφ0], hφ_deriv, hφ_bij, h1, hfr', h2⟩
  · exact absurd ⟨hpos, hneg⟩ hnot_both_out

/-- Shrinking the radius of a half-plane chart preserves all chart properties. -/
lemma shrink_halfPlane_chart {Ω : Set ℂ} {p : ℂ} {r s : ℝ} {W : Set ℂ} {φ : ℂ → ℂ}
    (hs0 : 0 < s) (hsr : s ≤ r) (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r))
    (hφ0 : φ 0 = p) (hφbij : BijOn φ (Metric.ball (0 : ℂ) r) W)
    (hWΩ : W ∩ Ω = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}))
    (hWfr : W ∩ frontier Ω = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}))
    (hWext : W ∩ (closure Ω)ᶜ = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im < 0})) :
    let W' := φ '' Metric.ball (0 : ℂ) s
    IsOpen W' ∧ p ∈ W' ∧ W' ⊆ W ∧ DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) s) ∧
      BijOn φ (Metric.ball (0 : ℂ) s) W' ∧
      W' ∩ Ω = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) ∧
      W' ∩ frontier Ω = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | w.im = 0}) ∧
      W' ∩ (closure Ω)ᶜ = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | w.im < 0}) := by
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ)) hsr
  have hd := hφd.mono hsub; have hinj := hφbij.injOn.mono hsub
  have hpull : ∀ {S : Set ℂ} {P : ℂ → Prop},
      W ∩ S = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | P w}) →
      (φ '' Metric.ball (0 : ℂ) s) ∩ S = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | P w}) := by
    intro S P hWS; ext z; constructor
    · rintro ⟨⟨w, hwB, rfl⟩, hzS⟩
      have hmem : φ w ∈ W ∩ S := ⟨hφbij.mapsTo (hsub hwB), hzS⟩
      rw [hWS] at hmem; obtain ⟨u, ⟨huB, huP⟩, hu_eq⟩ := hmem
      exact ⟨w, ⟨hwB, hφbij.injOn huB (hsub hwB) hu_eq ▸ huP⟩, rfl⟩
    · rintro ⟨w, ⟨hwB, hwP⟩, rfl⟩; exact ⟨⟨w, hwB, rfl⟩, (hWS.ge ⟨w, ⟨hsub hwB, hwP⟩, rfl⟩).2⟩
  exact ⟨TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hd hinj,
    ⟨0, Metric.mem_ball_self hs0, hφ0⟩, (image_mono hsub).trans hφbij.image_eq.subset,
    hd, hinj.bijOn_image, hpull hWΩ, hpull hWfr, hpull hWext⟩

/-! ### Finiteness of `∂Ω ∩ ∂Ω*` -/

/-- Inverse-chart characterization of a regular analytic curve. -/
lemma toOpenPartialHomeomorph_frontier_iff {Γ V : Set ℂ} {φ : ℂ → ℂ} {r : ℝ}
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r))
    (hφbij : BijOn φ (Metric.ball (0 : ℂ) r) V)
    (hVfr : V ∩ Γ = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0})) :
    let e := hφd.toOpenPartialHomeomorph Metric.isOpen_ball hφbij.injOn
    ∀ z ∈ V, z ∈ Γ ↔ (e.symm z).im = 0 := by
  intro e z hzV
  have he_src : e.source = Metric.ball (0 : ℂ) r :=
    DifferentiableOn.toOpenPartialHomeomorph_source hφd Metric.isOpen_ball hφbij.injOn
  have he_tgt : e.target = V := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφbij.image_eq]
  have he_app : ∀ w, e w = φ w :=
    DifferentiableOn.toOpenPartialHomeomorph_apply hφd Metric.isOpen_ball hφbij.injOn
  have hmem : e.symm z ∈ Metric.ball (0 : ℂ) r := he_src ▸ e.map_target (he_tgt ▸ hzV)
  have heq : φ (e.symm z) = z := by simpa [he_app] using e.right_inv (he_tgt ▸ hzV)
  constructor
  · intro hzΓ; have h1 : z ∈ V ∩ Γ := ⟨hzV, hzΓ⟩
    rw [hVfr] at h1; obtain ⟨w, ⟨hwB, hwim⟩, hw_eq⟩ := h1
    exact (hφbij.injOn hmem hwB (heq.trans hw_eq.symm)) ▸ hwim
  · intro him; exact (hVfr.ge ⟨e.symm z, ⟨hmem, him⟩, heq⟩).2

/-- If `z₀ ∈ frontier Ω ∩ frontier (conj '' Ω)` is a cluster point of
`(frontier Ω ∩ frontier (conj '' Ω)) \ {z₀}`, then `frontier Ω` and `frontier (conj '' Ω)`
coincide in some open ball around `z₀`. -/
private lemma exists_ball_inter_frontier_eq_of_clusterPt {Ω : Set ℂ}
    (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    (hΩc_an : Complex.IsRegularAnalyticCurve (frontier (starRingEnd ℂ '' Ω)))
    {z₀ : ℂ} (hz₀₁ : z₀ ∈ frontier Ω) (hz₀₂ : z₀ ∈ frontier (starRingEnd ℂ '' Ω))
    (hcl : ClusterPt z₀ (𝓟 ((frontier Ω ∩ frontier (starRingEnd ℂ '' Ω)) \ {z₀}))) :
    ∃ ε > 0, Metric.ball z₀ ε ∩ frontier Ω =
      Metric.ball z₀ ε ∩ frontier (starRingEnd ℂ '' Ω) := by
  obtain ⟨r₁, V₁, φ₁, hr₁, hV₁o, hz₀V₁, hφ₁d, hφ₁0, _, hφ₁bij, hV₁fr⟩ := hΩ_an z₀ hz₀₁
  obtain ⟨r₂, V₂, φ₂, hr₂, hV₂o, hz₀V₂, hφ₂d, hφ₂0, _, hφ₂bij, hV₂fr⟩ := hΩc_an z₀ hz₀₂
  let e₁ := hφ₁d.toOpenPartialHomeomorph Metric.isOpen_ball hφ₁bij.injOn
  let e₂ := hφ₂d.toOpenPartialHomeomorph Metric.isOpen_ball hφ₂bij.injOn
  have he₂_src : e₂.source = Metric.ball (0 : ℂ) r₂ :=
    DifferentiableOn.toOpenPartialHomeomorph_source hφ₂d Metric.isOpen_ball hφ₂bij.injOn
  have he₁_tgt : e₁.target = V₁ := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφ₁bij.image_eq]
  have he₂_tgt : e₂.target = V₂ := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφ₂bij.image_eq]
  have he₂_app : ∀ w, e₂ w = φ₂ w :=
    DifferentiableOn.toOpenPartialHomeomorph_apply hφ₂d Metric.isOpen_ball hφ₂bij.injOn
  have he₂_0 : e₂.symm z₀ = 0 := by
    have h0 := e₂.left_inv (he₂_src ▸ Metric.mem_ball_self hr₂); rwa [he₂_app 0, hφ₂0] at h0
  have he₁_fr := toOpenPartialHomeomorph_frontier_iff hφ₁d hφ₁bij hV₁fr
  have he₂_fr := toOpenPartialHomeomorph_frontier_iff hφ₂d hφ₂bij hV₂fr
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp hV₁o z₀ hz₀V₁
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.continuousAt_iff.mp
    (hφ₂d.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))).continuousAt
    ρ₁ hρ₁
  let δ := min r₂ δ₀; have hδ : 0 < δ := lt_min hr₂ hδ₀
  have hφ₂_maps_V₁ : MapsTo φ₂ (Metric.ball (0 : ℂ) δ) V₁ := fun w hw => hρ₁_sub (by
    rw [Metric.mem_ball, ← hφ₂0]
    exact hδ₀_sub (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)))
  let h : ℂ → ℂ := fun w => e₁.symm (φ₂ w)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) δ) := by
    have he₁s_diff : DifferentiableOn ℂ e₁.symm V₁ := by
      simpa only [e₁, DifferentiableOn.toOpenPartialHomeomorph_coe_symm, hφ₁bij.image_eq] using
        hφ₁d.differentiableOn_toOpenPartialHomeomorph_symm Metric.isOpen_ball hφ₁bij.injOn
    exact he₁s_diff.comp (hφ₂d.mono (Metric.ball_subset_ball (min_le_left _ _))) hφ₂_maps_V₁
  let g : ℂ → ℂ := fun w => h w - starRingEnd ℂ (h (starRingEnd ℂ w))
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) δ) :=
    (hh_diff.sub (by
      rw [← conj_image_ball_zero δ]; exact TauCeti.differentiableOn_conj_conj hh_diff)
    ).analyticOnNhd Metric.isOpen_ball
  have hg_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨U₀, hU₀_open, h0U₀, hU₀_sub⟩ := mem_nhdsWithin.mp hU
    obtain ⟨ε₁, hε₁, hball_ε₁⟩ := Metric.isOpen_iff.mp hU₀_open 0 h0U₀
    have he₂_cont : ContinuousAt e₂.symm z₀ :=
      e₂.continuousOn_symm.continuousAt (he₂_tgt ▸ hV₂o.mem_nhds hz₀V₂)
    have hnhds : V₂ ∩ e₂.symm ⁻¹' Metric.ball (0 : ℂ) (min ε₁ δ) ∈ 𝓝 z₀ :=
      Filter.inter_mem (hV₂o.mem_nhds hz₀V₂)
        (he₂_cont.preimage_mem_nhds (by rw [he₂_0]; exact Metric.ball_mem_nhds 0 (lt_min hε₁ hδ)))
    rw [clusterPt_principal_iff] at hcl
    obtain ⟨z, ⟨hzV₂, hw_ball⟩, hzS⟩ := hcl _ hnhds
    have heq2 : φ₂ (e₂.symm z) = z := by simpa [he₂_app] using e₂.right_inv (he₂_tgt ▸ hzV₂)
    have hw_ne0 : e₂.symm z ≠ 0 := fun hw0 => hzS.2 (by
      have := congrArg φ₂ hw0; rwa [heq2, hφ₂0] at this)
    have hw_conj : starRingEnd ℂ (e₂.symm z) = e₂.symm z :=
      Complex.conj_eq_iff_im.mpr ((he₂_fr z hzV₂).mp hzS.1.2)
    have hzV₁ : z ∈ V₁ := heq2 ▸ hφ₂_maps_V₁ (Metric.ball_subset_ball (min_le_right _ _) hw_ball)
    have hhw_conj : starRingEnd ℂ (h (e₂.symm z)) = h (e₂.symm z) :=
      Complex.conj_eq_iff_im.mpr (by dsimp [h]; rw [heq2]; exact (he₁_fr z hzV₁).mp hzS.1.1)
    exact ⟨e₂.symm z, hU₀_sub ⟨hball_ε₁ (Metric.ball_subset_ball (min_le_left _ _) hw_ball),
      hw_ne0⟩, by simp [g, hw_conj, hhw_conj]⟩
  have hg_zero : EqOn g 0 (Metric.ball (0 : ℂ) δ) :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected
      (Metric.mem_ball_self hδ) hg_freq
  have hh_inj : InjOn h (Metric.ball (0 : ℂ) δ) := fun w₁ hw₁ w₂ hw₂ hhw => by
    have hφ₁_eq : e₁ (h w₁) = e₁ (h w₂) := congrArg e₁ hhw; dsimp [h] at hφ₁_eq
    rw [e₁.right_inv (he₁_tgt ▸ hφ₂_maps_V₁ hw₁),
      e₁.right_inv (he₁_tgt ▸ hφ₂_maps_V₁ hw₂)] at hφ₁_eq
    exact hφ₂bij.injOn (Metric.ball_subset_ball (min_le_left _ _) hw₁)
      (Metric.ball_subset_ball (min_le_left _ _) hw₂) hφ₁_eq
  have hh_im_iff : ∀ w ∈ Metric.ball (0 : ℂ) δ, (h w).im = 0 ↔ w.im = 0 := fun w hw => by
    have hgw : h w = starRingEnd ℂ (h (starRingEnd ℂ w)) := sub_eq_zero.mp (hg_zero hw)
    have hw_conj : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) δ := by
      simpa [mem_ball, dist_zero_right, Complex.norm_conj] using hw
    constructor
    · intro him
      have h2 : h (starRingEnd ℂ w) = h w := by
        calc h (starRingEnd ℂ w) = starRingEnd ℂ (starRingEnd ℂ (h (starRingEnd ℂ w))) :=
              (starRingEnd_self_apply _).symm
          _ = starRingEnd ℂ (h w) := by rw [← hgw]
          _ = h w := Complex.conj_eq_iff_im.mpr him
      exact Complex.conj_eq_iff_im.mp (hh_inj hw_conj hw h2)
    · intro him; rw [Complex.conj_eq_iff_im.mpr him] at hgw
      exact Complex.conj_eq_iff_im.mp hgw.symm
  have hW_open : IsOpen (φ₂ '' Metric.ball (0 : ℂ) δ) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      (hφ₂d.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (hφ₂bij.injOn.mono (Metric.ball_subset_ball (min_le_left _ _)))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hW_open z₀ ⟨0, Metric.mem_ball_self hδ, hφ₂0⟩
  have he₂_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ, e₂.symm (φ₂ w) = w := fun w hw => by
    simpa only [he₂_app] using e₂.left_inv (he₂_src ▸ Metric.ball_subset_ball (min_le_left _ _) hw)
  refine ⟨ε, hε, ?_⟩
  ext z; refine ⟨fun ⟨hzB, hzfr⟩ => ⟨hzB, ?_⟩, fun ⟨hzB, hzfr⟩ => ⟨hzB, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := hε_sub hzB
    rw [he₂_fr _ (hφ₂bij.mapsTo (Metric.ball_subset_ball (min_le_left _ _) hw)),
      he₂_inv w hw, ← hh_im_iff w hw]
    exact (he₁_fr _ (hφ₂_maps_V₁ hw)).mp hzfr
  · obtain ⟨w, hw, rfl⟩ := hε_sub hzB
    rw [he₁_fr _ (hφ₂_maps_V₁ hw)]; change (h w).im = 0
    rw [hh_im_iff w hw, ← he₂_inv w hw]
    exact (he₂_fr _ (hφ₂bij.mapsTo (Metric.ball_subset_ball (min_le_left _ _) hw))).mp hzfr

/-- **Theorem 1 (Finiteness of boundary intersection)**: If `Ω` is an analytic Jordan domain with
`Ω ≠ conj '' Ω`, then `frontier Ω ∩ frontier (conj '' Ω)` is finite. -/
theorem finite_frontier_inter_conj_of_ne {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    (hne : Ω ≠ starRingEnd ℂ '' Ω) :
    (frontier Ω ∩ frontier (starRingEnd ℂ '' Ω)).Finite := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  have hΩc : TauCeti.IsJordanDomain Ωc := Complex.isJordanDomain_conj hΩ
  have hfr_c : frontier Ωc = starRingEnd ℂ '' frontier Ω := by
    convert (Complex.conjCLE.toHomeomorph.image_frontier Ω).symm using 2 <;> rfl
  have hΩc_an : Complex.IsRegularAnalyticCurve (frontier Ωc) := by
    rw [hfr_c]; exact isRegularAnalyticCurve_conj hΩ_an
  have hfr_ne : frontier Ω ≠ frontier Ωc := fun heq => hne (by
    have h1 := hΩ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
      hΩ.isOpen hΩ.isBounded
    have h2 := hΩc.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
      hΩc.isOpen hΩc.isBounded
    change Ω = Ωc; rw [h1, h2, heq])
  let W₀ : Set ℂ := {z ∈ frontier Ω | ∃ ε > 0, Metric.ball z ε ∩ frontier Ω =
    Metric.ball z ε ∩ frontier Ωc}
  have hW₀_sub : W₀ ⊆ frontier Ω ∩ frontier Ωc := fun z ⟨hz₁, ε, hε, hEq⟩ =>
    ⟨hz₁, (hEq.subset ⟨Metric.mem_ball_self hε, hz₁⟩).2⟩
  have hW₀_open : IsOpen ((Subtype.val : frontier Ω → ℂ) ⁻¹' W₀) := by
    rw [isOpen_iff_forall_mem_open]; rintro ⟨z, hzfr⟩ ⟨_, ε, hε, hEq⟩
    refine ⟨(Subtype.val : frontier Ω → ℂ) ⁻¹' Metric.ball z ε, ?_,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε⟩
    rintro ⟨y, hyfr⟩ hyB
    refine ⟨hyfr, ε - dist y z, sub_pos.mpr (Metric.mem_ball.mp hyB), ?_⟩
    have hsub := Metric.ball_subset_ball' (x := y) (y := z)
      (by linarith : ε - dist y z + dist y z ≤ ε)
    ext w
    exact ⟨fun ⟨hwB, hw⟩ => ⟨hwB, (hEq.subset ⟨hsub hwB, hw⟩).2⟩,
      fun ⟨hwB, hw⟩ => ⟨hwB, (hEq.symm.subset ⟨hsub hwB, hw⟩).2⟩⟩
  have hW₀_closed : IsClosed ((Subtype.val : frontier Ω → ℂ) ⁻¹' W₀) := by
    rw [← closure_subset_iff_isClosed]; rintro ⟨z₀, hz₀⟩ hz₀_cl
    by_cases hz₀W₀ : z₀ ∈ W₀; · exact hz₀W₀
    have hz₀_cl_W₀ : z₀ ∈ closure W₀ :=
      Continuous.closure_preimage_subset continuous_subtype_val W₀ hz₀_cl
    have hz₀Ωc : z₀ ∈ frontier Ωc :=
      isClosed_frontier.closure_subset (closure_mono (hW₀_sub.trans inter_subset_right) hz₀_cl_W₀)
    have hz₀_cl_sdiff : z₀ ∈ closure ((frontier Ω ∩ frontier Ωc) \ {z₀}) :=
      closure_mono (show W₀ ⊆ (frontier Ω ∩ frontier Ωc) \ {z₀} from
        fun z hz => ⟨hW₀_sub hz, fun (h : z = z₀) => hz₀W₀ (h ▸ hz)⟩) hz₀_cl_W₀
    rw [mem_closure_iff_clusterPt] at hz₀_cl_sdiff
    obtain ⟨ε, hε, hEq⟩ :=
      exists_ball_inter_frontier_eq_of_clusterPt hΩ_an hΩc_an hz₀ hz₀Ωc hz₀_cl_sdiff
    exact ⟨hz₀, ε, hε, hEq⟩
  have hW₀_empty : W₀ = ∅ := by
    have hpre : PreconnectedSpace (frontier Ω) :=
      isPreconnected_iff_preconnectedSpace.mp hΩ.isJordanCurve_frontier.isConnected.isPreconnected
    rcases isClopen_iff.mp ⟨hW₀_closed, hW₀_open⟩ with h | h
    · exact eq_empty_iff_forall_notMem.mpr fun z hz => by
        have hz' : (⟨z, hz.1⟩ : frontier Ω) ∈ (Subtype.val ⁻¹' W₀) := hz; rwa [h] at hz'
    · exfalso
      have hfr_sub_W₀ : frontier Ω ⊆ W₀ := fun z hz => by
        have hz' : (⟨z, hz⟩ : frontier Ω) ∈ (univ : Set (frontier Ω)) := trivial
        rwa [← h] at hz'
      have hsub_c : frontier Ω ⊆ frontier Ωc := fun z hz => (hW₀_sub (hfr_sub_W₀ hz)).2
      have hopen_c : IsOpen ((Subtype.val : frontier Ωc → ℂ) ⁻¹' frontier Ω) := by
        rw [isOpen_iff_forall_mem_open]; rintro ⟨z, hzc⟩ (hz : z ∈ frontier Ω)
        obtain ⟨_, ε, hε, hEq⟩ := hfr_sub_W₀ hz
        exact ⟨(Subtype.val : frontier Ωc → ℂ) ⁻¹' Metric.ball z ε,
          fun ⟨y, hyc⟩ hyB => (hEq.symm.subset ⟨hyB, hyc⟩).2,
          Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε⟩
      have hpre_c : PreconnectedSpace (frontier Ωc) :=
        isPreconnected_iff_preconnectedSpace.mp
          hΩc.isJordanCurve_frontier.isConnected.isPreconnected
      rcases isClopen_iff.mp
          ⟨isClosed_frontier.preimage continuous_subtype_val, hopen_c⟩ with hc | hc
      · obtain ⟨w, hw⟩ := hΩ.frontier_nonempty
        have hw' : (⟨w, hsub_c hw⟩ : frontier Ωc) ∈ (Subtype.val ⁻¹' frontier Ω) := hw
        rwa [hc] at hw'
      · apply hfr_ne; refine Subset.antisymm hsub_c fun z hz => ?_
        have hz' : (⟨z, hz⟩ : frontier Ωc) ∈ (univ : Set (frontier Ωc)) := trivial
        rwa [← hc] at hz'
  let S : Set ℂ := frontier Ω ∩ frontier Ωc
  have hS_iso : ∀ z ∈ S, (S \ {z})ᶜ ∈ 𝓝 z := fun z hz => by
    rw [← mem_interior_iff_mem_nhds, interior_compl]; change z ∉ closure (S \ {z}); intro hcl
    rw [mem_closure_iff_clusterPt] at hcl
    obtain ⟨ε, hε, hEq⟩ := exists_ball_inter_frontier_eq_of_clusterPt hΩ_an hΩc_an hz.1 hz.2 hcl
    have hzW₀ : z ∈ W₀ := ⟨hz.1, ε, hε, hEq⟩; rwa [hW₀_empty] at hzW₀
  obtain ⟨F, -, hcov⟩ :=
    (hΩ.isJordanCurve_frontier.isCompact.inter_right isClosed_frontier).elim_nhds_subcover
      (fun z => (S \ {z})ᶜ) hS_iso
  refine Set.Finite.subset F.finite_toSet fun z hz => ?_
  obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp (hcov hz); by_contra hnz
  exact hzw ⟨hz, fun h => hnz (by rw [mem_singleton_iff.mp h]; exact hwF)⟩

/-! ### Finiteness of Real-Slice Components -/

/-- An open bounded connected subset of `ℝ` is an open interval `(sInf C, sSup C)`. -/
private lemma eq_Ioo_sInf_sSup_of_isOpen_isConnected {C : Set ℝ}
    (hCo : IsOpen C) (hCc : IsConnected C) (hCb : IsBounded C) :
    C = Set.Ioo (sInf C) (sSup C) ∧ sInf C < sSup C := by
  have hIoo : C = Set.Ioo (sInf C) (sSup C) := by
    refine Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo y hy
      have h1 : sInf C ≤ y - ε / 2 := csInf_le hCb.bddBelow
        (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      have h2 : y + ε / 2 ≤ sSup C := le_csSup hCb.bddAbove
        (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨x₁, hx₁, hx₁_lt⟩ := (csInf_lt_iff hCb.bddBelow hCc.nonempty).mp hy.1
      obtain ⟨x₂, hx₂, hx₂_lt⟩ := (lt_csSup_iff hCb.bddAbove hCc.nonempty).mp hy.2
      exact hCc.isPreconnected.Icc_subset hx₁ hx₂ ⟨hx₁_lt.le, hx₂_lt.le⟩
  obtain ⟨x, hx⟩ := hCc.nonempty
  have hmem := hIoo ▸ hx
  exact ⟨hIoo, hmem.1.trans hmem.2⟩

/-- **Theorem 2 (Finiteness of real-slice components)**: For an analytic Jordan domain `Ω ⊆ ℂ`, the
real slice `{y : ℝ | (y : ℂ) ∈ Ω}` has finitely many connected components. -/
theorem finite_connectedComponents_inter_real {Ω : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω)) :
    {C : Set ℝ | ∃ x : ℝ, (x : ℂ) ∈ Ω ∧
      C = connectedComponentIn {y : ℝ | (y : ℂ) ∈ Ω} x}.Finite := by
  let RΩ : Set ℝ := {y : ℝ | (y : ℂ) ∈ Ω}
  let 𝒞 : Set (Set ℝ) := {C : Set ℝ | ∃ x : ℝ, (x : ℂ) ∈ Ω ∧ C = connectedComponentIn RΩ x}
  by_cases heq : Ω = starRingEnd ℂ '' Ω
  · have hsymm : MapsTo (starRingEnd ℂ) Ω Ω := fun z hz => heq ▸ mem_image_of_mem _ hz
    have hRconn := Complex.isConnected_inter_real_of_isJordanDomain_conj_symm hΩ hsymm
    refine Set.Subsingleton.finite fun C₁ ⟨x₁, hx₁, hC₁⟩ C₂ ⟨x₂, hx₂, hC₂⟩ => ?_
    have heqR : ∀ {x}, x ∈ RΩ → connectedComponentIn RΩ x = RΩ := fun hx =>
      Subset.antisymm (connectedComponentIn_subset _ _)
        (hRconn.isPreconnected.subset_connectedComponentIn hx subset_rfl)
    rw [hC₁, hC₂, heqR hx₁, heqR hx₂]
  · have hS_fin := finite_frontier_inter_conj_of_ne hΩ hΩ_an heq
    have hRΩ_open : IsOpen RΩ := hΩ.isOpen.preimage Complex.continuous_ofReal
    have hRΩ_bdd : IsBounded RΩ := by
      obtain ⟨M, hM⟩ := hΩ.isBounded.subset_closedBall 0
      exact (isBounded_closedBall (x := (0 : ℝ)) (r := M)).subset fun y hy => by
        simpa [mem_closedBall, dist_zero_right] using hM hy
    have hC_props : ∀ C ∈ 𝒞, C = Set.Ioo (sInf C) (sSup C) ∧ sInf C < sSup C ∧
        ((sInf C : ℝ) : ℂ) ∈ frontier Ω ∩ frontier (starRingEnd ℂ '' Ω) := by
      rintro C ⟨x, hx, rfl⟩
      obtain ⟨hIoo, hlt⟩ := eq_Ioo_sInf_sSup_of_isOpen_isConnected hRΩ_open.connectedComponentIn
        (isConnected_connectedComponentIn_iff.mpr hx)
        (hRΩ_bdd.subset (connectedComponentIn_subset _ _))
      let a := sInf (connectedComponentIn RΩ x)
      have ha_cl : a ∈ closure (connectedComponentIn RΩ x) := by
        rw [hIoo, closure_Ioo hlt.ne]; exact left_mem_Icc.mpr hlt.le
      have ha_not_RΩ : a ∉ RΩ := fun haRΩ =>
        TauCeti.frontier_connectedComponentIn_subset_compl hRΩ_open x
          ⟨ha_cl, by
            rw [hRΩ_open.connectedComponentIn.interior_eq, hIoo]; exact fun h => h.1.ne rfl⟩
          haRΩ
      have hsub_cl : closure RΩ ⊆ Complex.ofReal ⁻¹' closure Ω :=
        closure_minimal (fun _ h => subset_closure h)
          (isClosed_closure.preimage Complex.continuous_ofReal)
      have ha_fr_Ω : (a : ℂ) ∈ frontier Ω := by
        rw [hΩ.isOpen.frontier_eq]
        exact ⟨hsub_cl (closure_mono (connectedComponentIn_subset _ _) ha_cl), ha_not_RΩ⟩
      have hΩc_open : IsOpen (starRingEnd ℂ '' Ω) :=
        Complex.conjCLE.toHomeomorph.isOpen_image.mpr hΩ.isOpen
      have hsub_clc : closure RΩ ⊆ Complex.ofReal ⁻¹' closure (starRingEnd ℂ '' Ω) :=
        closure_minimal (fun y hy => subset_closure ⟨(y : ℂ), hy, Complex.conj_ofReal y⟩)
          (isClosed_closure.preimage Complex.continuous_ofReal)
      have ha_not_Ωc : (a : ℂ) ∉ starRingEnd ℂ '' Ω := by
        rintro ⟨z, hzΩ, hza⟩
        apply ha_not_RΩ
        have : starRingEnd ℂ (a : ℂ) = z := by rw [← hza, starRingEnd_self_apply]
        rw [Complex.conj_ofReal] at this; change (a : ℂ) ∈ Ω; rwa [this]
      exact ⟨hIoo, hlt, ha_fr_Ω, hΩc_open.frontier_eq ▸
        ⟨hsub_clc (closure_mono (connectedComponentIn_subset _ _) ha_cl), ha_not_Ωc⟩⟩
    refine Set.Finite.of_finite_image (f := fun C : Set ℝ => ((sInf C : ℝ) : ℂ))
      (hS_fin.subset (by rintro _ ⟨C, hC, rfl⟩; exact (hC_props C hC).2.2)) ?_
    intro C₁ hC₁ C₂ hC₂ heq_inf
    have ha_eq : sInf C₁ = sInf C₂ := Complex.ofReal_injective heq_inf
    obtain ⟨hIoo₁, hlt₁, _⟩ := hC_props C₁ hC₁
    obtain ⟨hIoo₂, hlt₂, _⟩ := hC_props C₂ hC₂
    let m : ℝ := (sInf C₁ + min (sSup C₁) (sSup C₂)) / 2
    have hm₁ : m ∈ C₁ := by
      rw [hIoo₁]; dsimp only [m]
      exact ⟨by linarith [lt_min hlt₁ (ha_eq ▸ hlt₂)],
        by linarith [lt_min hlt₁ (ha_eq ▸ hlt₂), min_le_left (sSup C₁) (sSup C₂)]⟩
    have hm₂ : m ∈ C₂ := by
      rw [hIoo₂, ← ha_eq]; dsimp only [m]
      exact ⟨by linarith [lt_min hlt₁ (ha_eq ▸ hlt₂)],
        by linarith [lt_min hlt₁ (ha_eq ▸ hlt₂), min_le_right (sSup C₁) (sSup C₂)]⟩
    obtain ⟨x₁, _, hx₁_eq⟩ := hC₁
    obtain ⟨x₂, _, hx₂_eq⟩ := hC₂
    rw [hx₁_eq] at hm₁; rw [hx₂_eq] at hm₂; rw [hx₁_eq, hx₂_eq]
    exact (connectedComponentIn_eq hm₁).trans (connectedComponentIn_eq hm₂).symm

/-! ### Geometric Cutting, Accessibility, and Local Connectedness -/

/-- If `C` lies in the filled hull of a bounded set `K`, then `filledHull C ⊆ filledHull K`. -/
lemma filledHull_subset_filledHull_of_subset {C K : Set ℂ}
    (hCK : C ⊆ TauCeti.filledHull K) (hKb : IsBounded K) :
    TauCeti.filledHull C ⊆ TauCeti.filledHull K := by
  intro z hz
  by_contra hzK
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hsub : (TauCeti.filledHull K)ᶜ ⊆ connectedComponentIn Cᶜ z :=
    (TauCeti.isConnected_compl_filledHull hrank hKb).isPreconnected.subset_connectedComponentIn
      hzK fun w hw hwC => hw (hCK hwC)
  exact NormedSpace.unbounded_univ ℂ ℂ
    (((TauCeti.isBounded_filledHull.mpr hKb).union
      ((TauCeti.mem_filledHull_iff.mp hz).subset hsub)).subset (by simp))

/-- The open upper half-disc `ball 0 s ∩ {0 < im}` is a Jordan domain, and its closure and
frontier have the standard form. -/
lemma isJordanDomain_halfDisc {s : ℝ} (hs : 0 < s) :
    let H : Set ℂ := Metric.ball (0 : ℂ) s ∩ {ζ : ℂ | 0 < ζ.im}
    TauCeti.IsJordanDomain H ∧
      closure H = Metric.closedBall (0 : ℂ) s ∩ {ζ : ℂ | 0 ≤ ζ.im} ∧
      frontier H = (Metric.closedBall (0 : ℂ) s ∩ {ζ : ℂ | ζ.im = 0}) ∪
        (Metric.sphere (0 : ℂ) s ∩ {ζ : ℂ | 0 ≤ ζ.im}) := by
  let H : Set ℂ := Metric.ball (0 : ℂ) s ∩ {ζ : ℂ | 0 < ζ.im}
  have hHo : IsOpen H := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hHne : H.Nonempty := ⟨((s / 2 : ℝ) : ℂ) * I,
    by rw [Metric.mem_ball, dist_zero_right, Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]; linarith,
    by change 0 < (((s / 2 : ℝ) : ℂ) * I).im
       simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
         Complex.I_re, mul_one, mul_zero, add_zero]; linarith⟩
  have hHJ : TauCeti.IsJordanDomain H := TauCeti.isJordanDomain_of_convex
    ((convex_ball (0 : ℂ) s).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)) hHo hHne
    (isBounded_ball.subset inter_subset_left)
  have hHcl : closure H = Metric.closedBall (0 : ℂ) s ∩ {ζ : ℂ | 0 ≤ ζ.im} := by
    refine Subset.antisymm (closure_minimal (fun ζ hζ =>
        ⟨Metric.ball_subset_closedBall hζ.1, le_of_lt (Set.mem_ofPred_eq ▸ hζ.2)⟩)
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))) ?_
    intro ζ ⟨hζB, hζim⟩; rw [Metric.mem_closure_iff]; intro ε hε
    let m : ℂ := ((s / 2 : ℝ) : ℂ) * I
    let t : ℝ := min (1 / 2) (ε / (2 * (‖m - ζ‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : ℂ := (1 - t) • ζ + t • m
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖w‖ ≤ (1 - t) * ‖ζ‖ + t * ‖m‖ := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le])
      have hm_norm : ‖m‖ = s / 2 := by
        simp [m, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Metric.mem_closedBall, dist_zero_right] at hζB; nlinarith
    · simp only [Set.mem_ofPred_eq, w, add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im,
        zero_mul, add_zero, m, I_im, mul_one]; have : 0 ≤ ζ.im := hζim; nlinarith
    · rw [dist_comm, dist_eq_norm]
      have hw : w - ζ = t • (m - ζ) := by simp only [w, Complex.real_smul]; push_cast; ring
      rw [hw, norm_smul, Real.norm_of_nonneg ht0.le]
      have hlt : (ε / (2 * (‖m - ζ‖ + 1))) * ‖m - ζ‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (m - ζ)]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt hlt
  have hHfr : frontier H = (Metric.closedBall (0 : ℂ) s ∩ {ζ : ℂ | ζ.im = 0}) ∪
      (Metric.sphere (0 : ℂ) s ∩ {ζ : ℂ | 0 ≤ ζ.im}) := by
    rw [hHo.frontier_eq, hHcl]; ext ζ
    simp only [H, Set.mem_sdiff, mem_inter_iff, mem_closedBall, mem_ball, mem_sphere, mem_union,
      Set.mem_ofPred_eq, dist_zero_right]
    constructor
    · rintro ⟨⟨hB, him⟩, hnot⟩
      rcases eq_or_lt_of_le hB with hs_eq | hs_lt
      · exact Or.inr ⟨hs_eq, him⟩
      · exact Or.inl ⟨hB, le_antisymm (not_lt.mp fun h => hnot ⟨hs_lt, h⟩) him⟩
    · rintro (⟨hB, him⟩ | ⟨hS, him⟩)
      · exact ⟨⟨hB, him.ge⟩, fun h => him.not_gt h.2⟩
      · exact ⟨⟨hS.le, him⟩, fun h => hS.not_lt h.1⟩
  exact ⟨hHJ, hHcl, hHfr⟩

/-- Cutting a Jordan domain `D` along an injective path joining `u, v ∈ frontier D` whose
interior stays in `D` partitions `D \ range η` into two disjoint Jordan domains `D₁, D₂`. -/
lemma isJordanDomain_sdiff_range_path {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {u v : ℂ} (hu : u ∈ frontier D) (hv : v ∈ frontier D) (η : Path u v)
    (hη_inj : Function.Injective η) (hη_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ D) :
    ∃ D₁ D₂ A B : Set ℂ,
      TauCeti.IsJordanDomain D₁ ∧ TauCeti.IsJordanDomain D₂ ∧ Disjoint D₁ D₂ ∧
      D \ range η = D₁ ∪ D₂ ∧
      frontier D₁ = range η ∪ A ∧ frontier D₂ = range η ∪ B ∧
      A ∪ B = frontier D ∧ A ∩ B = {u, v} ∧
      IsConnected (A \ {u, v}) ∧ IsConnected (B \ {u, v}) := by
  have huv : u ≠ v := fun h => zero_ne_one (hη_inj (η.source.trans (h.trans η.target.symm)))
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hD.isJordanCurve_frontier
  let z : Circle := e ⟨u, hu⟩; let w : Circle := e ⟨v, hv⟩
  have hzw : z ≠ w := fun h => huv (congrArg Subtype.val (e.injective h))
  let g := TauCeti.jordanParam e; have hgc : Continuous g := TauCeti.continuous_jordanParam e
  have hginj : Function.Injective g := TauCeti.jordanParam_injective e
  have hgu : g z = u := TauCeti.jordanParam_apply_apply e hu
  have hgv : g w = v := TauCeti.jordanParam_apply_apply e hv
  let α : Path u v := ((Circle.path z w).map hgc).cast hgu.symm hgv.symm
  let β : Path u v := (((Circle.path w z).symm).map hgc).cast hgu.symm hgv.symm
  have hα_inj : Function.Injective α := fun _ _ hst => Circle.path_injective_of_ne hzw (hginj hst)
  have hβ_inj : Function.Injective β := fun _ _ hst =>
    unitInterval.symm_bijective.injective (Circle.path_injective_of_ne hzw.symm (hginj hst))
  have hα_range : range α = g '' range (Circle.path z w) := by ext x; simp [α]
  have hβ_range : range β = g '' range (Circle.path w z) := by
    ext x; refine ⟨fun ⟨t, ht⟩ => ⟨Circle.path w z (unitInterval.symm t), ⟨_, rfl⟩, ht⟩, ?_⟩
    rintro ⟨y, ⟨t, rfl⟩, rfl⟩; refine ⟨unitInterval.symm t, ?_⟩
    change g (Circle.path w z (unitInterval.symm (unitInterval.symm t))) = g (Circle.path w z t)
    rw [unitInterval.symm_symm]
  have hAB_union : range α ∪ range β = frontier D := by
    rw [hα_range, hβ_range, ← image_union, Circle.range_path_union_range_path hzw, image_univ,
      TauCeti.range_jordanParam]
  have hAB_inter : range α ∩ range β = {u, v} := by
    rw [hα_range, hβ_range, ← image_inter hginj, Circle.range_path_inter_range_path hzw,
      image_pair, hgu, hgv]
  have hdisj_Dfr : ∀ {x : ℂ}, x ∈ D → x ∈ frontier D → False := fun hxD hxfr => by
    rw [hD.isOpen.frontier_eq] at hxfr; exact hxfr.2 hxD
  have hη_inter : ∀ {R : Set ℂ}, R ⊆ frontier D → u ∈ R → v ∈ R → range η ∩ R = {u, v} := by
    intro R hRD huR hvR; refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨t, rfl⟩, hxR⟩
      by_cases ht0 : t = 0; · simp [ht0]
      by_cases ht1 : t = 1; · simp [ht1]
      exact absurd (hRD hxR) (fun h => hdisj_Dfr (hη_int t ht0 ht1) h)
    · rintro x (rfl | rfl); exacts [⟨⟨0, η.source⟩, huR⟩, ⟨⟨1, η.target⟩, hvR⟩]
  have hηα : range η ∩ range α = {u, v} :=
    hη_inter (hAB_union ▸ subset_union_left) ⟨0, α.source⟩ ⟨1, α.target⟩
  have hηβ : range η ∩ range β = {u, v} :=
    hη_inter (hAB_union ▸ subset_union_right) ⟨0, β.source⟩ ⟨1, β.target⟩
  have hC₁ : TauCeti.IsJordanCurve (range η ∪ range α) :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hη_inj hα_inj hηα
  have hC₂ : TauCeti.IsJordanCurve (range η ∪ range β) :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hη_inj hβ_inj hηβ
  let C₁ : Set ℂ := range η ∪ range α; let C₂ : Set ℂ := range η ∪ range β
  let D₁ : Set ℂ := TauCeti.filledHull C₁ \ C₁; let D₂ : Set ℂ := TauCeti.filledHull C₂ \ C₂
  have hD₁ : TauCeti.IsJordanDomain D₁ := hC₁.isJordanDomain_filledHull_sdiff
  have hD₂ : TauCeti.IsJordanDomain D₂ := hC₂.isJordanDomain_filledHull_sdiff
  have hfr₁ : frontier D₁ = C₁ := hC₁.frontier_filledHull_sdiff
  have hfr₂ : frontier D₂ = C₂ := hC₂.frontier_filledHull_sdiff
  have hD_eq := hD.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded
    hD.isOpen hD.isBounded
  have hη_fill : range η ⊆ TauCeti.filledHull (frontier D) := by
    rintro _ ⟨t, rfl⟩
    by_cases ht0 : t = 0; · simpa [ht0] using TauCeti.subset_filledHull hu
    by_cases ht1 : t = 1; · simpa [ht1] using TauCeti.subset_filledHull hv
    exact (hD_eq ▸ hη_int t ht0 ht1).1
  have hC₁_fill : TauCeti.filledHull C₁ ⊆ TauCeti.filledHull (frontier D) :=
    filledHull_subset_filledHull_of_subset
      (union_subset hη_fill ((hAB_union ▸ subset_union_left).trans TauCeti.subset_filledHull))
      hD.isJordanCurve_frontier.isCompact.isBounded
  have hC₂_fill : TauCeti.filledHull C₂ ⊆ TauCeti.filledHull (frontier D) :=
    filledHull_subset_filledHull_of_subset
      (union_subset hη_fill ((hAB_union ▸ subset_union_right).trans TauCeti.subset_filledHull))
      hD.isJordanCurve_frontier.isCompact.isBounded
  have hD₁_sub : D₁ ⊆ D \ range η := fun x hx =>
    ⟨hD_eq ▸ ⟨hC₁_fill hx.1, (hD.isJordanCurve_frontier.disjoint_of_isOpen_of_subset_filledHull
      hD₁.isOpen (sdiff_subset.trans hC₁_fill)).notMem_of_mem_left hx⟩, fun h => hx.2 (Or.inl h)⟩
  have hD₂_sub : D₂ ⊆ D \ range η := fun x hx =>
    ⟨hD_eq ▸ ⟨hC₂_fill hx.1, (hD.isJordanCurve_frontier.disjoint_of_isOpen_of_subset_filledHull
      hD₂.isOpen (sdiff_subset.trans hC₂_fill)).notMem_of_mem_left hx⟩, fun h => hx.2 (Or.inl h)⟩
  have hdisj : Disjoint D₁ D₂ := by
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩; let a₀ : ℂ := α half
    have ha₀_ne_u : a₀ ≠ u := fun h => by
      have := congrArg Subtype.val (hα_inj (h.trans α.source.symm)); norm_num [half] at this
    have ha₀_ne_v : a₀ ≠ v := fun h => by
      have := congrArg Subtype.val (hα_inj (h.trans α.target.symm)); norm_num [half] at this
    have ha₀_not_C₂ : a₀ ∉ C₂ := by
      rintro (h | h)
      · rcases hηα.le ⟨h, ⟨half, rfl⟩⟩ with h1 | h1 <;> [exact ha₀_ne_u h1; exact ha₀_ne_v h1]
      · rcases hAB_inter.le ⟨⟨half, rfl⟩, h⟩ with h1 | h1 <;> [exact ha₀_ne_u h1; exact ha₀_ne_v h1]
    have ha₀_not_clD₂ : a₀ ∉ closure D₂ := by
      rw [closure_eq_self_union_frontier, hfr₂]
      exact fun h => h.elim (fun h2 => hdisj_Dfr (hD₂_sub h2).1 (hAB_union ▸ Or.inl ⟨half, rfl⟩))
        ha₀_not_C₂
    have hD₁_disj_fr₂ : Disjoint D₁ (frontier D₂) := by
      rw [hfr₂]; refine disjoint_left.mpr fun x hx₁ hxC₂ => hxC₂.elim (hD₁_sub hx₁).2
        fun h => hdisj_Dfr (hD₁_sub hx₁).1 (hAB_union ▸ Or.inr h)
    rcases hD₁.isConnected.isPreconnected.subset_interior_or_subset_compl_closure hD₁_disj_fr₂ with
      hsub | hsub
    · exact absurd (closure_mono (hsub.trans interior_subset)
        (frontier_subset_closure (hfr₁ ▸ Or.inr ⟨half, rfl⟩))) ha₀_not_clD₂
    · exact disjoint_left.mpr fun x hx₁ hx₂ => hsub hx₁ (subset_closure hx₂)
  have hcov : D \ range η = D₁ ∪ D₂ := by
    refine Subset.antisymm (fun x ⟨hxD, hxη⟩ => ?_) (union_subset hD₁_sub hD₂_sub)
    by_contra hx12; rw [mem_union, not_or] at hx12
    have hx_not_C₁ : x ∉ C₁ := fun h => h.elim hxη fun h' => hdisj_Dfr hxD (hAB_union ▸ Or.inl h')
    have hx_not_C₂ : x ∉ C₂ := fun h => h.elim hxη fun h' => hdisj_Dfr hxD (hAB_union ▸ Or.inr h')
    obtain ⟨y, hy⟩ :=
      TauCeti.nonempty_compl_filledHull hD.isJordanCurve_frontier.isCompact.isBounded
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have hcomp1 : y ∈ connectedComponentIn C₁ᶜ x := by
      rw [← TauCeti.compl_filledHull_eq_connectedComponentIn hrank hC₁.isCompact.isBounded
        fun h => hx12.1 ⟨h, hx_not_C₁⟩]
      exact fun h => hy (hC₁_fill h)
    have hcomp2 : y ∈ connectedComponentIn C₂ᶜ x := by
      rw [← TauCeti.compl_filledHull_eq_connectedComponentIn hrank hC₂.isCompact.isBounded
        fun h => hx12.2 ⟨h, hx_not_C₂⟩]
      exact fun h => hy (hC₂_fill h)
    have hC₁₂_inter : C₁ ∩ C₂ = range η := by
      refine Subset.antisymm ?_ (fun _ h => ⟨Or.inl h, Or.inl h⟩)
      rintro q ⟨hq1, hq2⟩; rcases hq1 with h | h; · exact h
      rcases hq2 with h' | h'; · exact h'
      rcases hAB_inter.le ⟨h, h'⟩ with rfl | rfl <;> [exact ⟨0, η.source⟩; exact ⟨1, η.target⟩]
    have hjan := TauCeti.janiszewski hC₁.isClosed hC₂.isClosed hC₁.isCompact.isBounded
      hC₂.isCompact.isBounded
      (by rw [hC₁₂_inter]; exact (isConnected_range η.continuous).isPreconnected) hcomp1 hcomp2
    have hsub_fr : (C₁ ∪ C₂)ᶜ ⊆ (frontier D)ᶜ := compl_subset_compl.mpr fun q hq => by
      rw [← hAB_union] at hq
      exact hq.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h))
    exact hy ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn
      (connectedComponentIn_mono x hsub_fr hjan)).mpr (hD_eq ▸ hxD).1)
  have hpath_sdiff : ∀ {p q : Circle} (hpq : p ≠ q),
      g '' range (Circle.path p q) \ {g p, g q} = g '' (Circle.path p q '' Ioo 0 1) := by
    intro p q hpq; rw [← image_pair, ← Set.image_sdiff hginj]; congr 1; ext c
    simp only [Set.mem_sdiff, mem_range, mem_image, mem_Ioo, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, hne⟩
      refine ⟨t, ⟨lt_of_le_of_ne t.2.1 (fun h => hne (Or.inl (by
        rw [← h, (Circle.path p q).source]))),
        lt_of_le_of_ne t.2.2 (fun h => hne (Or.inr (by
        rw [h, (Circle.path p q).target])))⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; refine ⟨⟨t, rfl⟩, ?_⟩; rintro (h | h)
      · exact ht0.ne' (Circle.path_injective_of_ne hpq (h.trans (Circle.path p q).source.symm))
      · exact ht1.ne (Circle.path_injective_of_ne hpq (h.trans (Circle.path p q).target.symm))
  refine ⟨D₁, D₂, range α, range β, hD₁, hD₂, hdisj, hcov, hfr₁, hfr₂, hAB_union, hAB_inter,
    ?_, ?_⟩
  · rw [hα_range, ← hgu, ← hgv, hpath_sdiff hzw]
    exact (Circle.isPathConnected_path_image_Ioo z w).isConnected.image g hgc.continuousOn
  · rw [hβ_range, pair_comm u v, ← hgv, ← hgu, hpath_sdiff hzw.symm]
    exact (Circle.isPathConnected_path_image_Ioo w z).isConnected.image g hgc.continuousOn

/-- Every distinct pair of boundary points on a Jordan domain is joined by an injective path
whose interior lies strictly inside the domain. -/
lemma exists_injective_path_of_frontier_pair {E : Set ℂ}
    (hE : TauCeti.IsJordanDomain E) {u v : ℂ} (hu : u ∈ frontier E) (hv : v ∈ frontier E)
    (huv : u ≠ v) :
    ∃ σ : Path u v, Function.Injective σ ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → σ t ∈ E := by
  obtain ⟨g, hgc, _, hgbij, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier
      hE.isOpen hE.isConnected hE.isBounded hE.isJordanCurve_frontier
  let z₁ : Metric.closedBall (0 : ℂ) 1 := e.symm ⟨u, frontier_subset_closure hu⟩
  let z₂ : Metric.closedBall (0 : ℂ) 1 := e.symm ⟨v, frontier_subset_closure hv⟩
  have hgz₁ : g z₁ = u := (he z₁).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hgz₂ : g z₂ = v := (he z₂).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hz12 : (z₁ : ℂ) ≠ z₂ := fun h => huv (by rw [← hgz₁, ← hgz₂, h])
  have hz1_le : ‖(z₁ : ℂ)‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp z₁.2
  have hz2_le : ‖(z₂ : ℂ)‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp z₂.2
  let seg : unitInterval → ℂ := fun t => (1 - (t : ℝ)) • (z₁ : ℂ) + (t : ℝ) • (z₂ : ℂ)
  have hseg_closed : ∀ t : unitInterval, seg t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
      Real.norm_of_nonneg t.2.1]
    have hle : (1 - (t : ℝ)) * ‖(z₁ : ℂ)‖ + (t : ℝ) * ‖(z₂ : ℂ)‖ ≤ (1 - t) * 1 + t * 1 := by
      gcongr; exacts [sub_nonneg.mpr t.2.2, t.2.1]
    linarith
  have hseg_ball : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → seg t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht0 ht1 => by
      have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
      have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq]
      have hsq1 : Complex.normSq (z₁ : ℂ) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z₁ : ℂ)]
      have hsq2 : Complex.normSq (z₂ : ℂ) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z₂ : ℂ)]
      have hsqd : 0 < Complex.normSq ((z₁ : ℂ) - z₂) :=
        Complex.normSq_pos.mpr (sub_ne_zero.mpr hz12)
      have hid : Complex.normSq (seg t) + (t : ℝ) * (1 - t) * Complex.normSq ((z₁ : ℂ) - z₂) =
          (1 - (t : ℝ)) * Complex.normSq (z₁ : ℂ) + (t : ℝ) * Complex.normSq (z₂ : ℂ) := by
        simp only [seg, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
          Complex.sub_im]
        ring
      have h1 : (1 - (t : ℝ)) * Complex.normSq (z₁ : ℂ) + (t : ℝ) * Complex.normSq (z₂ : ℂ) ≤ 1 :=
        by nlinarith [t.2.1, t.2.2]
      have h2 : 0 < (t : ℝ) * (1 - t) * Complex.normSq ((z₁ : ℂ) - z₂) := by positivity
      linarith
  have hseg_inj : Function.Injective seg := fun t s hts => Subtype.ext <| by
    have hdiff : ((t : ℝ) - s) • ((z₂ : ℂ) - z₁) = 0 := by
      have hsub : seg t - seg s = 0 := sub_eq_zero.mpr hts
      simp only [seg, Complex.real_smul] at hsub ⊢
      push_cast at hsub ⊢
      linear_combination hsub
    rcases smul_eq_zero.mp hdiff with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h).symm hz12
  have hg_inj_cl : InjOn g (Metric.closedBall (0 : ℂ) 1) := fun w₁ hw₁ w₂ hw₂ hgw => by
    have h1 := (he ⟨w₁, hw₁⟩).symm; have h2 := (he ⟨w₂, hw₂⟩).symm
    exact congrArg Subtype.val (e.injective (by ext; simpa [h1, h2] using hgw))
  refine ⟨⟨⟨fun t => g (seg t), hgc.comp_continuous (by fun_prop) hseg_closed⟩,
      by simp [seg, hgz₁], by simp [seg, hgz₂]⟩,
    fun t s hts => hseg_inj (hg_inj_cl (hseg_closed t) (hseg_closed s) hts),
    fun t ht0 ht1 => hgbij.mapsTo (hseg_ball t ht0 ht1)⟩

/-- If `γ` is holomorphic on a ball around `0` with `γ 0 = 0` and `deriv γ 0 ≠ 0`, then
`t ↦ ‖γ t‖` is strictly decreasing on `[-t₀, 0]` and strictly increasing on `[0, t₀]` for some
`0 < t₀ < r`. -/
lemma exists_strictMono_norm_of_analytic_zero {γ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hγd : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) r))
    (hγ0 : γ 0 = 0) (hγ'0 : deriv γ 0 ≠ 0) :
    ∃ t₀ > 0, t₀ < r ∧
      StrictAntiOn (fun t : ℝ => ‖γ (t : ℂ)‖) (Set.Icc (-t₀) 0) ∧
      StrictMonoOn (fun t : ℝ => ‖γ (t : ℂ)‖) (Set.Icc 0 t₀) := by
  have hγ'd0 : DifferentiableAt ℂ (deriv γ) 0 :=
    ((hγd.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr)).deriv.differentiableAt
  let g : ℝ → ℂ := fun t => γ (t : ℂ); let g' : ℝ → ℂ := fun t => deriv γ (t : ℂ)
  let f : ℝ → ℝ := fun t => Complex.normSq (g t)
  let f' : ℝ → ℝ := fun t => 2 * ((g t).re * (g' t).re + (g t).im * (g' t).im)
  have hg_at : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt g (g' t) t := fun t ht =>
    (hγd.differentiableAt (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ht))).hasDerivAt.comp_ofReal
  have hf_at : ∀ t ∈ Set.Ioo (-r) r, HasDerivAt f (f' t) t := fun t ht => by
    have h := hg_at t ht
    have hre : HasDerivAt (fun x => (g x).re) (g' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    have him : HasDerivAt (fun x => (g x).im) (g' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
    convert (hre.pow 2).add (him.pow 2) using 1
    · ext x; simp [f, Complex.normSq_apply, sq]
    · simp only [f']; ring
  have hg0 := hg_at 0 ⟨neg_lt_zero.mpr hr, hr⟩
  have hg'0 : HasDerivAt g' (deriv (deriv γ) 0) 0 := hγ'd0.hasDerivAt.comp_ofReal
  have hf'_at : HasDerivAt f' (2 * Complex.normSq (deriv γ 0)) 0 := by
    have hre : HasDerivAt (fun x => (g x).re) (g' 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg0
    have him : HasDerivAt (fun x => (g x).im) (g' 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg0
    have hre' : HasDerivAt (fun x => (g' x).re) (deriv (deriv γ) 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg'0
    have him' : HasDerivAt (fun x => (g' x).im) (deriv (deriv γ) 0).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg'0
    convert ((hre.mul hre').add (him.mul him')).const_mul 2 using 1
    simp [g, g', hγ0, Complex.normSq_apply]
  have hL : 0 < 2 * Complex.normSq (deriv γ 0) :=
    mul_pos two_pos (Complex.normSq_pos.mpr hγ'0)
  have htend := hf'_at.tendsto_slope_zero
  have hf'0 : f' 0 = 0 := by simp [f', g, hγ0]
  rw [hf'0] at htend
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * f' t := by
    filter_upwards [htend (isOpen_Ioi.mem_nhds hL)] with t ht; simpa [smul_eq_mul] using ht
  obtain ⟨t₁, ht₁, ht₁_pos⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t₀ : ℝ := min (t₁ / 2) (r / 2)
  have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀_r : t₀ < r := (min_le_right _ _).trans_lt (by linarith)
  have ht₀_t₁ : t₀ < t₁ := (min_le_left _ _).trans_lt (by linarith)
  have hf_cont : ContinuousOn f (Set.Icc (-t₀) t₀) := fun t ht =>
    (hf_at t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hf_pos : StrictMonoOn f (Set.Icc 0 t₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t₀)
      (hf_cont.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr ht₀.le))) fun t ht => by
        rw [interior_Icc] at ht; rw [(hf_at t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv]
        have hp : 0 < t⁻¹ * f' t := ht₁_pos ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact ht.2.trans ht₀_t₁, ht.1.ne'⟩
        have h0 : 0 < t⁻¹ := inv_pos.mpr ht.1; nlinarith
  have hf_neg : StrictAntiOn f (Set.Icc (-t₀) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-t₀) 0)
      (hf_cont.mono (Set.Icc_subset_Icc_right ht₀.le)) fun t ht => by
        rw [interior_Icc] at ht; rw [(hf_at t ⟨by linarith [ht.1], by linarith [ht.2]⟩).deriv]
        have hp : 0 < t⁻¹ * f' t := ht₁_pos ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩
        have h0 : t⁻¹ < 0 := inv_lt_zero.mpr ht.2; nlinarith
  have hnorm_sq : ∀ t : ℝ, f t = ‖γ (t : ℂ)‖ ^ 2 := fun t => by
    simp [f, g, Complex.normSq_eq_norm_sq]
  refine ⟨t₀, ht₀, ht₀_r, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have hlt := hf_neg ha hb hab; rw [hnorm_sq a, hnorm_sq b] at hlt
    nlinarith [norm_nonneg (γ (a : ℂ)), norm_nonneg (γ (b : ℂ))]
  · have hlt := hf_pos ha hb hab; rw [hnorm_sq a, hnorm_sq b] at hlt
    nlinarith [norm_nonneg (γ (a : ℂ)), norm_nonneg (γ (b : ℂ))]

/-- On a chart for `frontier Ω` avoiding `frontier Ω ∩ frontier (conj '' Ω)`, any open sub-arc
`(a, b) ⊆ (-r, r)` is either completely contained in `frontier V` or disjoint from `frontier V`. -/
private lemma halfArc_Ioo_subset_or_disjoint_frontier_component {Ω V : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hV_sub : V ⊆ Ω ∩ starRingEnd ℂ '' Ω)
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ starRingEnd ℂ '' Ω →
      (V ∩ A).Nonempty → A ⊆ V)
    {r a b : ℝ} {W : Set ℂ} {φ : ℂ → ℂ} (hab : a < b) (har : -r ≤ a) (hbr : b ≤ r)
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r))
    (hφbij : BijOn φ (Metric.ball (0 : ℂ) r) W)
    (hWΩ : W ∩ Ω = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | 0 < w.im}))
    (hWfr : W ∩ frontier Ω = φ '' (Metric.ball (0 : ℂ) r ∩ {w : ℂ | w.im = 0}))
    (hdisj_fr : Disjoint (φ '' (Complex.ofReal '' Set.Ioo a b)) (frontier (starRingEnd ℂ '' Ω))) :
    φ '' (Complex.ofReal '' Set.Ioo a b) ⊆ frontier V ∨
      Disjoint (φ '' (Complex.ofReal '' Set.Ioo a b)) (frontier V) := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  let γarc : Set ℂ := φ '' (Complex.ofReal '' Set.Ioo a b)
  have hsub_ball : Complex.ofReal '' Set.Ioo a b ⊆ Metric.ball (0 : ℂ) r := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_le_of_lt har ht.1, lt_of_lt_of_le ht.2 hbr⟩
  have hγ_conn : IsConnected γarc :=
    ((isConnected_Ioo hab).image Complex.ofReal Complex.continuous_ofReal.continuousOn).image
      φ (hφd.continuousOn.mono hsub_ball)
  have hΩc_open : IsOpen Ωc := Complex.conjCLE.toHomeomorph.isOpen_image.mpr hΩ.isOpen
  rcases hγ_conn.isPreconnected.subset_interior_or_subset_compl_closure hdisj_fr with hsub | hsub
  · rw [hΩc_open.interior_eq] at hsub
    let A : Set (Set.Ioo a b) := {t | φ (t : ℂ) ∈ frontier V}
    have hA_closed : IsClosed A := isClosed_frontier.preimage
      ((hφd.continuousOn.mono hsub_ball).comp_continuous
        (Complex.continuous_ofReal.comp continuous_subtype_val) fun t => ⟨t.1, t.2, rfl⟩)
    have hA_open : IsOpen A := by
      rw [isOpen_iff_forall_mem_open]; intro t₀ ht₀
      have ht₀B : (t₀ : ℂ) ∈ Metric.ball (0 : ℂ) r := hsub_ball ⟨t₀.1, t₀.2, rfl⟩
      have hφ_cont := (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds ht₀B)).continuousAt
      obtain ⟨s₁, hs₁, hs₁_sub⟩ :=
        Metric.isOpen_iff.mp hΩc_open (φ (t₀ : ℂ)) (hsub ⟨(t₀ : ℂ), ⟨t₀.1, t₀.2, rfl⟩, rfl⟩)
      obtain ⟨s₂, hs₂, hs₂_sub⟩ := Metric.continuousAt_iff.mp hφ_cont s₁ hs₁
      let s : ℝ := min s₂ (min (r - |t₀.1|) (min (t₀.1 - a) (b - t₀.1)))
      have hs0 : 0 < s := by
        have hlt : |t₀.1| < r := by
          simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht₀B
        exact lt_min hs₂ (lt_min (sub_pos.mpr hlt) (lt_min (sub_pos.mpr t₀.2.1)
          (sub_pos.mpr t₀.2.2)))
      have hs_ball : Metric.ball (t₀ : ℂ) s ⊆ Metric.ball (0 : ℂ) r := fun w hw => by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖w - (t₀ : ℂ)‖ < r - |t₀.1| := by
          simpa [dist_eq_norm] using
            (Metric.mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hnorm : ‖(t₀ : ℂ)‖ = |t₀.1| := by simp [Complex.norm_real, Real.norm_eq_abs]
        have htri : ‖w‖ ≤ ‖w - (t₀ : ℂ)‖ + ‖(t₀ : ℂ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - (t₀ : ℂ)) (t₀ : ℂ)
        linarith
      let Bpos_loc : Set ℂ := Metric.ball (t₀ : ℂ) s ∩ {w : ℂ | 0 < w.im}
      let N : Set ℂ := φ '' Metric.ball (t₀ : ℂ) s
      have hNo : IsOpen N := TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
        (hφd.mono hs_ball) (hφbij.injOn.mono hs_ball)
      have hNU_eq : N ∩ (Ω ∩ Ωc) = φ '' Bpos_loc := by
        ext z; constructor
        · rintro ⟨⟨w, hw, rfl⟩, hzΩ, _⟩
          have hmem : φ w ∈ W ∩ Ω := ⟨hφbij.mapsTo (hs_ball hw), hzΩ⟩
          rw [hWΩ] at hmem; obtain ⟨u, ⟨huB, huim⟩, hueq⟩ := hmem
          exact ⟨w, ⟨hw, hφbij.injOn huB (hs_ball hw) hueq ▸ huim⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hwim⟩, rfl⟩
          have hmem : φ w ∈ W ∩ Ω := hWΩ ▸ ⟨w, ⟨hs_ball hw, hwim⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, hmem.2,
            hs₁_sub (hs₂_sub ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _)))⟩
      have hBpos_conn : IsConnected Bpos_loc :=
        ⟨⟨(t₀ : ℂ) + ((s / 2 : ℝ) : ℂ) * I, by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
            linarith, by
              change 0 < (((t₀ : ℂ) + ((s / 2 : ℝ) : ℂ) * I).im)
              simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
                Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
              linarith⟩,
          ((convex_ball (t₀ : ℂ) s).inter
            ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected⟩
      have hV_meet_N : (V ∩ (N ∩ (Ω ∩ Ωc))).Nonempty := by
        obtain ⟨z, hzN, hzV⟩ := mem_closure_iff.mp ht₀.1 N hNo
          ⟨(t₀ : ℂ), Metric.mem_ball_self hs0, rfl⟩
        exact ⟨z, hzV, hzN, hV_sub hzV⟩
      have hNU_sub_V : N ∩ (Ω ∩ Ωc) ⊆ V :=
        hV_comp (hNU_eq ▸ hBpos_conn.image φ (hφd.continuousOn.mono
          (inter_subset_left.trans hs_ball))) inter_subset_right hV_meet_N
      refine ⟨{t | |t.1 - t₀.1| < s}, fun t (ht : |t.1 - t₀.1| < s) => ?_,
        isOpen_lt (continuous_abs.comp (continuous_subtype_val.sub continuous_const))
          continuous_const, by simp [hs0]⟩
      have ht_ball : (t : ℂ) ∈ Metric.ball (t₀ : ℂ) s := by
        simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] using ht
      have hcl_loc : (t : ℂ) ∈ closure Bpos_loc := by
        rw [Metric.mem_closure_iff]; intro ε' hε'
        let η' : ℝ := min (ε' / 2) ((s - dist (t : ℂ) (t₀ : ℂ)) / 2)
        have hη' : 0 < η' := lt_min (by positivity) (by linarith [Metric.mem_ball.mp ht_ball])
        refine ⟨(t : ℂ) + (η' : ℂ) * I, ⟨?_, by
            change 0 < (((t : ℂ) + (η' : ℂ) * I).im)
            simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
              Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero]
            exact hη'⟩, ?_⟩
        · rw [Metric.mem_ball]
          have hnorm : dist ((t : ℂ) + (η' : ℂ) * I) (t : ℂ) = η' := by
            rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hη'.le, Complex.norm_I, mul_one]
          linarith [dist_triangle ((t : ℂ) + (η' : ℂ) * I) (t : ℂ) (t₀ : ℂ),
            min_le_right (ε' / 2) ((s - dist (t : ℂ) (t₀ : ℂ)) / 2), Metric.mem_ball.mp ht_ball]
        · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hη'.le, Complex.norm_I, mul_one]
          exact (min_le_left _ _).trans_lt (by linarith)
      have hφ_cont_t : ContinuousAt φ (t : ℂ) :=
        (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (hs_ball ht_ball))).continuousAt
      have hcl_V : φ (t : ℂ) ∈ closure V :=
        closure_mono hNU_sub_V (hNU_eq ▸ hφ_cont_t.continuousWithinAt.mem_closure_image hcl_loc)
      have hnot_Ω : φ (t : ℂ) ∉ Ω := by
        have hmem : φ (t : ℂ) ∈ W ∩ frontier Ω :=
          hWfr ▸ ⟨(t : ℂ), ⟨hs_ball ht_ball, by change (t : ℂ).im = 0; simp⟩, rfl⟩
        rw [hΩ.isOpen.frontier_eq] at hmem; exact hmem.2.2
      exact ⟨hcl_V, fun hint => hnot_Ω (hV_sub (interior_subset hint)).1⟩
    have hpre : PreconnectedSpace (Set.Ioo a b) :=
      isPreconnected_iff_preconnectedSpace.mp (isConnected_Ioo hab).isPreconnected
    rcases isClopen_iff.mp ⟨hA_closed, hA_open⟩ with h | h
    · right; refine disjoint_left.mpr ?_; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hfr
      have htA : (⟨t, ht⟩ : Set.Ioo a b) ∈ A := hfr; rw [h] at htA; exact htA
    · left; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have htA : (⟨t, ht⟩ : Set.Ioo a b) ∈ (univ : Set (Set.Ioo a b)) := trivial
      rw [← h] at htA; exact htA
  · right; exact disjoint_left.mpr fun z hzγ hzfr =>
      hsub hzγ (closure_mono (fun _ h => (hV_sub h).2) (frontier_subset_closure hzfr))

/-- Every boundary point of a connected component `V` of `Ω ∩ (conj '' Ω)` lies in
`frontier Ω ∪ frontier (conj '' Ω)`. -/
lemma frontier_component_subset_frontier_union_conj {Ω V : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hV_sub : V ⊆ Ω ∩ starRingEnd ℂ '' Ω)
    (hV_fr_disj : Disjoint (frontier V) (Ω ∩ starRingEnd ℂ '' Ω)) :
    frontier V ⊆ frontier Ω ∪ frontier (starRingEnd ℂ '' Ω) := by
  intro p hp
  have hp_cl : p ∈ closure Ω ∩ closure (starRingEnd ℂ '' Ω) :=
    ⟨closure_mono (hV_sub.trans inter_subset_left) hp.1,
      closure_mono (hV_sub.trans inter_subset_right) hp.1⟩
  have hΩc_open : IsOpen (starRingEnd ℂ '' Ω) :=
    Complex.conjCLE.toHomeomorph.isOpen_image.mpr hΩ.isOpen
  by_cases hpΩ : p ∈ Ω
  · right; rw [hΩc_open.frontier_eq]
    exact ⟨hp_cl.2, fun hpΩc => hV_fr_disj.notMem_of_mem_left hp ⟨hpΩ, hpΩc⟩⟩
  · left; rw [hΩ.isOpen.frontier_eq]; exact ⟨hp_cl.1, hpΩ⟩

/-- Local connectedness and approach preconnectedness away from
`frontier Ω ∩ frontier (conj '' Ω)`. -/
lemma local_nbhd_at_nonintersection {Ω V : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    (hV_sub : V ⊆ Ω ∩ starRingEnd ℂ '' Ω)
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ starRingEnd ℂ '' Ω →
      (V ∩ A).Nonempty → A ⊆ V)
    {p : ℂ} (hpV : p ∈ frontier V) (hpΩ : p ∈ frontier Ω)
    (hp_not : p ∉ frontier (starRingEnd ℂ '' Ω)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ W' : Set ℂ, IsOpen W' ∧ p ∈ W' ∧ W' ⊆ Metric.ball p ε ∧
      IsConnected (W' ∩ V) ∧ W' ∩ V ⊆ V ∩ Metric.ball p ε ∧
      IsConnected (W' ∩ frontier V) := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  have hΩc_open : IsOpen Ωc := Complex.conjCLE.toHomeomorph.isOpen_image.mpr hΩ.isOpen
  have hpΩc : p ∈ Ωc := by_contra fun hnot => hp_not (hΩc_open.frontier_eq ▸
    ⟨closure_mono (hV_sub.trans inter_subset_right) hpV.1, hnot⟩)
  obtain ⟨r, W, φ, hr, _, _, hφd, hφ0, _, hφbij, hWΩ, hWfr, hWext⟩ :=
    exists_halfPlane_chart_of_isJordanDomain hΩ hΩ_an hpΩ
  have hφ_cont : ContinuousAt φ 0 :=
    (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
  obtain ⟨s₁, hs₁, hs₁_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hΩc_open) p
    ⟨Metric.mem_ball_self hε, hpΩc⟩
  obtain ⟨s₂, hs₂, hs₂_sub⟩ := Metric.continuousAt_iff.mp hφ_cont s₁ hs₁
  let s : ℝ := min r s₂; have hs0 : 0 < s := lt_min hr hs₂
  obtain ⟨hW'o, hpW', _, hφd', _, hW'Ω, hW'fr, _⟩ :=
    shrink_halfPlane_chart hs0 (min_le_left _ _) hφd hφ0 hφbij hWΩ hWfr hWext
  let W' : Set ℂ := φ '' Metric.ball (0 : ℂ) s
  have hW'sub : W' ⊆ Metric.ball p ε ∩ Ωc := by
    rintro _ ⟨w, hw, rfl⟩; exact hs₁_sub (by
      rw [← hφ0]; exact hs₂_sub ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _)))
  have hW'U : W' ∩ (Ω ∩ Ωc) = W' ∩ Ω := by
    ext z; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hW'sub h.1).2⟩⟩
  have hBpos_conn : IsConnected (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) :=
    ⟨⟨((s / 2 : ℝ) : ℂ) * I, by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]; linarith,
      by change 0 < (((s / 2 : ℝ) : ℂ) * I).im
         simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
           Complex.I_re, mul_one, mul_zero, add_zero]; linarith⟩,
      ((convex_ball (0 : ℂ) s).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected⟩
  have hW'Ω_conn : IsConnected (W' ∩ Ω) := by
    rw [hW'Ω]; exact hBpos_conn.image φ (hφd'.continuousOn.mono inter_subset_left)
  have hV_meet : (V ∩ (W' ∩ (Ω ∩ Ωc))).Nonempty := by
    obtain ⟨z, hzW', hzV⟩ := mem_closure_iff.mp hpV.1 W' hW'o hpW'
    exact ⟨z, hzV, hzW', hV_sub hzV⟩
  have hsub_V : W' ∩ (Ω ∩ Ωc) ⊆ V := hV_comp (hW'U ▸ hW'Ω_conn) inter_subset_right hV_meet
  have hW'V_eq : W' ∩ V = W' ∩ Ω :=
    Subset.antisymm (fun z h => ⟨h.1, (hV_sub h.2).1⟩) (fun z h => ⟨h.1, hsub_V (hW'U ▸ h)⟩)
  have hW'frV_eq : W' ∩ frontier V = W' ∩ frontier Ω := by
    have h1 := frontier_inter_open_inter hW'o (s := V)
    have h2 := frontier_inter_open_inter hW'o (s := Ω)
    rw [inter_comm V W', hW'V_eq] at h1; rw [inter_comm Ω W'] at h2; rw [h1] at h2
    ext z; exact ⟨fun ⟨hzW, hzfr⟩ => ⟨hzW, (h2.subset ⟨hzfr, hzW⟩).1⟩,
      fun ⟨hzW, hzfr⟩ => ⟨hzW, (h2.symm.subset ⟨hzfr, hzW⟩).1⟩⟩
  have hBzero_conn : IsConnected (Metric.ball (0 : ℂ) s ∩ {w : ℂ | w.im = 0}) :=
    ⟨⟨0, Metric.mem_ball_self hs0, by change (0 : ℂ).im = 0; simp⟩,
      ((convex_ball (0 : ℂ) s).inter
        ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected⟩
  obtain ⟨δ, hδ, _⟩ := Metric.isOpen_iff.mp hW'o p hpW'
  refine ⟨δ, hδ, W', hW'o, hpW', hW'sub.trans inter_subset_left, hW'V_eq ▸ hW'Ω_conn,
    fun z ⟨hzW, hzV⟩ => ⟨hzV, (hW'sub hzW).1⟩, ?_⟩
  rw [hW'frV_eq, hW'fr]; exact hBzero_conn.image φ (hφd'.continuousOn.mono inter_subset_left)

/-- Local connected arc-neighborhood along a single boundary curve `frontier D` at
`p ∈ frontier D`. -/
private lemma exists_connected_frontier_arc_nbhd {D V : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) (hD_an : Complex.IsRegularAnalyticCurve (frontier D))
    (hV_sub : V ⊆ D ∩ starRingEnd ℂ '' D)
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ D ∩ starRingEnd ℂ '' D →
      (V ∩ A).Nonempty → A ⊆ V)
    {p : ℂ} (hpV : p ∈ frontier V) (hpD : p ∈ frontier D)
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε)
    (hr₀_sub : ∀ z ∈ Metric.ball p r₀, z ∈ frontier D ∩ frontier (starRingEnd ℂ '' D) → z = p) :
    ∃ W' K : Set ℂ, IsOpen W' ∧ p ∈ W' ∧ IsConnected K ∧ p ∈ K ∧
      K ⊆ frontier V ∩ Metric.ball p ε ∧ W' ∩ frontier V ∩ frontier D ⊆ K := by
  obtain ⟨r, W, φ, hr, _, _, hφd, hφ0, _, hφbij, hWΩ, hWfr, hWext⟩ :=
    exists_halfPlane_chart_of_isJordanDomain hD hD_an hpD
  obtain ⟨s, hs, hs_sub⟩ := Metric.continuousAt_iff.mp
    (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
    (min ε r₀) (lt_min hε hr₀)
  let δ := min r s; have hδ : 0 < δ := lt_min hr hs
  obtain ⟨hW'o, hpW', _, hφd', hφbij', hW'Ω, hW'fr, _⟩ :=
    shrink_halfPlane_chart hδ (min_le_left _ _) hφd hφ0 hφbij hWΩ hWfr hWext
  let W' : Set ℂ := φ '' Metric.ball (0 : ℂ) δ
  have hW'_ball : W' ⊆ Metric.ball p (min ε r₀) := by
    rintro _ ⟨w, hw, rfl⟩; rw [Metric.mem_ball, ← hφ0]
    exact hs_sub ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
  have hdisj : ∀ {a b : ℝ}, (∀ t ∈ Set.Ioo a b, t ≠ 0) → -δ ≤ a → b ≤ δ →
      Disjoint (φ '' (Complex.ofReal '' Set.Ioo a b)) (frontier (starRingEnd ℂ '' D)) := by
    intro a b hne har hbr; refine disjoint_left.mpr ?_; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ hzc
    have hwB : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨lt_of_le_of_lt har ht.1, lt_of_lt_of_le ht.2 hbr⟩
    exact hne t ht (Complex.ofReal_injective (hφbij'.injOn hwB (Metric.mem_ball_self hδ)
      ((hr₀_sub _ (Metric.ball_subset_ball (min_le_right _ _) (hW'_ball ⟨(t : ℂ), hwB, rfl⟩))
        ⟨(hW'fr.ge ⟨(t : ℂ), ⟨hwB, by change (t : ℂ).im = 0; simp⟩, rfl⟩).2, hzc⟩).trans
          hφ0.symm)))
  have hp_dich := halfArc_Ioo_subset_or_disjoint_frontier_component hD hV_sub hV_comp hδ
    (by linarith) le_rfl hφd' hφbij' hW'Ω hW'fr (hdisj (fun _ h => h.1.ne') (by linarith) le_rfl)
  have hn_dich := halfArc_Ioo_subset_or_disjoint_frontier_component hD hV_sub hV_comp
    (neg_lt_zero.mpr hδ) le_rfl (by linarith) hφd' hφbij' hW'Ω hW'fr
    (hdisj (fun _ h => h.2.ne) le_rfl (by linarith))
  classical
  let γp := φ '' (Complex.ofReal '' Set.Ioo 0 δ)
  let γn := φ '' (Complex.ofReal '' Set.Ioo (-δ) 0)
  let Kp := if γp ⊆ frontier V then insert p γp else {p}
  let Kn := if γn ⊆ frontier V then insert p γn else {p}
  have hconn_half : ∀ {s₀ : Set ℝ}, IsConnected s₀ → 0 ∈ s₀ → s₀ ⊆ Set.Ioo (-δ) δ →
      IsConnected (insert p (φ '' (Complex.ofReal '' (s₀ \ {0})))) := by
    intro s₀ hs₀ h0s₀ hs₀sub
    have himg : insert p (φ '' (Complex.ofReal '' (s₀ \ {0}))) =
        φ '' (Complex.ofReal '' s₀) := by
      ext z; simp only [mem_insert_iff, mem_image, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨_, ⟨t, ⟨ht, _⟩, rfl⟩, rfl⟩)
        · exact ⟨0, ⟨0, h0s₀, rfl⟩, hφ0⟩
        · exact ⟨(t : ℂ), ⟨t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        by_cases ht0 : t = 0
        · exact Or.inl (by rw [ht0, ofReal_zero, hφ0])
        · exact Or.inr ⟨(t : ℂ), ⟨t, ⟨ht, ht0⟩, rfl⟩, rfl⟩
    rw [himg]
    refine (hs₀.image Complex.ofReal Complex.continuous_ofReal.continuousOn).image φ
      (hφd'.continuousOn.mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hs₀sub ht
  have hIco_diff : Set.Ico 0 δ \ {0} = Set.Ioo 0 δ := by ext t; simp [lt_iff_le_and_ne, ne_comm]
  have hIoc_diff : Set.Ioc (-δ) 0 \ {0} = Set.Ioo (-δ) 0 := by ext t; simp [lt_iff_le_and_ne]
  have hconn_p : IsConnected (insert p γp) := by
    simpa [γp, hIco_diff] using hconn_half (isConnected_Ico hδ) (left_mem_Ico.mpr hδ)
      fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hconn_n : IsConnected (insert p γn) := by
    simpa [γn, hIoc_diff] using hconn_half (isConnected_Ioc (neg_lt_zero.mpr hδ))
      (right_mem_Ioc.mpr (neg_lt_zero.mpr hδ)) fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hKp_conn : IsConnected Kp := by
    dsimp [Kp]; split_ifs; exacts [hconn_p, isConnected_singleton]
  have hKn_conn : IsConnected Kn := by
    dsimp [Kn]; split_ifs; exacts [hconn_n, isConnected_singleton]
  have hpKp : p ∈ Kp := by dsimp [Kp]; split_ifs <;> simp
  have hpKn : p ∈ Kn := by dsimp [Kn]; split_ifs <;> simp
  refine ⟨W', Kp ∪ Kn, hW'o, hpW',
    ⟨⟨p, Or.inl hpKp⟩, hKp_conn.isPreconnected.union' ⟨p, hpKp, hpKn⟩ hKn_conn.isPreconnected⟩,
    Or.inl hpKp, ?_, ?_⟩
  · have hγ_ball : ∀ {a b : ℝ}, -δ ≤ a → b ≤ δ →
        φ '' (Complex.ofReal '' Set.Ioo a b) ⊆ Metric.ball p ε := by
      intro a b har hbr; rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine Metric.ball_subset_ball (min_le_left _ _) (hW'_ball ⟨(t : ℂ), ?_, rfl⟩)
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨lt_of_le_of_lt har ht.1, lt_of_lt_of_le ht.2 hbr⟩
    have hKp_sub : Kp ⊆ frontier V ∩ Metric.ball p ε := by
      dsimp [Kp]; split_ifs with h
      · exact insert_subset ⟨hpV, Metric.mem_ball_self hε⟩
          (subset_inter h (hγ_ball (by linarith) le_rfl))
      · exact singleton_subset_iff.mpr ⟨hpV, Metric.mem_ball_self hε⟩
    have hKn_sub : Kn ⊆ frontier V ∩ Metric.ball p ε := by
      dsimp [Kn]; split_ifs with h
      · exact insert_subset ⟨hpV, Metric.mem_ball_self hε⟩
          (subset_inter h (hγ_ball le_rfl (by linarith)))
      · exact singleton_subset_iff.mpr ⟨hpV, Metric.mem_ball_self hε⟩
    exact union_subset hKp_sub hKn_sub
  · rintro q ⟨⟨hqW, hqfr⟩, hqD⟩
    have hmem : q ∈ W' ∩ frontier D := ⟨hqW, hqD⟩; rw [hW'fr] at hmem
    obtain ⟨w, ⟨hwB, hwim⟩, rfl⟩ := hmem
    have hw_real : (w.re : ℂ) = w :=
      Complex.ext rfl (by change w.im = 0 at hwim; exact hwim.symm)
    have hw_norm : ‖(w.re : ℂ)‖ < δ := by
      rw [hw_real]; simpa [Metric.mem_ball, dist_zero_right] using hwB
    have hw_abs : |w.re| < δ := by simpa [Complex.norm_real, Real.norm_eq_abs] using hw_norm
    rcases lt_trichotomy w.re 0 with hlt | h0 | hgt
    · have hqin : φ w ∈ γn := ⟨(w.re : ℂ), ⟨w.re, ⟨(abs_lt.mp hw_abs).1, hlt⟩, rfl⟩,
        by rw [hw_real]⟩
      rcases hn_dich with hsub | hdisj'
      · refine Or.inr ?_; dsimp [Kn]; split_ifs with h; exacts [Or.inr hqin, absurd hsub h]
      · exact absurd hqfr (hdisj'.notMem_of_mem_left hqin)
    · rw [← hw_real, h0, ofReal_zero, hφ0]; exact Or.inl hpKp
    · have hqin : φ w ∈ γp := ⟨(w.re : ℂ), ⟨w.re, ⟨hgt, (abs_lt.mp hw_abs).2⟩, rfl⟩,
        by rw [hw_real]⟩
      rcases hp_dich with hsub | hdisj'
      · refine Or.inl ?_; dsimp [Kp]; split_ifs with h; exacts [Or.inr hqin, absurd hsub h]
      · exact absurd hqfr (hdisj'.notMem_of_mem_left hqin)

/-- `frontier V` is locally connected for every real-slice component `V` of `U`. -/
lemma locallyConnectedSpace_frontier_component {Ω V : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    (hS_fin : (frontier Ω ∩ frontier (starRingEnd ℂ '' Ω)).Finite)
    (hV_sub : V ⊆ Ω ∩ starRingEnd ℂ '' Ω)
    (hV_fr_disj : Disjoint (frontier V) (Ω ∩ starRingEnd ℂ '' Ω))
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ starRingEnd ℂ '' Ω →
      (V ∩ A).Nonempty → A ⊆ V) :
    LocallyConnectedSpace (frontier V) := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  have hΩc := Complex.isJordanDomain_conj hΩ
  have hfr_c : frontier Ωc = starRingEnd ℂ '' frontier Ω := by
    convert (Complex.conjCLE.toHomeomorph.image_frontier Ω).symm using 2 <;> rfl
  have hΩc_an : Complex.IsRegularAnalyticCurve (frontier Ωc) :=
    hfr_c ▸ isRegularAnalyticCurve_conj hΩ_an
  have hΩcc : starRingEnd ℂ '' Ωc = Ω := by ext w; simp [Ωc]
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨p, hpV⟩ N hN
  rw [nhds_induced, Filter.mem_comap] at hN; obtain ⟨U₀, hU₀_mem, hU₀_sub⟩ := hN
  obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp hU₀_mem
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp
    ((hS_fin.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl) p fun h => h.2 rfl
  have hloc1 : ∃ W₁ K₁ : Set ℂ, IsOpen W₁ ∧ p ∈ W₁ ∧ IsConnected K₁ ∧ p ∈ K₁ ∧
      K₁ ⊆ frontier V ∩ Metric.ball p ε ∧ W₁ ∩ frontier V ∩ frontier Ω ⊆ K₁ := by
    by_cases hpΩ : p ∈ frontier Ω
    · exact exists_connected_frontier_arc_nbhd hΩ hΩ_an hV_sub hV_comp hpV hpΩ hr₀ hε
        fun z hz hS => by_contra fun hne => hr₀_sub hz ⟨hS, hne⟩
    · exact ⟨(frontier Ω)ᶜ, {p}, isClosed_frontier.isOpen_compl, hpΩ, isConnected_singleton, rfl,
        singleton_subset_iff.mpr ⟨hpV, Metric.mem_ball_self hε⟩, fun z hz => absurd hz.2 hz.1.1⟩
  have hloc2 : ∃ W₂ K₂ : Set ℂ, IsOpen W₂ ∧ p ∈ W₂ ∧ IsConnected K₂ ∧ p ∈ K₂ ∧
      K₂ ⊆ frontier V ∩ Metric.ball p ε ∧ W₂ ∩ frontier V ∩ frontier Ωc ⊆ K₂ := by
    by_cases hpΩc : p ∈ frontier Ωc
    · exact exists_connected_frontier_arc_nbhd hΩc hΩc_an
        (by rw [hΩcc, inter_comm]; exact hV_sub)
        (fun A hAc hAsub hAne => hV_comp hAc (by rw [hΩcc, inter_comm] at hAsub; exact hAsub) hAne)
        hpV hpΩc hr₀ hε fun z hz hS => by_contra fun hne =>
          hr₀_sub hz ⟨⟨by rw [← hΩcc]; exact hS.2, hS.1⟩, hne⟩
    · exact ⟨(frontier Ωc)ᶜ, {p}, isClosed_frontier.isOpen_compl, hpΩc, isConnected_singleton, rfl,
        singleton_subset_iff.mpr ⟨hpV, Metric.mem_ball_self hε⟩, fun z hz => absurd hz.2 hz.1.1⟩
  obtain ⟨W₁, K₁, hW₁o, hpW₁, hK₁c, hpK₁, hK₁sub, hcov₁⟩ := hloc1
  obtain ⟨W₂, K₂, hW₂o, hpW₂, hK₂c, hpK₂, hK₂sub, hcov₂⟩ := hloc2
  let K := K₁ ∪ K₂
  have hK_conn : IsConnected K :=
    ⟨⟨p, Or.inl hpK₁⟩, hK₁c.isPreconnected.union' ⟨p, hpK₁, hpK₂⟩ hK₂c.isPreconnected⟩
  have hK_sub : K ⊆ frontier V ∩ Metric.ball p ε := union_subset hK₁sub hK₂sub
  let M : Set (frontier V) := Subtype.val ⁻¹' K
  have himg : Subtype.val '' M = K := by
    rw [Subtype.image_preimage_coe]; exact inter_eq_right.mpr (hK_sub.trans inter_subset_left)
  refine ⟨M, ?_,
    (IsInducing.subtypeVal.isPreconnected_image (s := M)).mp (himg ▸ hK_conn.isPreconnected),
    fun x hx => hU₀_sub (hball_ε (hK_sub hx).2)⟩
  rw [nhds_induced, Filter.mem_comap]
  refine ⟨W₁ ∩ W₂, (hW₁o.inter hW₂o).mem_nhds ⟨hpW₁, hpW₂⟩, fun ⟨q, hqV⟩ ⟨hq₁, hq₂⟩ => ?_⟩
  rcases frontier_component_subset_frontier_union_conj hΩ hV_sub hV_fr_disj hqV with hqΩ | hqΩc
  · exact Or.inl (hcov₁ ⟨⟨hq₁, hqV⟩, hqΩ⟩)
  · exact Or.inr (hcov₂ ⟨⟨hq₂, hqV⟩, hqΩc⟩)

end Papers.arxiv_2608_12844

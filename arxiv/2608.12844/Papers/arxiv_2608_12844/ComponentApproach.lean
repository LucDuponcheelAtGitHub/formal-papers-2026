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
public import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.Analysis.Complex.SymmetricJordanMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2608_12844.JordanSeparation
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Frontier
import TauCeti.Topology.JordanCurve.Path

/-!
# Approach Preconnectedness at Boundary Intersection Points

This module proves `isPreconnectedApproachAt_at_intersection`: for a bounded analytic Jordan domain
`Ω ⊆ ℂ`, `Ω* = conj '' Ω`, and a connected component `V` of `Ω ∩ Ω*`, every intersection boundary
point `p ∈ frontier V ∩ frontier Ω ∩ frontier Ω*` satisfies `TauCeti.IsPreconnectedApproachAt V p`.

In local analytic flattening coordinates `φ` around `p` where `Ω` is the upper half-disc
`H = ball 0 s ∩ {0 < im}`, `frontier Ω*` enters `ball 0 s` as a single real-analytic arc `γ` on
`(tm, tp)` meeting `0` only at `t = 0`. Cutting `H` along the zero, one, or two branches of `γ` in
`{0 < im}` partitions `H \ range γ` into at most three Jordan sectors, and logarithmic gluing around
a small rectangle centered at `0` (`rectangle_logarithm_contradiction`) rules out `V` meeting two
non-adjacent sectors.

## Main declarations

* `Papers.«arxiv-2608.12844».isPreconnectedApproachAt_at_intersection`

## Source correspondence

Supports Section 3 of `S-V3.tex` (Jordan property of `V_k`).

-/

public section

namespace Papers.arxiv_2608_12844

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-- A continuous real function on a preconnected set that never vanishes has constant sign. -/
private lemma sign_dichotomy_of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ}
    (hf : ContinuousOn f S) (hne : ∀ t ∈ S, f t ≠ 0) :
    (∀ t ∈ S, 0 < f t) ∨ (∀ t ∈ S, f t < 0) := by
  rcases (hS.image f hf).subset_or_subset isOpen_Ioi isOpen_Iio
      (disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2)
      (by rintro _ ⟨t, ht, rfl⟩; exact (lt_or_gt_of_ne (hne t ht)).elim Or.inr Or.inl) with h | h
  exacts [Or.inl fun t ht => h ⟨t, ht, rfl⟩, Or.inr fun t ht => h ⟨t, ht, rfl⟩]

/-- A preconnected subset of `R \ P` avoiding `η` lies entirely in `A₁ \ P` or `A₂ \ P`. -/
private lemma preconnected_subset_arc_or_arc {D₁ D₂ A₁ A₂ R P η S : Set ℂ}
    (hfr₁ : frontier D₁ = η ∪ A₁) (hfr₂ : frontier D₂ = η ∪ A₂)
    (hAB : A₁ ∪ A₂ = R) (hABi : A₁ ∩ A₂ = P) (hdisj : ∀ {z}, z ∈ R → z ∉ P → z ∉ η)
    (hSc : IsPreconnected S) (hS : S ⊆ R \ P) : S ⊆ A₁ \ P ∨ S ⊆ A₂ \ P := by
  have hdisj_loc : S ∩ ((frontier D₂)ᶜ ∩ (frontier D₁)ᶜ) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun z ⟨hz, h2, h1⟩ => (hAB ▸ (hS hz).1).elim (fun k => h1 (hfr₁ ▸ Or.inr k))
      fun k => h2 (hfr₂ ▸ Or.inr k)
  have hcov : S ⊆ (frontier D₂)ᶜ ∪ (frontier D₁)ᶜ := fun z hz => (hAB ▸ (hS hz).1).elim
    (fun h1 => Or.inl (hfr₂ ▸ fun h => h.elim (hdisj (hS hz).1 (hS hz).2)
      fun h2 => (hS hz).2 (hABi.le ⟨h1, h2⟩)))
    (fun h2 => Or.inr (hfr₁ ▸ fun h => h.elim (hdisj (hS hz).1 (hS hz).2)
      fun h1 => (hS hz).2 (hABi.le ⟨h1, h2⟩)))
  rcases (isPreconnected_iff_subset_of_disjoint.mp hSc) (frontier D₂)ᶜ (frontier D₁)ᶜ
      isClosed_frontier.isOpen_compl isClosed_frontier.isOpen_compl hcov hdisj_loc with hl | hr
  exacts [Or.inl fun z hz => ⟨(hAB ▸ (hS hz).1).resolve_right fun h2 => hl hz (hfr₂ ▸ Or.inr h2),
      (hS hz).2⟩,
    Or.inr fun z hz => ⟨(hAB ▸ (hS hz).1).resolve_left fun h1 => hr hz (hfr₁ ▸ Or.inr h1),
      (hS hz).2⟩]

/-- Contradiction when `B \ {p, 0}` is nonempty on `sphere 0 s` while `η \ {p} ⊆ ball 0 s`. -/
private lemma false_of_arc_subset_sphere {s : ℝ} (hs : 0 < s) {D B η : Set ℂ} {p : ℂ}
    (hD : TauCeti.IsJordanDomain D) (hfr : frontier D = η ∪ B) (hη_closed : IsClosed η)
    (h0η : (0 : ℂ) ∈ η) (hp : (0 : ℂ) ≠ p) (hη_ball : η \ {p} ⊆ Metric.ball (0 : ℂ) s)
    (hB_disj : ∀ {z}, z ∈ B → z ≠ 0 → z ≠ p → z ∉ η)
    (hBne : (B \ {p, 0}).Nonempty) (hBsph : B \ {p, 0} ⊆ Metric.sphere (0 : ℂ) s) : False := by
  have hF_conn : IsPreconnected (frontier D \ {p}) :=
    (hD.isJordanCurve_frontier.isPathConnected_sdiff_singleton p).isConnected.isPreconnected
  have hF_cov : frontier D \ {p} ⊆ Metric.ball (0 : ℂ) s ∪ ηᶜ := fun z ⟨hzfr, hzp⟩ =>
    (hfr ▸ hzfr).elim (fun h => Or.inl (hη_ball ⟨h, hzp⟩)) fun h =>
      if hz0 : z = 0 then Or.inl (hz0 ▸ Metric.mem_ball_self hs) else Or.inr (hB_disj h hz0 hzp)
  have hF_disj : frontier D \ {p} ∩ (Metric.ball (0 : ℂ) s ∩ ηᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z ⟨⟨hzfr, hzp⟩, hzb, hzn⟩ =>
      (hfr ▸ hzfr).elim hzn fun h => (Metric.mem_ball.mp hzb).ne
        (Metric.mem_sphere.mp (hBsph ⟨h, fun h1 => h1.elim hzp fun h0 => hzn (h0 ▸ h0η)⟩))
  rcases (isPreconnected_iff_subset_of_disjoint.mp hF_conn) (Metric.ball (0 : ℂ) s) ηᶜ
      Metric.isOpen_ball hη_closed.isOpen_compl hF_cov hF_disj with hl | hr
  · obtain ⟨w, hw⟩ := hBne
    exact (Metric.mem_ball.mp (hl ⟨hfr ▸ Or.inr hw.1, fun h => hw.2 (Or.inl h)⟩)).ne
      (Metric.mem_sphere.mp (hBsph hw))
  · exact hr ⟨hfr ▸ Or.inl h0η, hp⟩ h0η

/-- Real points in `closedBall 0 s` lie on `sphere 0 s`, at `0`, or in `(-s, 0) ∪ (0, s)`. -/
private lemma closedBall_im_zero_trichotomy {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hzcl : z ∈ Metric.closedBall (0 : ℂ) s) (hzim : z.im = 0) :
    z ∈ Metric.sphere (0 : ℂ) s ∨ z = 0 ∨
      z ∈ Complex.ofReal '' Set.Ioo (-s) 0 ∨ z ∈ Complex.ofReal '' Set.Ioo 0 s := by
  have hzr : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
  have hzabs : |z.re| ≤ s := by
    simpa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      using (hzr ▸ hzcl : (z.re : ℂ) ∈ Metric.closedBall (0 : ℂ) s)
  have hsph : ∀ {r : ℝ}, |r| = s → (r : ℂ) ∈ Metric.sphere (0 : ℂ) s := fun hr => by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hr]
  rcases eq_or_lt_of_le (abs_le.mp hzabs).1 with h1 | h1
  · exact Or.inl (hzr ▸ hsph (by rw [← h1, abs_neg, abs_of_pos hs]))
  rcases eq_or_lt_of_le (abs_le.mp hzabs).2 with h2 | h2
  · exact Or.inl (hzr ▸ hsph (by rw [h2, abs_of_pos hs]))
  rcases lt_trichotomy z.re 0 with hr | hr | hr
  exacts [Or.inr (Or.inr (Or.inl ⟨z.re, ⟨h1, hr⟩, hzr⟩)),
    Or.inr (Or.inl (by rw [← hzr, hr, Complex.ofReal_zero])),
    Or.inr (Or.inr (Or.inr ⟨z.re, ⟨hr, h2⟩, hzr⟩))]

/-- The interior image `range η \ {η 0, η 1}` of an injective path `η` is preconnected. -/
private lemma isPreconnected_path_interior {a b : ℂ} (η : Path a b)
    (hη_inj : Function.Injective η) : IsPreconnected (range η \ {a, b}) := by
  have himg : η.extend '' Set.Ioo (0 : ℝ) 1 = range η \ {a, b} := by
    ext z; refine ⟨?_, fun ⟨⟨t, ht⟩, hzne⟩ => ?_⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      let t' : unitInterval := ⟨t, ht0.le, ht1.le⟩; rw [η.extend_extends' t']
      refine ⟨⟨t', rfl⟩, fun h => h.elim ?_ ?_⟩
      exacts [fun h1 => ht0.ne' (congrArg Subtype.val (hη_inj (h1.trans η.source.symm))),
        fun h2 => ht1.ne (congrArg Subtype.val (hη_inj (h2.trans η.target.symm)))]
    · exact ⟨(t : ℝ), ⟨lt_of_le_of_ne t.2.1 fun h =>
        hzne (Or.inl (ht.symm.trans ((Subtype.ext h.symm : t = 0) ▸ η.source))),
        lt_of_le_of_ne t.2.2 fun h =>
          hzne (Or.inr (ht.symm.trans ((Subtype.ext h : t = 1) ▸ η.target)))⟩,
        ht ▸ η.extend_extends' t⟩
  exact himg ▸ (isConnected_Ioo zero_lt_one).isPreconnected.image η.extend
    η.continuous_extend.continuousOn

/-- An interior point of `η : Path a b` lies in `S` whenever `η (0, 1) ⊆ S`. -/
private lemma path_int_mem {a b : ℂ} (η : Path a b) {S : Set ℂ}
    (hη : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ S) {z : ℂ} (hz : z ∈ range η)
    (hna : z ≠ a) (hnb : z ≠ b) : z ∈ S := by
  obtain ⟨t, rfl⟩ := hz
  by_cases ht0 : t = 0; · exact absurd (ht0 ▸ η.source) hna
  by_cases ht1 : t = 1; · exact absurd (ht1 ▸ η.target) hnb
  exact hη t ht0 ht1

/-- Cutting `H = ball 0 s ∩ {0 < im}` along a simple arc `η` from `u` to `0` separates `(-s, 0)` and
`(0, s)` into `A₁` and `A₂`, oriented so a given point `v ∈ frontier H \ {u, 0}` lies in `A₂`. -/
private lemma two_arc_split_frontier_halfDisc {s : ℝ} (hs : 0 < s) {u v : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (hv_fr : v ∈ frontier (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}))
    (hv_not : v ∉ ({u, (0 : ℂ)} : Set ℂ)) (η : Path u 0) (hη_inj : Function.Injective η)
    (hη_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      η t ∈ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) :
    let H := Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}
    ∃ D₁ D₂ A₁ A₂ I₁ I₂ : Set ℂ,
      TauCeti.IsJordanDomain D₁ ∧ TauCeti.IsJordanDomain D₂ ∧ Disjoint D₁ D₂ ∧
      H \ range η = D₁ ∪ D₂ ∧ frontier D₁ = range η ∪ A₁ ∧ frontier D₂ = range η ∪ A₂ ∧
      A₁ ∪ A₂ = frontier H ∧ A₁ ∩ A₂ = {u, 0} ∧ v ∈ A₂ \ {u, 0} ∧
      ((I₁ = Complex.ofReal '' Set.Ioo (-s) 0 ∧ I₂ = Complex.ofReal '' Set.Ioo 0 s) ∨
        (I₁ = Complex.ofReal '' Set.Ioo 0 s ∧ I₂ = Complex.ofReal '' Set.Ioo (-s) 0)) ∧
      I₁ ⊆ A₁ \ {u, 0} ∧ I₂ ⊆ A₂ \ {u, 0} := by
  obtain ⟨hHJ, -, hHfr⟩ := isJordanDomain_halfDisc hs
  obtain ⟨D₁, D₂, A₁, A₂, hD₁, hD₂, hdisj, hcov, hfr₁, hfr₂, hAB, hABi, hA₁c, hA₂c⟩ :=
    isJordanDomain_sdiff_range_path hHJ
      (hHfr ▸ Or.inr ⟨hu.1, Set.mem_ofPred_eq ▸ (hu.2 : 0 < u.im).le⟩)
      (hHfr ▸ Or.inl ⟨Metric.mem_closedBall_self hs.le, rfl⟩) η hη_inj hη_int
  have hη_ball : range η \ {u} ⊆ Metric.ball (0 : ℂ) s := fun z ⟨hz, hzu⟩ =>
    if hz0 : z = 0 then hz0 ▸ Metric.mem_ball_self hs else (path_int_mem η hη_int hz hzu hz0).1
  have hη_disj_AB : ∀ {z}, z ∈ frontier (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) →
      z ∉ ({u, 0} : Set ℂ) → z ∉ range η := fun hz hzne hzη =>
    (hHJ.isOpen.frontier_eq.subset hz).2
      (path_int_mem η hη_int hzη (fun h => hzne (Or.inl h)) (fun h => hzne (Or.inr h)))
  have hu_im_ne : u.im ≠ 0 := (show (0 : ℝ) < u.im from hu.2).ne'
  have hIoo_side : ∀ {a b : ℝ}, a < b → -s ≤ a → b ≤ s → (0 : ℝ) ∉ Set.Ioo a b →
      Complex.ofReal '' Set.Ioo a b ⊆ A₁ \ {u, 0} ∨
        Complex.ofReal '' Set.Ioo a b ⊆ A₂ \ {u, 0} := fun {a b} hab has hbs h0 =>
    preconnected_subset_arc_or_arc hfr₁ hfr₂ hAB hABi hη_disj_AB
      ((isConnected_Ioo hab).image _ Complex.continuous_ofReal.continuousOn).isPreconnected
      fun _ ⟨t, ht, heq⟩ => ⟨heq ▸ hHfr ▸ Or.inl ⟨Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨has.trans_lt ht.1, ht.2.trans_le hbs⟩), rfl⟩, fun h => h.elim
        (fun h1 => hu_im_ne (by simp [← heq, ← h1]))
        fun h2 => h0 (Complex.ofReal_injective (heq.trans h2) ▸ ht)⟩
  have hnot_both : ∀ {C D_o B_o : Set ℂ}, TauCeti.IsJordanDomain D_o →
      frontier D_o = range η ∪ B_o → (C = A₁ ∧ B_o = A₂) ∨ (C = A₂ ∧ B_o = A₁) →
      Complex.ofReal '' Set.Ioo (-s) 0 ⊆ C \ {u, 0} →
      Complex.ofReal '' Set.Ioo 0 s ⊆ C \ {u, 0} → False :=
    fun {C D_o B_o} hDo hfro hc hneg hpos => by
    have hB_sub : B_o ⊆ frontier (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) := by
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [exact hAB ▸ subset_union_right; exact hAB ▸ subset_union_left]
    have hBC : B_o ∩ C ⊆ {u, 0} := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [h1 ▸ h2 ▸ inter_comm A₂ A₁ ▸ hABi.subset, h1 ▸ h2 ▸ hABi.subset]
    exact false_of_arc_subset_sphere hs hDo hfro (isCompact_range η.continuous).isClosed
      ⟨1, η.target⟩ (fun h => hu_im_ne (by simpa using congrArg Complex.im h.symm)) hη_ball
      (fun {z} hz hz0 hzu => hη_disj_AB (hB_sub hz) fun h1 => h1.elim hzu hz0)
      (by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hA₂c.nonempty; exact hA₁c.nonempty])
      fun z ⟨hzB, hzne⟩ => (hHfr ▸ hB_sub hzB).elim (fun ⟨hzcl, hzim⟩ =>
        (closedBall_im_zero_trichotomy hs hzcl hzim).elim id fun h => h.elim
          (fun hz0 => absurd (Or.inr hz0) hzne)
          (fun h => h.elim (fun hn => (hzne (hBC ⟨hzB, (hneg hn).1⟩)).elim)
            fun hp => (hzne (hBC ⟨hzB, (hpos hp).1⟩)).elim)) (·.1)
  have hIc : (Complex.ofReal '' Set.Ioo (-s) 0 ⊆ A₁ \ {u, 0} ∧
        Complex.ofReal '' Set.Ioo 0 s ⊆ A₂ \ {u, 0}) ∨
      (Complex.ofReal '' Set.Ioo (-s) 0 ⊆ A₂ \ {u, 0} ∧
        Complex.ofReal '' Set.Ioo 0 s ⊆ A₁ \ {u, 0}) := by
    rcases hIoo_side (neg_lt_zero.mpr hs) le_rfl hs.le (·.2.ne rfl) with hn1 | hn2 <;>
      rcases hIoo_side hs (neg_lt_zero.mpr hs).le le_rfl (·.1.ne' rfl) with hp1 | hp2
    exacts [absurd hp1 fun hp => hnot_both hD₂ hfr₂ (Or.inl ⟨rfl, rfl⟩) hn1 hp,
      Or.inl ⟨hn1, hp2⟩, Or.inr ⟨hn2, hp1⟩,
      absurd hp2 fun hp => hnot_both hD₁ hfr₁ (Or.inr ⟨rfl, rfl⟩) hn2 hp]
  rcases hAB ▸ hv_fr with hvA₁ | hvA₂ <;> rcases hIc with ⟨hn, hp⟩ | ⟨hn, hp⟩
  exacts [⟨D₂, D₁, A₂, A₁, _, _, hD₂, hD₁, hdisj.symm, union_comm D₁ D₂ ▸ hcov, hfr₂, hfr₁,
      union_comm A₁ A₂ ▸ hAB, inter_comm A₁ A₂ ▸ hABi, ⟨hvA₁, hv_not⟩, Or.inr ⟨rfl, rfl⟩, hp, hn⟩,
    ⟨D₂, D₁, A₂, A₁, _, _, hD₂, hD₁, hdisj.symm, union_comm D₁ D₂ ▸ hcov, hfr₂, hfr₁,
      union_comm A₁ A₂ ▸ hAB, inter_comm A₁ A₂ ▸ hABi, ⟨hvA₁, hv_not⟩, Or.inl ⟨rfl, rfl⟩, hn, hp⟩,
    ⟨D₁, D₂, A₁, A₂, _, _, hD₁, hD₂, hdisj, hcov, hfr₁, hfr₂, hAB, hABi,
      ⟨hvA₂, hv_not⟩, Or.inl ⟨rfl, rfl⟩, hn, hp⟩,
    ⟨D₁, D₂, A₁, A₂, _, _, hD₁, hD₂, hdisj, hcov, hfr₁, hfr₂, hAB, hABi,
      ⟨hvA₂, hv_not⟩, Or.inr ⟨rfl, rfl⟩, hp, hn⟩]

/-- Cutting `D₂` along a second arc `η₂` from `0` to `v ∈ A₂ \ {u, 0}` disjoint from `η₁` away
from `0` splits `D₂ \ range η₂` into `E₁ ∪ E₂` with `range η₁ \ {u, 0} ⊆ B₁` and `I₂ ⊆ B₂`. -/
private lemma second_arc_split_frontier_D2 {s : ℝ} (hs : 0 < s) {u v : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (hv : v ∈ Metric.sphere (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    {D₁ D₂ A₁ A₂ I₁ I₂ : Set ℂ} (hD₁ : TauCeti.IsJordanDomain D₁) (hD₂ : TauCeti.IsJordanDomain D₂)
    (hdisj12 : Disjoint D₁ D₂) (η₁ : Path u 0) (hη₁_inj : Function.Injective η₁)
    (hη₁_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      η₁ t ∈ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (hcov12 : (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) \ range η₁ = D₁ ∪ D₂)
    (hfr₁ : frontier D₁ = range η₁ ∪ A₁) (hfr₂ : frontier D₂ = range η₁ ∪ A₂)
    (hAB : A₁ ∪ A₂ = frontier (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}))
    (hABi : A₁ ∩ A₂ = {u, 0}) (hvA₂ : v ∈ A₂ \ {u, 0})
    (hI_cases : (I₁ = Complex.ofReal '' Set.Ioo (-s) 0 ∧ I₂ = Complex.ofReal '' Set.Ioo 0 s) ∨
      (I₁ = Complex.ofReal '' Set.Ioo 0 s ∧ I₂ = Complex.ofReal '' Set.Ioo (-s) 0))
    (hI₁ : I₁ ⊆ A₁ \ {u, 0}) (hI₂ : I₂ ⊆ A₂ \ {u, 0})
    (η₂ : Path 0 v) (hη₂_inj : Function.Injective η₂)
    (hη₂_int_H : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      η₂ t ∈ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (hη₁₂_inter : range η₁ ∩ range η₂ = {0}) :
    (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η₂ t ∈ D₂) ∧
    ∃ E₁ E₂ B₁ B₂ : Set ℂ,
      TauCeti.IsJordanDomain E₁ ∧ TauCeti.IsJordanDomain E₂ ∧ Disjoint E₁ E₂ ∧
      D₂ \ range η₂ = E₁ ∪ E₂ ∧ frontier E₁ = range η₂ ∪ B₁ ∧ frontier E₂ = range η₂ ∪ B₂ ∧
      B₁ ∪ B₂ = frontier D₂ ∧ B₁ ∩ B₂ = {0, v} ∧
      range η₁ \ {u, 0} ⊆ B₁ \ {0, v} ∧ I₂ ⊆ B₂ \ {0, v} := by
  have hD₁_sub : D₁ ⊆ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im} := fun _ hz =>
    (hcov12.ge (Or.inl hz)).1
  have hD₂_sub : D₂ ⊆ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im} := fun _ hz =>
    (hcov12.ge (Or.inr hz)).1
  have hη₂_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η₂ t ∈ D₂ := by
    have hS₂_sub : η₂.extend '' Set.Ioo (0 : ℝ) 1 ⊆ D₁ ∪ D₂ := by
      rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
      let t' : unitInterval := ⟨θ, h0.le, h1.le⟩; rw [η₂.extend_extends' t', ← hcov12]
      exact ⟨hη₂_int_H t' (fun h => h0.ne' (congrArg Subtype.val h))
        (fun h => h1.ne (congrArg Subtype.val h)), fun hη₁ => h0.ne' (congrArg Subtype.val
        (hη₂_inj ((hη₁₂_inter.le ⟨hη₁, ⟨t', rfl⟩⟩).trans η₂.source.symm)))⟩
    rcases ((isConnected_Ioo zero_lt_one).image η₂.extend
        η₂.continuous_extend.continuousOn).isPreconnected.subset_or_subset hD₁.isOpen hD₂.isOpen
        hdisj12 hS₂_sub with hS₂_D₁ | hS₂_D₂
    · exfalso; have hv_cl : v ∈ closure D₁ := closure_mono hS₂_D₁
        (image_closure_subset_closure_image η₂.continuous_extend ⟨1, (closure_Ioo
          (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸ right_mem_Icc.mpr zero_le_one, η₂.extend_one⟩)
      rw [closure_eq_self_union_frontier, hfr₁] at hv_cl
      rcases hv_cl with hvD₁ | hvη₁ | hvA₁
      exacts [(Metric.mem_ball.mp (hD₁_sub hvD₁).1).ne (Metric.mem_sphere.mp hv.1),
        hvA₂.2 (Or.inr (hη₁₂_inter.le ⟨hvη₁, ⟨1, η₂.target⟩⟩)), hvA₂.2 (hABi.le ⟨hvA₁, hvA₂.1⟩)]
    · exact fun t ht0 ht1 => hS₂_D₂ ⟨(t : ℝ), ⟨lt_of_le_of_ne t.2.1 (fun h =>
        ht0 (Subtype.ext h.symm)), lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))⟩,
        η₂.extend_extends' t⟩
  refine ⟨hη₂_int, ?_⟩
  obtain ⟨hHJ, -, hHfr⟩ := isJordanDomain_halfDisc hs
  obtain ⟨E₁, E₂, B₁, B₂, hE₁, hE₂, hdisj, hcov, hfrE₁, hfrE₂, hB, hBi, hB₁c, hB₂c⟩ :=
    isJordanDomain_sdiff_range_path hD₂ (hfr₂ ▸ Or.inl ⟨1, η₁.target⟩) (hfr₂ ▸ Or.inr hvA₂.1)
      η₂ hη₂_inj hη₂_int
  have hη₂_ball : range η₂ \ {v} ⊆ Metric.ball (0 : ℂ) s := fun z ⟨hz, hzv⟩ =>
    if hz0 : z = 0 then hz0 ▸ Metric.mem_ball_self hs
    else (hD₂_sub (path_int_mem η₂ hη₂_int hz hz0 hzv)).1
  have hη₂_disj_B : ∀ {z}, z ∈ frontier D₂ → z ∉ ({0, v} : Set ℂ) → z ∉ range η₂ :=
    fun hz hzne hzη => (hD₂.isOpen.frontier_eq.subset hz).2
      (path_int_mem η₂ hη₂_int hzη (fun h => hzne (Or.inl h)) (fun h => hzne (Or.inr h)))
  have hη₁_sub : range η₁ \ {u, 0} ⊆ frontier D₂ \ {0, v} := fun z ⟨hzη, hzne⟩ =>
    ⟨hfr₂ ▸ Or.inl hzη, fun h => h.elim (fun hz0 => hzne (Or.inr hz0)) fun hzv =>
      (hHJ.isOpen.frontier_eq.subset (hAB ▸ Or.inr hvA₂.1)).2
        (hzv ▸ path_int_mem η₁ hη₁_int hzη (fun h => hzne (Or.inl h)) (fun h => hzne (Or.inr h)))⟩
  have hI₂_conn : IsPreconnected I₂ := by
    rcases hI_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ((isConnected_Ioo (by linarith)).image _
        Complex.continuous_ofReal.continuousOn).isPreconnected
  have hv_im_ne : v.im ≠ 0 := (show (0 : ℝ) < v.im from hv.2).ne'
  have hI₂_sub : I₂ ⊆ frontier D₂ \ {0, v} := fun z hz =>
    ⟨hfr₂ ▸ Or.inr (hI₂ hz).1, fun h => h.elim (fun hz0 => (hI₂ hz).2 (Or.inr hz0)) fun hzv => by
      rcases hI_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        (obtain ⟨t, _, rfl⟩ := hz; exact hv_im_ne (by simpa using congrArg Complex.im hzv.symm))⟩
  have hnot_both : ∀ {C E_o B_o : Set ℂ}, TauCeti.IsJordanDomain E_o →
      frontier E_o = range η₂ ∪ B_o → (C = B₁ ∧ B_o = B₂) ∨ (C = B₂ ∧ B_o = B₁) →
      range η₁ \ {u, 0} ⊆ C \ {0, v} → I₂ ⊆ C \ {0, v} → False :=
    fun {C E_o B_o} hEo hfre hc hηsub hIsub => by
    have hB_sub : B_o ⊆ frontier D₂ := by
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [exact hB ▸ subset_union_right; exact hB ▸ subset_union_left]
    have hBC : B_o ∩ C ⊆ {0, v} := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [h1 ▸ h2 ▸ inter_comm B₂ B₁ ▸ hBi.subset, h1 ▸ h2 ▸ hBi.subset]
    have hpair : ({v, (0 : ℂ)} : Set ℂ) = {0, v} := pair_comm v 0
    refine false_of_arc_subset_sphere hs hEo hfre (isCompact_range η₂.continuous).isClosed
      ⟨0, η₂.source⟩ (fun h => hv_im_ne (by simpa using congrArg Complex.im h.symm)) hη₂_ball
      (fun {z} hz hz0 hzv => hη₂_disj_B (hB_sub hz) fun h1 => h1.elim hz0 hzv)
      (by rw [hpair]; rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [exact hB₂c.nonempty; exact hB₁c.nonempty]) ?_
    rw [hpair]; intro z ⟨hzB, hzne⟩
    rcases hfr₂.subset (hB_sub hzB) with hzη | hzA₂
    · by_cases hzu : z = u; · exact hzu ▸ hu.1
      exact (hzne (hBC ⟨hzB, (hηsub ⟨hzη, fun h => h.elim hzu fun h0 =>
        hzne (Or.inl h0)⟩).1⟩)).elim
    · rcases hHfr.subset (hAB.subset (Or.inr hzA₂)) with ⟨hzcl, hzim⟩ | ⟨hzs, _⟩
      · have hbad : ∀ x : Set ℂ, x ⊆ A₁ \ {u, 0} → z ∈ x → False := fun x hx hzx =>
          (hABi.le ⟨(hx hzx).1, hzA₂⟩).elim (fun hzu => hu.2.ne' (hzu ▸ hzim))
            fun hz0 => hzne (Or.inl hz0)
        rcases closedBall_im_zero_trichotomy hs hzcl hzim with hzs | rfl | hz_neg | hz_pos
        exacts [hzs, absurd (Or.inl rfl) hzne,
          by rcases hI_cases with ⟨rfl, _⟩ | ⟨_, rfl⟩
             exacts [(hbad _ hI₁ hz_neg).elim, (hzne (hBC ⟨hzB, (hIsub hz_neg).1⟩)).elim],
          by rcases hI_cases with ⟨_, rfl⟩ | ⟨rfl, _⟩
             exacts [(hzne (hBC ⟨hzB, (hIsub hz_pos).1⟩)).elim, (hbad _ hI₁ hz_pos).elim]]
      · exact hzs
  rcases preconnected_subset_arc_or_arc hfrE₁ hfrE₂ hB hBi hη₂_disj_B
      (isPreconnected_path_interior η₁ hη₁_inj) hη₁_sub with h1 | h2 <;>
    rcases preconnected_subset_arc_or_arc hfrE₁ hfrE₂ hB hBi hη₂_disj_B hI₂_conn hI₂_sub with
      k1 | k2
  exacts [absurd k1 fun hk => hnot_both hE₂ hfrE₂ (Or.inl ⟨rfl, rfl⟩) h1 hk,
    ⟨E₁, E₂, B₁, B₂, hE₁, hE₂, hdisj, hcov, hfrE₁, hfrE₂, hB, hBi, h1, k2⟩,
    ⟨E₂, E₁, B₂, B₁, hE₂, hE₁, hdisj.symm, union_comm E₁ E₂ ▸ hcov, hfrE₂, hfrE₁,
      union_comm B₁ B₂ ▸ hB, inter_comm B₁ B₂ ▸ hBi, h2, k1⟩,
    absurd k2 fun hk => hnot_both hE₁ hfrE₁ (Or.inr ⟨rfl, rfl⟩) h2 hk]

/-- A connected set `X ⊆ ball 0 s` avoiding `Γ` maps under `φ` into `Ωc` or `(closure Ωc)ᶜ`. -/
private lemma image_sector_subset_or_compl_closure {Ωc : Set ℂ} (hΩc_open : IsOpen Ωc)
    {φ : ℂ → ℂ} {r₁ s : ℝ} (hsr : s ≤ r₁)
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r₁))
    (hφinj : InjOn φ (Metric.ball (0 : ℂ) r₁)) {Γ : Set ℂ}
    (hUsfr : (φ '' Metric.ball (0 : ℂ) s) ∩ frontier Ωc = φ '' (Γ ∩ Metric.ball (0 : ℂ) s))
    {X : Set ℂ} (hXc : IsConnected X) (hXb : X ⊆ Metric.ball (0 : ℂ) s) (hXΓ : Disjoint X Γ) :
    φ '' X ⊆ Ωc ∨ φ '' X ⊆ (closure Ωc)ᶜ := by
  have hdisj : Disjoint (φ '' X) (frontier Ωc) := disjoint_left.mpr fun _ ⟨w, hwX, hzw⟩ hfr => by
    obtain ⟨u, ⟨huΓ, huB⟩, hueq⟩ := hUsfr.subset ⟨⟨w, hXb hwX, hzw⟩, hfr⟩
    exact hXΓ.notMem_of_mem_left hwX ((hφinj (Metric.ball_subset_ball hsr huB)
      (Metric.ball_subset_ball hsr (hXb hwX)) (hueq.trans hzw.symm)) ▸ huΓ)
  simpa [hΩc_open.interior_eq] using ((hXc.image φ
    (hφd.continuousOn.mono (hXb.trans (Metric.ball_subset_ball hsr)))).isPreconnected
    ).subset_interior_or_subset_compl_closure hdisj

/-- When `Us ∩ V ⊆ φ '' X` for a connected sector `X ⊆ H` with `φ '' X ⊆ Ωc`, `Us ∩ V` equals
`φ '' X` and is connected. -/
private lemma isConnected_inter_of_subset_sector {Ω Ωc V : Set ℂ}
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ Ωc → (V ∩ A).Nonempty → A ⊆ V)
    {p : ℂ} (hpV : p ∈ frontier V) {φ : ℂ → ℂ} {r₁ s : ℝ} (hsr : s ≤ r₁)
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r₁))
    (hUso : IsOpen (φ '' Metric.ball (0 : ℂ) s)) (hpUs : p ∈ φ '' Metric.ball (0 : ℂ) s)
    (hUsΩ : (φ '' Metric.ball (0 : ℂ) s) ∩ Ω = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}))
    {X : Set ℂ} (hXc : IsConnected X) (hXH : X ⊆ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (hXΩc : φ '' X ⊆ Ωc) (hUVX : (φ '' Metric.ball (0 : ℂ) s) ∩ V ⊆ φ '' X) :
    IsConnected ((φ '' Metric.ball (0 : ℂ) s) ∩ V) := by
  have hX_conn : IsConnected (φ '' X) := hXc.image φ
    (hφd.continuousOn.mono ((hXH.trans inter_subset_left).trans (Metric.ball_subset_ball hsr)))
  obtain ⟨z₀, hz₀Us, hz₀V⟩ := mem_closure_iff.mp hpV.1 _ hUso hpUs
  have hX_V : φ '' X ⊆ V := hV_comp hX_conn (fun _ ⟨w, hw, hzw⟩ =>
    hzw ▸ ⟨(hUsΩ.ge ⟨w, hXH hw, rfl⟩).2, hXΩc ⟨w, hw, rfl⟩⟩) ⟨z₀, hz₀V, hUVX ⟨hz₀Us, hz₀V⟩⟩
  exact (Subset.antisymm hUVX fun _ ⟨w, hw, hzw⟩ =>
    ⟨hzw ▸ ⟨w, (hXH hw).1, rfl⟩, hX_V ⟨w, hw, hzw⟩⟩) ▸ hX_conn

/-- Disjoint open sets `X, Y ⊆ H_s` sharing a smooth boundary point `γ w₀` (`w₀ ∈ (-t₀, t₀)`) in an
open neighborhood `N` with `N \ γ '' (-t₀, t₀) ⊆ X ∪ Y` lie on opposite sides of `frontier Ωc`. -/
private lemma opposite_sides_across_arc {Ωc : Set ℂ} {φ ψ γ : ℂ → ℂ} {r₂ t₀ : ℝ} (ht₀r : t₀ ≤ r₂)
    {W₂ : Set ℂ} (hW₂Ωc : W₂ ∩ Ωc = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | 0 < w.im}))
    (hW₂ext : W₂ ∩ (closure Ωc)ᶜ = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | w.im < 0}))
    (hγd : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) t₀))
    (hγinj : InjOn γ (Metric.ball (0 : ℂ) t₀))
    (hφγ : ∀ w ∈ Metric.ball (0 : ℂ) t₀, φ (γ w) = ψ w)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo (-t₀) t₀)
    {X Y N : Set ℂ} (hXo : IsOpen X) (hYo : IsOpen Y) (hNo : IsOpen N)
    (hdisj : Disjoint X Y) (hγN : γ (w₀ : ℂ) ∈ N)
    (hNsub : N \ (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀)) ⊆ X ∪ Y)
    (hXY_disj : Disjoint (X ∪ Y) (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀)))
    (hXcl : γ (w₀ : ℂ) ∈ closure X) (hYcl : γ (w₀ : ℂ) ∈ closure Y)
    (hXside : φ '' X ⊆ Ωc ∨ φ '' X ⊆ (closure Ωc)ᶜ)
    (hYside : φ '' Y ⊆ Ωc ∨ φ '' Y ⊆ (closure Ωc)ᶜ) :
    (φ '' X ⊆ Ωc ∧ φ '' Y ⊆ (closure Ωc)ᶜ) ∨ (φ '' Y ⊆ Ωc ∧ φ '' X ⊆ (closure Ωc)ᶜ) := by
  have hw₀B : (w₀ : ℂ) ∈ Metric.ball (0 : ℂ) t₀ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hw₀
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (w₀ : ℂ) hw₀B
  obtain ⟨rN, hrN, hrN_sub⟩ := Metric.isOpen_iff.mp hNo (γ (w₀ : ℂ)) hγN
  obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.continuousAt_iff.mp
    (hγd.differentiableAt (Metric.isOpen_ball.mem_nhds hw₀B)).continuousAt rN hrN
  let η : ℝ := min η₁ η₂; have hη : 0 < η := lt_min hη₁ hη₂
  have hη_ball : Metric.ball (w₀ : ℂ) η ⊆ Metric.ball (0 : ℂ) t₀ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hη₁_sub
  have hη_N : γ '' Metric.ball (w₀ : ℂ) η ⊆ N := fun _ ⟨w, hw, hzw⟩ =>
    hzw ▸ hrN_sub (hη₂_sub ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _)))
  let Bup : Set ℂ := Metric.ball (w₀ : ℂ) η ∩ {w : ℂ | 0 < w.im}
  let Bdn : Set ℂ := Metric.ball (w₀ : ℂ) η ∩ {w : ℂ | w.im < 0}
  have hBmem : ∀ sgn : ℝ, |sgn| = 1 →
      (w₀ : ℂ) + ((sgn * (η / 2) : ℝ) : ℂ) * I ∈ Metric.ball (w₀ : ℂ) η := fun sgn hsgn => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, hsgn, one_mul, Complex.norm_I, mul_one, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  have hBup_conn : IsConnected Bup := ⟨⟨_, hBmem 1 abs_one, by simp [half_pos hη]⟩,
    ((convex_ball (w₀ : ℂ) η).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected⟩
  have hBdn_conn : IsConnected Bdn := ⟨⟨_, hBmem (-1) (by simp), by simp [half_pos hη]⟩,
    ((convex_ball (w₀ : ℂ) η).inter
      ((convex_Iio (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected⟩
  have hγ_disj_of : ∀ {B : Set ℂ}, B ⊆ Metric.ball (w₀ : ℂ) η → (∀ w ∈ B, w.im ≠ 0) →
      γ '' B ⊆ X ∪ Y := fun hB hBne _ ⟨w, hw, hzw⟩ =>
    hNsub ⟨hη_N ⟨w, hB hw, hzw⟩, fun ⟨_, ⟨t, ht, rfl⟩, hu_eq⟩ => hBne w hw (by
      rw [← hγinj (by rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_lt] : (t : ℂ) ∈ Metric.ball 0 t₀) (hη_ball (hB hw)) (hu_eq.trans hzw.symm)]; simp)⟩
  have hγ_open : IsOpen (γ '' Metric.ball (w₀ : ℂ) η) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      (hγd.mono hη_ball) (hγinj.mono hη_ball)
  have hmeet_of : ∀ {Z : Set ℂ}, Z ⊆ X ∪ Y → γ (w₀ : ℂ) ∈ closure Z →
      (Z ∩ γ '' Bup).Nonempty ∨ (Z ∩ γ '' Bdn).Nonempty := fun hZsub hZcl => by
    obtain ⟨_, ⟨w, hwB, rfl⟩, hzZ⟩ := mem_closure_iff.mp hZcl _ hγ_open
      ⟨(w₀ : ℂ), Metric.mem_ball_self hη, rfl⟩
    rcases lt_trichotomy w.im 0 with hlt | heq | hgt
    · exact Or.inr ⟨γ w, hzZ, w, ⟨hwB, hlt⟩, rfl⟩
    · exfalso; have hwB_t := hη_ball hwB
      have hwr : (w.re : ℂ) = w := Complex.ext rfl heq.symm
      rw [← hwr, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hwB_t
      exact hXY_disj.notMem_of_mem_left (hZsub hzZ)
        ⟨(w.re : ℂ), ⟨w.re, abs_lt.mp hwB_t, rfl⟩, by rw [hwr]⟩
    · exact Or.inl ⟨γ w, hzZ, w, ⟨hwB, hgt⟩, rfl⟩
  have hBup_Ωc : φ '' (γ '' Bup) ⊆ Ωc := fun _ ⟨_, ⟨w, hw, hgw⟩, hφz⟩ => hφz ▸ hgw ▸
    hφγ w (hη_ball hw.1) ▸
      (hW₂Ωc.ge ⟨w, ⟨Metric.ball_subset_ball ht₀r (hη_ball hw.1), hw.2⟩, rfl⟩).2
  have hBdn_ext : φ '' (γ '' Bdn) ⊆ (closure Ωc)ᶜ := fun _ ⟨_, ⟨w, hw, hgw⟩, hφz⟩ => hφz ▸
    hgw ▸ hφγ w (hη_ball hw.1) ▸
      (hW₂ext.ge ⟨w, ⟨Metric.ball_subset_ball ht₀r (hη_ball hw.1), hw.2⟩, rfl⟩).2
  have hdisj_Ωc : Disjoint Ωc (closure Ωc)ᶜ :=
    disjoint_left.mpr fun _ hz hnot => hnot (subset_closure hz)
  have hγBup_conn := hBup_conn.image γ (hγd.continuousOn.mono (inter_subset_left.trans hη_ball))
  have hγBdn_conn := hBdn_conn.image γ (hγd.continuousOn.mono (inter_subset_left.trans hη_ball))
  obtain ⟨w₁, hw₁⟩ := hγBup_conn.nonempty; obtain ⟨w₂, hw₂⟩ := hγBdn_conn.nonempty
  rcases hγBup_conn.isPreconnected.subset_or_subset hXo hYo hdisj
      (hγ_disj_of inter_subset_left fun (w : ℂ) hw => (show 0 < w.im from hw.2).ne') with
      hupX | hupY <;>
    rcases hγBdn_conn.isPreconnected.subset_or_subset hXo hYo hdisj
      (hγ_disj_of inter_subset_left fun (w : ℂ) hw => (show w.im < 0 from hw.2).ne) with
      hdnX | hdnY
  · exfalso; rcases hmeet_of subset_union_right hYcl with ⟨_, hzY, hzB⟩ | ⟨_, hzY, hzB⟩
    exacts [hdisj.notMem_of_mem_left (hupX hzB) hzY, hdisj.notMem_of_mem_left (hdnX hzB) hzY]
  · exact Or.inl ⟨hXside.resolve_right fun h =>
        hdisj_Ωc.notMem_of_mem_left (hBup_Ωc ⟨w₁, hw₁, rfl⟩) (h ⟨w₁, hupX hw₁, rfl⟩),
      hYside.resolve_left fun h =>
        hdisj_Ωc.notMem_of_mem_left (h ⟨w₂, hdnY hw₂, rfl⟩) (hBdn_ext ⟨w₂, hw₂, rfl⟩)⟩
  · exact Or.inr ⟨hYside.resolve_right fun h =>
        hdisj_Ωc.notMem_of_mem_left (hBup_Ωc ⟨w₁, hw₁, rfl⟩) (h ⟨w₁, hupY hw₁, rfl⟩),
      hXside.resolve_left fun h =>
        hdisj_Ωc.notMem_of_mem_left (h ⟨w₂, hdnX hw₂, rfl⟩) (hBdn_ext ⟨w₂, hw₂, rfl⟩)⟩
  · exfalso; rcases hmeet_of subset_union_left hXcl with ⟨_, hzX, hzB⟩ | ⟨_, hzX, hzB⟩
    exacts [hdisj.notMem_of_mem_left hzX (hupY hzB), hdisj.notMem_of_mem_left hzX (hdnY hzB)]

/-- Case 2 helper: when only one branch of `frontier Ωc` enters `H_s` along an injective arc `η`
from `0` to `q ∈ sphere 0 s ∩ {0 < im}`, the trace `U_s ∩ V` is connected. -/
private lemma isConnected_inter_of_one_cut {Ω Ωc V : Set ℂ}
    (hΩc_open : IsOpen Ωc) (hV_sub : V ⊆ Ω ∩ Ωc)
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ Ωc → (V ∩ A).Nonempty → A ⊆ V)
    {p : ℂ} (hpV : p ∈ frontier V) {φ ψ γ : ℂ → ℂ} {r₁ r₂ t₀ s : ℝ}
    (ht₀r : t₀ ≤ r₂) (hs0 : 0 < s) (hsr : s ≤ r₁)
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r₁))
    (hφinj : InjOn φ (Metric.ball (0 : ℂ) r₁))
    {W₂ : Set ℂ} (hW₂Ωc : W₂ ∩ Ωc = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | 0 < w.im}))
    (hW₂fr : W₂ ∩ frontier Ωc = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | w.im = 0}))
    (hW₂ext : W₂ ∩ (closure Ωc)ᶜ = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | w.im < 0}))
    (hγd : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) t₀))
    (hγinj : InjOn γ (Metric.ball (0 : ℂ) t₀))
    (hφγ : ∀ w ∈ Metric.ball (0 : ℂ) t₀, φ (γ w) = ψ w)
    (hUs_o : IsOpen (φ '' Metric.ball (0 : ℂ) s)) (hpUs : p ∈ φ '' Metric.ball (0 : ℂ) s)
    (hUsΩ : (φ '' Metric.ball (0 : ℂ) s) ∩ Ω = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}))
    (hUsfr : (φ '' Metric.ball (0 : ℂ) s) ∩ frontier Ωc =
      φ '' (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀) ∩ Metric.ball (0 : ℂ) s))
    {q : ℂ} (hq : q ∈ Metric.sphere (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (η : Path 0 q) (hη_inj : Function.Injective η)
    (hη_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      η t ∈ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
    (hη_sub : range η ⊆ γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀))
    {w₀ : ℝ} (hw₀ : w₀ ∈ Set.Ioo (-t₀) t₀) (hγw₀ : γ (w₀ : ℂ) ∈ range η \ {0, q})
    (hH_inter : (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) ∩
      γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀) ⊆ range η) :
    IsConnected ((φ '' Metric.ball (0 : ℂ) s) ∩ V) := by
  let H : Set ℂ := Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}
  obtain ⟨hHJ, -, hHfr⟩ := isJordanDomain_halfDisc hs0
  obtain ⟨D₁, D₂, _, _, hD₁, hD₂, hdisj, hcov, hfr₁, hfr₂, _, _, _, _⟩ :=
    isJordanDomain_sdiff_range_path hHJ (hHfr ▸ Or.inl ⟨Metric.mem_closedBall_self hs0.le, rfl⟩)
      (hHfr ▸ Or.inr ⟨hq.1, Set.mem_ofPred_eq ▸ (hq.2 : 0 < q.im).le⟩) η hη_inj hη_int
  have hD₁_DH : D₁ ⊆ H \ range η := fun _ hz => hcov.ge (Or.inl hz)
  have hD₂_DH : D₂ ⊆ H \ range η := fun _ hz => hcov.ge (Or.inr hz)
  have hdisj_γ : ∀ {D : Set ℂ}, D ⊆ H \ range η →
      Disjoint D (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀)) := fun hDH =>
    disjoint_left.mpr fun _ hz hu => (hDH hz).2 (hH_inter ⟨(hDH hz).1, hu⟩)
  have hside : ∀ {D : Set ℂ}, TauCeti.IsJordanDomain D → D ⊆ H \ range η →
      φ '' D ⊆ Ωc ∨ φ '' D ⊆ (closure Ωc)ᶜ := fun hD hDH =>
    image_sector_subset_or_compl_closure hΩc_open hsr hφd hφinj hUsfr hD.isConnected
      ((hDH.trans sdiff_subset).trans inter_subset_left) (hdisj_γ hDH)
  have hγw₀_H : γ (w₀ : ℂ) ∈ H := by
    obtain ⟨⟨t, ht⟩, hne⟩ := hγw₀
    exact ht ▸ hη_int t (fun h => hne (Or.inl (ht.symm.trans (h ▸ η.source))))
      (fun h => hne (Or.inr (ht.symm.trans (h ▸ η.target))))
  have hopp := opposite_sides_across_arc ht₀r hW₂Ωc hW₂ext hγd hγinj hφγ hw₀ hD₁.isOpen
    hD₂.isOpen hHJ.isOpen hdisj hγw₀_H (fun _ ⟨hzH, hznot⟩ => hcov.subset ⟨hzH, fun h =>
      hznot (hη_sub h)⟩) (hdisj_γ (union_subset hD₁_DH hD₂_DH))
    (frontier_subset_closure (hfr₁ ▸ Or.inl hγw₀.1))
    (frontier_subset_closure (hfr₂ ▸ Or.inl hγw₀.1)) (hside hD₁ hD₁_DH) (hside hD₂ hD₂_DH)
  have hUV_clean : ∀ z ∈ (φ '' Metric.ball (0 : ℂ) s) ∩ V, ∃ w ∈ D₁ ∪ D₂, φ w = z :=
    fun z ⟨hzUs, hzV⟩ => by
      obtain ⟨w, hwH, rfl⟩ := hUsΩ.subset ⟨hzUs, (hV_sub hzV).1⟩
      refine ⟨w, hcov.subset ⟨hwH, fun hwη => ?_⟩, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hη_sub hwη
      have huB : (u : ℂ) ∈ Metric.ball (0 : ℂ) t₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hu
      exact (hΩc_open.frontier_eq.subset (hφγ _ huB ▸
        (hW₂fr.ge ⟨(u : ℂ), ⟨Metric.ball_subset_ball ht₀r huB, by simp⟩, rfl⟩).2)).2
        (hV_sub hzV).2
  have hpick : ∀ {D₁' D₂' : Set ℂ}, D₁' ⊆ H \ range η → φ '' D₁' ⊆ Ωc →
      φ '' D₂' ⊆ (closure Ωc)ᶜ → (∀ z ∈ (φ '' Metric.ball (0 : ℂ) s) ∩ V, ∃ w ∈ D₁' ∪ D₂',
        φ w = z) →
      IsConnected D₁' → IsConnected ((φ '' Metric.ball (0 : ℂ) s) ∩ V) :=
    fun h1H h1Ω h2c hcl h1c => isConnected_inter_of_subset_sector hV_comp hpV hsr hφd hUs_o hpUs
      hUsΩ h1c (h1H.trans sdiff_subset) h1Ω fun z hz => (hcl z hz).elim fun w ⟨hw, heq⟩ =>
        hw.elim (fun hw1 => ⟨w, hw1, heq⟩)
          fun hw2 => absurd (subset_closure (hV_sub hz.2).2) (h2c ⟨w, hw2, heq⟩)
  rcases hopp with ⟨h1, h2⟩ | ⟨h2, h1⟩
  exacts [hpick hD₁_DH h1 h2 hUV_clean hD₁.isConnected,
    hpick hD₂_DH h2 h1 (fun z hz => (hUV_clean z hz).imp fun _ ⟨hw, heq⟩ => ⟨hw.symm, heq⟩)
      hD₂.isConnected]

/-- Unique crossing times `tm ∈ (-t₀, 0)` and `tp ∈ (0, t₀)` with `‖γ t‖ < s ↔ t ∈ (tm, tp)`. -/
private lemma exists_ball_crossing_times {γ : ℂ → ℂ} {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : 0 < s)
    (hγ_cont : ContinuousOn (fun t : ℝ => γ (t : ℂ)) (Set.Icc (-t₀) t₀)) (hγ0 : γ 0 = 0)
    (hanti : StrictAntiOn (fun t : ℝ => ‖γ (t : ℂ)‖) (Set.Icc (-t₀) 0))
    (hmono : StrictMonoOn (fun t : ℝ => ‖γ (t : ℂ)‖) (Set.Icc 0 t₀))
    (hs_lt1 : s < ‖γ ((-t₀ : ℝ) : ℂ)‖) (hs_lt2 : s < ‖γ (t₀ : ℂ)‖) :
    ∃ tm tp : ℝ, tm ∈ Set.Ioo (-t₀) 0 ∧ tp ∈ Set.Ioo 0 t₀ ∧
      ‖γ (tm : ℂ)‖ = s ∧ ‖γ (tp : ℂ)‖ = s ∧
      ∀ t ∈ Set.Ioo (-t₀) t₀, (‖γ (t : ℂ)‖ < s ↔ t ∈ Set.Ioo tm tp) ∧
        (t ∈ Set.Icc tm tp → ‖γ (t : ℂ)‖ ≤ s) := by
  let fn : ℝ → ℝ := fun t => ‖γ (t : ℂ)‖
  have hfn_cont : ContinuousOn fn (Set.Icc (-t₀) t₀) := continuous_norm.comp_continuousOn hγ_cont
  obtain ⟨tp, htp_m, htp_eq⟩ := intermediate_value_Icc ht₀.le
    (hfn_cont.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr ht₀.le)))
    ⟨by simp [fn, hγ0, hs.le], hs_lt2.le⟩
  obtain ⟨tm, htm_m, htm_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr ht₀.le)
    (hfn_cont.mono (Set.Icc_subset_Icc_right ht₀.le)) ⟨by simp [fn, hγ0, hs.le], hs_lt1.le⟩
  have htp_oo : tp ∈ Set.Ioo 0 t₀ :=
    ⟨htp_m.1.lt_of_ne' fun h => by
       have h0 : fn 0 = s := by rw [← h]; exact htp_eq
       simp only [fn, Complex.ofReal_zero, hγ0, norm_zero] at h0
       exact hs.ne h0,
     htp_m.2.lt_of_ne fun h => by linarith [h ▸ htp_eq]⟩
  have htm_oo : tm ∈ Set.Ioo (-t₀) 0 :=
    ⟨htm_m.1.lt_of_ne' fun h => by linarith [h ▸ htm_eq],
     htm_m.2.lt_of_ne fun h => by
       have h0 : fn 0 = s := by rw [← h]; exact htm_eq
       simp only [fn, Complex.ofReal_zero, hγ0, norm_zero] at h0
       exact hs.ne h0⟩
  refine ⟨tm, tp, htm_oo, htp_oo, htm_eq, htp_eq, fun t ht => ⟨⟨fun hlt => ?_, ?_⟩, ?_⟩⟩
  · rcases le_total t 0 with ht0 | ht0
    · exact ⟨by_contra fun hle => by
        linarith [hanti.antitoneOn ⟨ht.1.le, ht0⟩ htm_m (not_lt.mp hle)], ht0.trans_lt htp_oo.1⟩
    · exact ⟨htm_oo.2.trans_le ht0, by_contra fun hle => by
        linarith [hmono.monotoneOn htp_m ⟨ht0, ht.2.le⟩ (not_lt.mp hle)]⟩
  · rintro ⟨ht1, ht2⟩; rcases le_total t 0 with ht0 | ht0
    exacts [(hanti htm_m ⟨ht.1.le, ht0⟩ ht1).trans_eq htm_eq,
      (hmono ⟨ht0, ht.2.le⟩ htp_m ht2).trans_eq htp_eq]
  · rintro ⟨ht1, ht2⟩; rcases le_total t 0 with ht0 | ht0
    exacts [(hanti.antitoneOn htm_m ⟨ht.1.le, ht0⟩ ht1).trans_eq htm_eq,
      (hmono.monotoneOn ⟨ht0, ht.2.le⟩ htp_m ht2).trans_eq htp_eq]

/-- Crossing ray path `0 → γ c` (`c = tm` or `c = tp`) from `hcross` and sign hypothesis on the
branch `(0, c)` / `(c, 0)`. -/
private lemma exists_gamma_ray_branch {γ : ℂ → ℂ} {t₀ s tm tp c : ℝ}
    (hγd : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) t₀))
    (hγinj : InjOn γ (Metric.ball (0 : ℂ) t₀)) (hγ0 : γ 0 = 0)
    (hcross : ∀ t ∈ Set.Ioo (-t₀) t₀, (‖γ (t : ℂ)‖ < s ↔ t ∈ Set.Ioo tm tp) ∧
      (t ∈ Set.Icc tm tp → ‖γ (t : ℂ)‖ ≤ s))
    (hc_oo : c ∈ Set.Ioo (-t₀) t₀) (hc_ne : c ≠ 0) (hc_norm : ‖γ (c : ℂ)‖ = s)
    (hc_ball : ∀ θ : ℝ, 0 < θ → θ < 1 → θ * c ∈ Set.Ioo tm tp)
    (hc_im : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 0 < (γ (((θ * c : ℝ) : ℂ))).im) :
    let q : ℂ := γ (c : ℂ)
    q ∈ Metric.sphere (0 : ℂ) s ∩ {w : ℂ | 0 < w.im} ∧
      ∃ η : Path 0 q, Function.Injective η ∧
        (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
          η t ∈ Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}) ∧
        range η ⊆ γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀) ∧
        c / 2 ∈ Set.Ioo (-t₀) t₀ ∧ γ ((c / 2 : ℝ) : ℂ) ∈ range η \ {0, q} ∧
        (∀ t : unitInterval, η t = γ ((((t : ℝ) * c : ℝ) : ℂ))) ∧
        (∀ t : ℝ, 0 ≤ t * c → t * c ≤ c * c → γ (t : ℂ) ∈ range η) := by
  let q : ℂ := γ (c : ℂ)
  have hmul_oo : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ * c ∈ Set.Ioo (-t₀) t₀ := fun θ hθ0 hθ1 => by
    rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_nonneg hθ0]
    exact (mul_le_of_le_one_left (abs_nonneg c) hθ1).trans_lt (abs_lt.mpr hc_oo)
  have hmul_ball : ∀ t : unitInterval, (((t : ℝ) * c : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) t₀ := fun t =>
    by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
       exact hmul_oo t.1 t.2.1 t.2.2
  let η : Path 0 q :=
    { toFun := fun t : unitInterval => γ ((((t : ℝ) * c : ℝ) : ℂ))
      continuous_toFun := hγd.continuousOn.comp_continuous
        (Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)) hmul_ball
      source' := by simp [hγ0]
      target' := by simp [q] }
  have hη_inj : Function.Injective η := fun t₁ t₂ heq => Subtype.ext (mul_right_cancel₀ hc_ne
    (Complex.ofReal_injective (hγinj (hmul_ball t₁) (hmul_ball t₂) heq)))
  refine ⟨⟨by simpa [Metric.mem_sphere, dist_zero_right] using hc_norm,
      by simpa [q] using hc_im 1 zero_lt_one le_rfl⟩, η, hη_inj, fun t ht0 ht1 => by
      have h0 : 0 < (t : ℝ) := t.2.1.lt_of_ne' fun h => ht0 (Subtype.ext h)
      have h1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => ht1 (Subtype.ext h)
      exact ⟨by simpa [η, Metric.mem_ball, dist_zero_right] using
          (hcross _ (hmul_oo t.1 h0.le h1.le)).1.mpr (hc_ball t.1 h0 h1), hc_im t.1 h0 h1.le⟩,
    fun _ ⟨t, ht⟩ => ht ▸ ⟨_, ⟨(t : ℝ) * c, hmul_oo t.1 t.2.1 t.2.2, rfl⟩, rfl⟩,
    by simpa [div_eq_inv_mul] using hmul_oo (1 / 2) (by norm_num) (by norm_num), by
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have h1 : γ ((c / 2 : ℝ) : ℂ) = η half := by simp [η, half]; ring_nf
      refine ⟨⟨half, h1.symm⟩, ?_⟩; rw [h1]; rintro (h | h)
      exacts [absurd (hη_inj (h.trans η.source.symm)) (by simp [half, Subtype.ext_iff]),
        absurd (hη_inj (h.trans η.target.symm)) (by simp [half, Subtype.ext_iff])],
    fun _ => rfl, fun t h0 h1 => by
      have hdiv : t / c = (t * c) / (c * c) := (mul_div_mul_right t c hc_ne).symm
      exact ⟨⟨t / c, hdiv ▸ div_nonneg h0 (mul_self_nonneg c),
        hdiv ▸ (div_le_one (mul_self_pos.mpr hc_ne)).mpr h1⟩,
        congrArg (fun r : ℝ => γ (r : ℂ)) (div_mul_cancel₀ t hc_ne)⟩⟩

/-- Logarithmic-gluing contradiction: if `[-r₁, r₁] × [-δ₁, δ₁]` has its top edge in `H_s` and its
lower three-sided boundary `B_bot` avoiding `frontier Ωc`, its top corners cannot both belong to a
connected component `V ⊆ Ω ∩ Ωc` while `p = φ 0 ∉ Ω ∪ Ωc`. -/
private lemma rectangle_logarithm_contradiction {Ω Ωc V : Set ℂ} {p : ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩc : TauCeti.IsJordanDomain Ωc)
    (hVo : IsOpen V) (hVc : IsConnected V) (hV_sub : V ⊆ Ω ∩ Ωc)
    {φ : ℂ → ℂ} {r_chart s r₁ δ₁ : ℝ} (hsr : s ≤ r_chart)
    (hr₁ : 0 < r₁) (hδ₁ : 0 < δ₁) (hrδ : r₁ + δ₁ < s)
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r_chart))
    (hφinj : InjOn φ (Metric.ball (0 : ℂ) r_chart)) (hφ0 : φ 0 = p)
    (hpΩ : p ∉ Ω) (hpΩc : p ∉ Ωc)
    (hUsΩ : (φ '' Metric.ball (0 : ℂ) s) ∩ Ω = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}))
    (hB_disj : ∀ w : ℂ, ((w.re = -r₁ ∧ w.im ∈ Set.Icc (-δ₁) δ₁) ∨
      (w.re ∈ Set.Icc (-r₁) r₁ ∧ w.im = -δ₁) ∨ (w.re = r₁ ∧ w.im ∈ Set.Icc (-δ₁) δ₁)) →
      φ w ∉ frontier Ωc)
    (hxL : φ ((-r₁ : ℂ) + (δ₁ : ℂ) * I) ∈ V)
    (hxR : φ ((r₁ : ℂ) + (δ₁ : ℂ) * I) ∈ V) : False := by
  let box : Set ℂ := {w : ℂ | w.re ∈ Set.Ioo (-r₁) r₁ ∧ w.im ∈ Set.Ioo (-δ₁) δ₁}
  let closedBox : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-r₁) r₁ ∧ w.im ∈ Set.Icc (-δ₁) δ₁}
  let T_top : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-r₁) r₁ ∧ w.im = δ₁}
  let S₁ : Set ℂ := {w : ℂ | w.re = -r₁ ∧ w.im ∈ Set.Icc (-δ₁) δ₁}
  let S₂ : Set ℂ := {w : ℂ | w.re ∈ Set.Icc (-r₁) r₁ ∧ w.im = -δ₁}
  let S₃ : Set ℂ := {w : ℂ | w.re = r₁ ∧ w.im ∈ Set.Icc (-δ₁) δ₁}
  let B_bot : Set ℂ := S₁ ∪ S₂ ∪ S₃
  have hbox_open : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have h0_box : (0 : ℂ) ∈ box := ⟨⟨neg_lt_zero.mpr hr₁, hr₁⟩, ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩⟩
  have hclosedBox_sub : closedBox ⊆ Metric.ball (0 : ℂ) s := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt
      (by have := abs_le.mpr hw.1; have := abs_le.mpr hw.2; linarith)
  have hBoxJ : TauCeti.IsJordanDomain box := TauCeti.isJordanDomain_of_convex
    (((convex_Ioo (-r₁) r₁).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-δ₁) δ₁).linear_preimage Complex.imLm)) hbox_open ⟨0, h0_box⟩
    (Metric.isBounded_ball.subset fun _ hw =>
      hclosedBox_sub ⟨Set.Ioo_subset_Icc_self hw.1, Set.Ioo_subset_Icc_self hw.2⟩)
  have hbox_cl : closure box = closedBox := by
    let e := Complex.equivRealProdCLM.toHomeomorph
    change closure (e ⁻¹' (Set.Ioo (-r₁) r₁ ×ˢ Set.Ioo (-δ₁) δ₁)) = closedBox
    rw [← e.preimage_closure, closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by linarith)]
    rfl
  have hbox_fr : frontier box = T_top ∪ B_bot := by
    rw [hbox_open.frontier_eq, hbox_cl]; ext w
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo,
      closedBox, box, T_top, B_bot, S₁, S₂, S₃]
    refine ⟨fun ⟨⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩, hnot⟩ => ?_, fun h => ?_⟩
    · by_cases hre : w.re = -r₁ ∨ w.re = r₁
      · exact hre.elim (fun h => Or.inr (Or.inl (Or.inl ⟨h, hi1, hi2⟩)))
          fun h => Or.inr (Or.inr ⟨h, hi1, hi2⟩)
      · push Not at hre; by_cases him : w.im = δ₁
        · exact Or.inl ⟨⟨hr1, hr2⟩, him⟩
        · exact Or.inr (Or.inl (Or.inr ⟨⟨hr1, hr2⟩, by_contra fun hne => hnot ⟨⟨hr1.lt_of_ne'
            hre.1, hr2.lt_of_ne hre.2⟩, hi1.lt_of_ne' fun h => hne h, hi2.lt_of_ne him⟩⟩))
    · rcases h with ⟨hre, him⟩ | ((⟨hre, hi⟩ | ⟨hre, him⟩) | ⟨hre, hi⟩)
      exacts [⟨⟨hre, ⟨by linarith, him.le⟩⟩, fun h => by linarith [h.2.2]⟩,
        ⟨⟨⟨hre.ge, by linarith⟩, hi⟩, fun h => by linarith [h.1.1]⟩,
        ⟨⟨hre, ⟨him.ge, by linarith⟩⟩, fun h => by linarith [h.2.1]⟩,
        ⟨⟨⟨by linarith, hre.le⟩, hi⟩, fun h => by linarith [h.1.2]⟩]
  have hTB_inter : T_top ∩ B_bot = {(-r₁ : ℂ) + (δ₁ : ℂ) * I, (r₁ : ℂ) + (δ₁ : ℂ) * I} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff, T_top, B_bot, S₁, S₂, S₃]
    refine ⟨fun ⟨⟨_, him⟩, hB⟩ => ?_, fun h => ?_⟩
    · rcases hB with (⟨hwre, _⟩ | ⟨_, hwim⟩) | ⟨hwre, _⟩
      exacts [Or.inl (Complex.ext (by simp [hwre]) (by simp [him])), by linarith,
        Or.inr (Complex.ext (by simp [hwre]) (by simp [him]))]
    · rcases h with rfl | rfl
      exacts [⟨⟨⟨by simp, by simp; linarith⟩, by simp⟩,
          Or.inl (Or.inl ⟨by simp, by simp [hδ₁.le]⟩)⟩,
        ⟨⟨⟨by simp; linarith, by simp⟩, by simp⟩, Or.inr ⟨by simp, by simp [hδ₁.le]⟩⟩]
  have hseg_cl : ∀ {P Q : ℝ → Prop}, IsClosed {x : ℝ | P x} → IsClosed {y : ℝ | Q y} →
      IsClosed {w : ℂ | P w.re ∧ Q w.im} := fun hP hQ =>
    (hP.preimage Complex.continuous_re).inter (hQ.preimage Complex.continuous_im)
  have hT_cpt : IsCompact T_top := hBoxJ.isJordanCurve_frontier.isCompact.of_isClosed_subset
    (hseg_cl isClosed_Icc (isClosed_singleton (x := δ₁))) (hbox_fr ▸ subset_union_left)
  have hB_cpt : IsCompact B_bot := hBoxJ.isJordanCurve_frontier.isCompact.of_isClosed_subset
    (((hseg_cl (isClosed_singleton (x := -r₁)) isClosed_Icc).union
      (hseg_cl isClosed_Icc (isClosed_singleton (x := -δ₁)))).union
      (hseg_cl (isClosed_singleton (x := r₁)) isClosed_Icc)) (hbox_fr ▸ subset_union_right)
  have hcl_sub_chart : closure box ⊆ Metric.ball (0 : ℂ) r_chart :=
    hbox_cl.le.trans (hclosedBox_sub.trans (Metric.ball_subset_ball hsr))
  have hbox_sub_chart : box ⊆ Metric.ball (0 : ℂ) r_chart := subset_closure.trans hcl_sub_chart
  have hTΩ : φ '' T_top ⊆ Ω := fun _ ⟨w, hw, hzw⟩ => hzw ▸ (hUsΩ.ge ⟨w, ⟨hclosedBox_sub
    ⟨hw.1, by simp [hw.2, hδ₁.le]⟩, by simp [hw.2, hδ₁]⟩, rfl⟩).2
  have hBΩc : φ '' B_bot ⊆ Ωc := by
    have hpre_rect : ∀ {A B : Set ℝ}, Convex ℝ A → Convex ℝ B →
        IsPreconnected {w : ℂ | w.re ∈ A ∧ w.im ∈ B} := fun hA hB =>
      ((hA.linear_preimage Complex.reLm).inter (hB.linear_preimage Complex.imLm)).isPreconnected
    have hm₁ : ((-r₁ : ℂ) - (δ₁ : ℂ) * I) ∈ S₁ ∩ S₂ :=
      ⟨⟨by simp, by simp [hδ₁.le]⟩, ⟨⟨by simp, by simp; linarith⟩, by simp⟩⟩
    have hm₂ : ((r₁ : ℂ) - (δ₁ : ℂ) * I) ∈ (S₁ ∪ S₂) ∩ S₃ :=
      ⟨Or.inr ⟨⟨by simp; linarith, by simp⟩, by simp⟩, ⟨by simp, by simp [hδ₁.le]⟩⟩
    have hB_pre : IsPreconnected (φ '' B_bot) :=
      (((hpre_rect (convex_singleton (-r₁)) (convex_Icc (-δ₁) δ₁)).union' ⟨_, hm₁⟩
        (hpre_rect (convex_Icc (-r₁) r₁) (convex_singleton (-δ₁)))).union' ⟨_, hm₂⟩
        (hpre_rect (convex_singleton r₁) (convex_Icc (-δ₁) δ₁))).image φ (hφd.continuousOn.mono
          (((hbox_fr ▸ subset_union_right).trans frontier_subset_closure).trans hcl_sub_chart))
    have hdisj : Disjoint (φ '' B_bot) (frontier Ωc) := disjoint_left.mpr fun _ ⟨w, hw, hzw⟩ hfr =>
      hB_disj w (hw.elim (·.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)) (hzw ▸ hfr)
    exact (hB_pre.subset_interior_or_subset_compl_closure hdisj).elim
      (hΩc.isOpen.interior_eq ▸ ·) fun h => absurd (subset_closure (hV_sub hxL).2)
        (h ⟨(-r₁ : ℂ) + (δ₁ : ℂ) * I, Or.inl (Or.inl ⟨by simp, by simp [hδ₁.le]⟩), rfl⟩)
  have hfr_eq : φ '' frontier box = frontier (φ '' box) :=
    TauCeti.image_frontier_eq_frontier_image hbox_open hBoxJ.isBounded (hφd.mono hbox_sub_chart)
      (hφinj.mono hbox_sub_chart) (hφd.continuousOn.mono hcl_sub_chart) fun _ _ => rfl
  have hφbox_J : TauCeti.IsJordanCurve (frontier (φ '' box)) := hfr_eq ▸
    hBoxJ.isJordanCurve_frontier.image
      (hφd.continuousOn.mono (frontier_subset_closure.trans hcl_sub_chart))
      (hφinj.mono (frontier_subset_closure.trans hcl_sub_chart))
  have hp_fill : p ∈ TauCeti.filledHull (φ '' (T_top ∪ B_bot)) := by
    rw [← hbox_fr, hfr_eq]; have hmem : p ∈ φ '' box := ⟨0, h0_box, hφ0⟩
    rw [hφbox_J.eq_filledHull_sdiff_of_isOpen_of_isBounded
      (TauCeti.isOpen_image_of_differentiableOn_of_injOn hbox_open (hφd.mono hbox_sub_chart)
        (hφinj.mono hbox_sub_chart))
      ((hBoxJ.isCompact_closure.image_of_continuousOn
        (hφd.continuousOn.mono hcl_sub_chart)).isBounded.subset (image_mono subset_closure))]
      at hmem
    exact hmem.1
  obtain ⟨α, hα⟩ := (hVo.isConnected_iff_isPathConnected.mp hVc).joinedIn _ hxL _ hxR
  have hK_cpt : ∀ {S : Set ℂ}, IsCompact S → S ⊆ frontier box → IsCompact (range α ∪ φ '' S) :=
    fun hSc hSfr => (isCompact_range α.continuous).union (hSc.image_of_continuousOn
      (hφd.continuousOn.mono ((hSfr.trans frontier_subset_closure).trans hcl_sub_chart)))
  have hK₁_cpt := hK_cpt hT_cpt (hbox_fr ▸ subset_union_left)
  have hK₂_cpt := hK_cpt hB_cpt (hbox_fr ▸ subset_union_right)
  have hlog_of : ∀ {D K : Set ℂ}, TauCeti.IsJordanDomain D → p ∉ D → IsCompact K → K ⊆ D →
      TauCeti.HasContinuousLogOn (fun z => z - p) K := fun hD hpD hKc hKD =>
    (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hKc.isClosed hKc.isBounded).mpr fun h =>
      hpD (hD.isSimplyConnected.filledHull_subset hD.isOpen (TauCeti.filledHull_mono hKD h))
  have hK_inter : (range α ∪ φ '' T_top) ∩ (range α ∪ φ '' B_bot) = range α := Subset.antisymm
    (fun z hz => by rcases hz with ⟨hαz | ⟨w₁, hw₁, rfl⟩, hαz | ⟨w₂, hw₂, hw_eq⟩⟩
                    exacts [hαz, hαz, hαz, by
                      have hTB_sub := (hbox_fr ▸ frontier_subset_closure).trans hcl_sub_chart
                      have hmem : w₁ ∈ T_top ∩ B_bot :=
                        ⟨hw₁, hφinj (hTB_sub (Or.inr hw₂)) (hTB_sub (Or.inl hw₁)) hw_eq ▸ hw₂⟩
                      rw [hTB_inter] at hmem; rcases hmem with rfl | rfl
                      exacts [⟨0, α.source⟩, ⟨1, α.target⟩]])
    (subset_inter subset_union_left subset_union_left)
  have hlog_fr : TauCeti.HasContinuousLogOn (fun z => z - p) (φ '' (T_top ∪ B_bot)) :=
    ((hlog_of hΩ hpΩ hK₁_cpt (union_subset (fun _ ⟨t, ht⟩ => ht ▸ (hV_sub (hα t)).1) hTΩ)).union
      hK₁_cpt.isClosed hK₂_cpt.isClosed
      (by rw [hK_inter]; exact (isConnected_range α.continuous).isPreconnected)
      (hlog_of hΩc hpΩc hK₂_cpt
        (union_subset (fun _ ⟨t, ht⟩ => ht ▸ (hV_sub (hα t)).2) hBΩc))).mono
      fun z hz => by rw [image_union] at hz; exact hz.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr)
  have hfr_cpt : IsCompact (φ '' (T_top ∪ B_bot)) :=
    (hT_cpt.union hB_cpt).image_of_continuousOn (hφd.continuousOn.mono
      ((hbox_fr ▸ frontier_subset_closure).trans hcl_sub_chart))
  exact ((TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull
    hfr_cpt.isClosed hfr_cpt.isBounded).mp hlog_fr) hp_fill

/-- Case 1 (`(pos, pos)`): when both branches `Ico tm 0` and `Ioc 0 tp` of `γ` enter `H_s`, cutting
along both arcs and applying `rectangle_logarithm_contradiction` shows `U_s ∩ V` is connected. -/
private lemma isConnected_inter_of_two_cuts {Ω Ωc V : Set ℂ} {p : ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩc : TauCeti.IsJordanDomain Ωc)
    (hVo : IsOpen V) (hVc : IsConnected V) (hV_sub : V ⊆ Ω ∩ Ωc)
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ Ωc → (V ∩ A).Nonempty → A ⊆ V)
    (hpV : p ∈ frontier V) (hpΩ : p ∈ frontier Ω) (hpΩc : p ∈ frontier Ωc)
    {φ ψ γ : ℂ → ℂ} {r₁ r₂ t₀ s tm tp : ℝ}
    (ht₀ : 0 < t₀) (ht₀r : t₀ ≤ r₂) (hs0 : 0 < s) (hsr : s ≤ r₁)
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r₁))
    (hφinj : InjOn φ (Metric.ball (0 : ℂ) r₁)) (hφ0 : φ 0 = p)
    {W₂ : Set ℂ} (hW₂Ωc : W₂ ∩ Ωc = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | 0 < w.im}))
    (hW₂fr : W₂ ∩ frontier Ωc = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | w.im = 0}))
    (hW₂ext : W₂ ∩ (closure Ωc)ᶜ = ψ '' (Metric.ball (0 : ℂ) r₂ ∩ {w : ℂ | w.im < 0}))
    (hγd : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) t₀))
    (hγinj : InjOn γ (Metric.ball (0 : ℂ) t₀)) (hγ0 : γ 0 = 0)
    (hφγ : ∀ w ∈ Metric.ball (0 : ℂ) t₀, φ (γ w) = ψ w)
    (hUso : IsOpen (φ '' Metric.ball (0 : ℂ) s)) (hpUs : p ∈ φ '' Metric.ball (0 : ℂ) s)
    (hUsΩ : (φ '' Metric.ball (0 : ℂ) s) ∩ Ω = φ '' (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}))
    (hUsfr : (φ '' Metric.ball (0 : ℂ) s) ∩ frontier Ωc =
      φ '' (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀) ∩ Metric.ball (0 : ℂ) s))
    (htm_mem : tm ∈ Set.Ioo (-t₀) 0) (htp_mem : tp ∈ Set.Ioo 0 t₀)
    (htm_eq : ‖γ (tm : ℂ)‖ = s) (htp_eq : ‖γ (tp : ℂ)‖ = s)
    (hcross : ∀ t ∈ Set.Ioo (-t₀) t₀, (‖γ (t : ℂ)‖ < s ↔ t ∈ Set.Ioo tm tp) ∧
      (t ∈ Set.Icc tm tp → ‖γ (t : ℂ)‖ ≤ s))
    (hposL : ∀ t ∈ Set.Ico tm 0, 0 < (γ (t : ℂ)).im)
    (hposR : ∀ t ∈ Set.Ioc 0 tp, 0 < (γ (t : ℂ)).im) :
    IsConnected ((φ '' Metric.ball (0 : ℂ) s) ∩ V) := by
  let Us : Set ℂ := φ '' Metric.ball (0 : ℂ) s
  let H : Set ℂ := Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im}
  have htm_neg : tm < 0 := htm_mem.2; have htp_pos : 0 < tp := htp_mem.1
  obtain ⟨hu, η₁₀, hη₁₀_inj, hη₁₀_int, hη₁₀_sub, hmidL_oo, hmidL_mem, hη₁₀_eq, hη₁₀_mem⟩ :=
    exists_gamma_ray_branch hγd hγinj hγ0 hcross ⟨htm_mem.1, htm_neg.trans ht₀⟩
      htm_neg.ne htm_eq (fun θ h0 _ => ⟨by nlinarith [htm_neg],
        (mul_neg_of_pos_of_neg h0 htm_neg).trans htp_pos⟩)
      fun θ h0 _ => hposL _ ⟨by nlinarith [htm_neg], mul_neg_of_pos_of_neg h0 htm_neg⟩
  obtain ⟨hv, η₂, hη₂_inj, hη₂_int_H, hη₂_sub, hmidR_oo, hmidR_mem, hη₂_eq, hη₂_mem⟩ :=
    exists_gamma_ray_branch hγd hγinj hγ0 hcross
      ⟨(neg_lt_zero.mpr ht₀).trans htp_pos, htp_mem.2⟩ htp_pos.ne' htp_eq
      (fun θ h0 _ => ⟨htm_neg.trans (mul_pos h0 htp_pos), by nlinarith [htp_pos]⟩)
      fun θ h0 _ => hposR _ ⟨mul_pos h0 htp_pos, by nlinarith [htp_pos]⟩
  let u : ℂ := γ (tm : ℂ); let v : ℂ := γ (tp : ℂ); let η₁ : Path u 0 := η₁₀.symm
  have hη₁_range : range η₁ = range η₁₀ :=
    Set.ext fun _ => ⟨fun ⟨t, ht⟩ => ⟨unitInterval.symm t, ht⟩,
      fun ⟨t, ht⟩ => ⟨unitInterval.symm t, by simpa [η₁] using ht⟩⟩
  have hη₁_inj : Function.Injective η₁ := hη₁₀_inj.comp unitInterval.symm_bijective.injective
  have hη₁_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η₁ t ∈ H := fun t ht0 ht1 =>
    hη₁₀_int (unitInterval.symm t)
      (fun h => ht1 (unitInterval.symm_bijective.injective (h.trans unitInterval.symm_one.symm)))
      (fun h => ht0 (unitInterval.symm_bijective.injective (h.trans unitInterval.symm_zero.symm)))
  have hη₁₂_inter : range η₁ ∩ range η₂ = {0} := by
    rw [hη₁_range]; refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨⟨0, η₁₀.source⟩, ⟨0, η₂.source⟩⟩)
    rintro z ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩; rw [hη₁₀_eq] at ht₂ ⊢; rw [hη₂_eq] at ht₂
    have hball_of : ∀ {r : ℝ}, r ∈ Set.Ioo (-t₀) t₀ → (r : ℂ) ∈ Metric.ball (0 : ℂ) t₀ :=
      fun hr => by rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
    have h0 : (t₁ : ℝ) * tm = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos t₁.2.1 htm_neg.le)
      ((Complex.ofReal_injective (hγinj
        (hball_of ⟨htm_mem.1.trans_le (by nlinarith [t₁.2.2]),
          (mul_nonpos_of_nonneg_of_nonpos t₁.2.1 htm_neg.le).trans_lt ht₀⟩)
        (hball_of ⟨(neg_lt_zero.mpr ht₀).trans_le (mul_nonneg t₂.2.1 htp_pos.le),
          (mul_le_of_le_one_left htp_pos.le t₂.2.2).trans_lt htp_mem.2⟩) ht₂.symm)) ▸
        mul_nonneg t₂.2.1 htp_pos.le)
    simp [h0, hγ0]
  have hv_im_ne : v.im ≠ 0 := (show (0 : ℝ) < v.im from hv.2).ne'
  have hv_not_u0 : v ∉ ({u, (0 : ℂ)} : Set ℂ) := fun h => h.elim
    (fun hvu => hv_im_ne (by
      have hv0 : v = 0 := hη₁₂_inter.le ⟨⟨0, η₁.source.trans hvu.symm⟩, ⟨1, η₂.target⟩⟩
      simpa using congrArg Complex.im hv0))
    fun hv0 => hv_im_ne (by simpa using congrArg Complex.im (mem_singleton_iff.mp hv0))
  obtain ⟨hHJ, -, hHfr⟩ := isJordanDomain_halfDisc hs0
  obtain ⟨D₁, D₂, A₁, A₂, I₁, I₂, hD₁, hD₂, hdisj12, hcov12, hfrD₁, hfrD₂, hAB, hABi,
      hvA₂, hI_cases, hI₁, hI₂⟩ := two_arc_split_frontier_halfDisc hs0 hu
    (hHfr ▸ Or.inr ⟨hv.1, Set.mem_ofPred_eq ▸ (hv.2 : 0 < v.im).le⟩) hv_not_u0 η₁ hη₁_inj hη₁_int
  obtain ⟨hη₂_int_D₂, E₁, E₂, B₁, B₂, hE₁, hE₂, hdisjE, hcovE, hfrE₁, hfrE₂, hB, hBi,
      hη₁_B₁, hI₂_B₂⟩ := second_arc_split_frontier_D2 hs0 hu hv hD₁ hD₂ hdisj12 η₁ hη₁_inj hη₁_int
    hcov12 hfrD₁ hfrD₂ hAB hABi hvA₂ hI_cases hI₁ hI₂ η₂ hη₂_inj hη₂_int_H hη₁₂_inter
  have hD₁_sub : D₁ ⊆ H := fun _ hz => (hcov12.ge (Or.inl hz)).1
  have hD₂_sub : D₂ ⊆ H := fun _ hz => (hcov12.ge (Or.inr hz)).1
  have hγ_oo_in : ∀ t ∈ Set.Ioo tm tp, t ≠ 0 → 0 < (γ (t : ℂ)).im ∧
      γ (t : ℂ) ∈ range η₁ ∪ range η₂ := fun t hoo htne => (lt_or_gt_of_ne htne).elim
    (fun hlt => ⟨hposL t ⟨hoo.1.le, hlt⟩, Or.inl (hη₁_range ▸ hη₁₀_mem t
      (mul_nonneg_of_nonpos_of_nonpos hlt.le htm_neg.le)
      (mul_le_mul_of_nonpos_right hoo.1.le htm_neg.le))⟩)
    fun hgt => ⟨hposR t ⟨hgt, hoo.2.le⟩, Or.inr (hη₂_mem t (mul_nonneg hgt.le htp_pos.le)
      (mul_le_mul_of_nonneg_right hoo.2.le htp_pos.le))⟩
  have hH_inter : H ∩ γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀) ⊆ range η₁ ∪ range η₂ :=
    fun z ⟨⟨hzB, hzim⟩, ⟨_, ⟨t, ht, rfl⟩, hgt⟩⟩ => by subst hgt; exact (hγ_oo_in t ((hcross t ht
      ).1.mp (by simpa [Metric.mem_ball, dist_zero_right] using hzB)) fun h0 => by
        simp [h0, hγ0] at hzim).2
  have hD₁_clean : D₁ ⊆ H \ (range η₁ ∪ range η₂) := fun z hz =>
    ⟨hD₁_sub hz, fun h => h.elim (hcov12.ge (Or.inl hz)).2 fun ⟨t, ht⟩ => by
      subst ht; by_cases ht0 : t = 0
      · exact (by simpa [ht0, η₂.source] using (hD₁_sub hz).2 : (0 : ℝ) < 0).false
      by_cases ht1 : t = 1
      · exact (Metric.mem_ball.mp (by rw [ht1, η₂.target] at hz; exact (hD₁_sub hz).1)).ne
          (Metric.mem_sphere.mp hv.1)
      exact hdisj12.notMem_of_mem_left hz (hη₂_int_D₂ t ht0 ht1)⟩
  have hE_clean : ∀ {X : Set ℂ}, (X ⊆ D₂ \ range η₂) → X ⊆ H \ (range η₁ ∪ range η₂) :=
    fun hX _ hz => ⟨hD₂_sub (hX hz).1, fun h => h.elim (hcov12.ge (Or.inr (hX hz).1)).2 (hX hz).2⟩
  have hE₁_clean := hE_clean (fun _ hz => hcovE.ge (Or.inl hz))
  have hE₂_clean := hE_clean (fun _ hz => hcovE.ge (Or.inr hz))
  have hcov3 : H \ (range η₁ ∪ range η₂) = D₁ ∪ (E₁ ∪ E₂) := Subset.antisymm
    (fun _ ⟨hzH, hznot⟩ => (hcov12.subset ⟨hzH, fun h => hznot (Or.inl h)⟩).elim
      Or.inl fun h2 => Or.inr (hcovE.subset ⟨h2, fun h => hznot (Or.inr h)⟩))
    (union_subset hD₁_clean (union_subset hE₁_clean hE₂_clean))
  have hdisj_γ : ∀ {X : Set ℂ}, X ⊆ H \ (range η₁ ∪ range η₂) →
      Disjoint X (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀)) := fun hXH =>
    disjoint_left.mpr fun _ hz hu => (hXH hz).2 (hH_inter ⟨(hXH hz).1, hu⟩)
  have hside_of : ∀ {X : Set ℂ}, TauCeti.IsJordanDomain X → X ⊆ H \ (range η₁ ∪ range η₂) →
      φ '' X ⊆ Ωc ∨ φ '' X ⊆ (closure Ωc)ᶜ := fun hX hXH =>
    image_sector_subset_or_compl_closure hΩc.isOpen hsr hφd hφinj hUsfr hX.isConnected
      ((hXH.trans sdiff_subset).trans inter_subset_left) (hdisj_γ hXH)
  have hmidL_η₁ : γ ((tm / 2 : ℝ) : ℂ) ∈ range η₁ \ {u, 0} := by
    rw [hη₁_range, pair_comm u 0]; exact hmidL_mem
  have hmidL_N₁ : γ ((tm / 2 : ℝ) : ℂ) ∈ H \ (range η₂ ∪ closure E₂) := by
    obtain ⟨⟨t, ht⟩, hne⟩ := id hmidL_η₁
    refine ⟨ht ▸ hη₁_int t (fun h => hne (Or.inl (ht.symm.trans (h ▸ η₁.source))))
      (fun h => hne (Or.inr (ht.symm.trans (h ▸ η₁.target)))), fun hbad => ?_⟩
    have hnot2 : γ ((tm / 2 : ℝ) : ℂ) ∉ range η₂ := fun h2 =>
      hne (Or.inr (hη₁₂_inter.le ⟨⟨t, ht⟩, h2⟩))
    rcases hbad with h2 | hcl2; · exact hnot2 h2
    rw [closure_eq_self_union_frontier, hfrE₂] at hcl2
    rcases hcl2 with hE₂m | h2 | hB₂m
    exacts [(hE₂_clean hE₂m).2 (Or.inl ⟨t, ht⟩), hnot2 h2,
      (hη₁_B₁ hmidL_η₁).2 (hBi.le ⟨(hη₁_B₁ hmidL_η₁).1, hB₂m⟩)]
  have hopp1 := opposite_sides_across_arc ht₀r hW₂Ωc hW₂ext hγd hγinj hφγ hmidL_oo hD₁.isOpen
    hE₁.isOpen (hHJ.isOpen.sdiff ((isCompact_range η₂.continuous).isClosed.union isClosed_closure))
    (hdisj12.mono_right fun _ hz => (hcovE.ge (Or.inl hz)).1) hmidL_N₁
    (fun _ ⟨⟨hzH, hznot2⟩, hznotγ⟩ => (hcov3.subset ⟨hzH, fun h => h.elim
      (fun h1 => hznotγ (hη₁₀_sub (hη₁_range ▸ h1))) fun h2 => hznot2 (Or.inl h2)⟩).elim Or.inl
      fun h => h.elim Or.inr fun h2 => absurd (Or.inr (subset_closure h2)) hznot2)
    (hdisj_γ (union_subset hD₁_clean hE₁_clean))
    (frontier_subset_closure (hfrD₁ ▸ Or.inl hmidL_η₁.1))
    (frontier_subset_closure (hfrE₁ ▸ Or.inr (hη₁_B₁ hmidL_η₁).1))
    (hside_of hD₁ hD₁_clean) (hside_of hE₁ hE₁_clean)
  have hmidR_D₂ : γ ((tp / 2 : ℝ) : ℂ) ∈ D₂ := by
    obtain ⟨⟨t, ht⟩, hne⟩ := id hmidR_mem
    exact ht ▸ hη₂_int_D₂ t (fun h => hne (Or.inl (ht.symm.trans (h ▸ η₂.source))))
      (fun h => hne (Or.inr (ht.symm.trans (h ▸ η₂.target))))
  have hopp2 := opposite_sides_across_arc ht₀r hW₂Ωc hW₂ext hγd hγinj hφγ hmidR_oo hE₁.isOpen
    hE₂.isOpen hD₂.isOpen hdisjE hmidR_D₂
    (fun _ ⟨hzD₂, hznotγ⟩ => hcovE.subset ⟨hzD₂, fun h2 => hznotγ (hη₂_sub h2)⟩)
    (hdisj_γ (union_subset hE₁_clean hE₂_clean))
    (frontier_subset_closure (hfrE₁ ▸ Or.inl hmidR_mem.1))
    (frontier_subset_closure (hfrE₂ ▸ Or.inl hmidR_mem.1))
    (hside_of hE₁ hE₁_clean) (hside_of hE₂ hE₂_clean)
  have hdisj_Ωc : Disjoint Ωc (closure Ωc)ᶜ :=
    disjoint_left.mpr fun _ hz hnot => hnot (subset_closure hz)
  have hUV_in_clean : ∀ z ∈ Us ∩ V, ∃ w ∈ D₁ ∪ (E₁ ∪ E₂), φ w = z := fun z ⟨hzUs, hzV⟩ => by
    obtain ⟨w, hwH, rfl⟩ := hUsΩ.subset ⟨hzUs, (hV_sub hzV).1⟩
    refine ⟨w, hcov3.subset ⟨hwH, fun h12 => ?_⟩, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h12.elim (fun h1 => hη₁₀_sub (hη₁_range ▸ h1))
      fun h2 => hη₂_sub h2
    have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) t₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
    exact (hΩc.isOpen.frontier_eq.subset (hφγ _ htB ▸
      (hW₂fr.ge ⟨(t : ℂ), ⟨Metric.ball_subset_ball ht₀r htB, by simp⟩, rfl⟩).2)).2
      (hV_sub hzV).2
  have hsector : ∀ {X : Set ℂ}, IsConnected X → X ⊆ H → φ '' X ⊆ Ωc →
      Us ∩ V ⊆ φ '' X → IsConnected (Us ∩ V) := fun hXc hXH hXin hsub =>
    isConnected_inter_of_subset_sector hV_comp hpV hsr hφd hUso hpUs hUsΩ hXc hXH hXin hsub
  rcases hopp1 with ⟨hD₁_in, hE₁_out⟩ | ⟨hE₁_in, hD₁_out⟩
  · have hE₂_in : φ '' E₂ ⊆ Ωc := hopp2.elim (fun ⟨hE₁', _⟩ => let ⟨w, hw⟩ := hE₁.nonempty
      absurd (hE₁_out ⟨w, hw, rfl⟩) (hdisj_Ωc.notMem_of_mem_left (hE₁' ⟨w, hw, rfl⟩))) (·.1)
    have hUV_12 : Us ∩ V ⊆ φ '' D₁ ∪ φ '' E₂ := fun z hz =>
      (hUV_in_clean z hz).elim fun w ⟨hw, heq⟩ => hw.elim (fun hw1 => Or.inl ⟨w, hw1, heq⟩)
        (·.elim (fun hwE₁ => absurd (subset_closure (hV_sub hz.2).2) (hE₁_out ⟨w, hwE₁, heq⟩))
          fun hw2 => Or.inr ⟨w, hw2, heq⟩)
    by_cases hmeet1 : (V ∩ φ '' D₁).Nonempty
    · by_cases hmeet2 : (V ∩ φ '' E₂).Nonempty
      · exfalso
        have hsub_V : ∀ {X : Set ℂ}, TauCeti.IsJordanDomain X → X ⊆ H \ (range η₁ ∪ range η₂) →
            φ '' X ⊆ Ωc → (V ∩ φ '' X).Nonempty → φ '' X ⊆ V := fun hX hXH hXin hm =>
          hV_comp (hX.isConnected.image φ (hφd.continuousOn.mono
            ((hXH.trans sdiff_subset).trans (inter_subset_left.trans (Metric.ball_subset_ball hsr)))
            )) (fun _ ⟨w, hw, hzw⟩ => hzw ▸ ⟨(hUsΩ.ge ⟨w, (hXH hw).1, rfl⟩).2,
              hXin ⟨w, hw, rfl⟩⟩) hm
        let K_bad : Set ℂ := range η₁ ∪ range η₂ ∪ closure E₁
        have hK_closed : IsClosed K_bad := ((isCompact_range η₁.continuous).isClosed.union
          (isCompact_range η₂.continuous).isClosed).union isClosed_closure
        have hη_im_pos : ∀ z ∈ range η₁ ∪ range η₂, z ≠ 0 → 0 < z.im := fun z hz hz0 => hz.elim
          (fun h1 => if hzu : z = u then hzu ▸ hu.2 else (path_int_mem η₁ hη₁_int h1 hzu hz0).2)
          (fun h2 => if hzv : z = v then hzv ▸ hv.2 else (path_int_mem η₂ hη₂_int_H h2 hz0 hzv).2)
        have hreal_not_bad : ∀ x : ℝ, |x| < s → x ≠ 0 → (x : ℂ) ∉ K_bad := fun x hxabs hx0 => by
          have hx_not_η : (x : ℂ) ∉ range η₁ ∪ range η₂ := fun h => by
            linarith [hη_im_pos _ h (Complex.ofReal_ne_zero.mpr hx0), Complex.ofReal_im x]
          rintro (hη | hcl); · exact hx_not_η hη
          rw [closure_eq_self_union_frontier, hfrE₁] at hcl
          rcases hcl with hE₁x | h2 | hB₁x
          · exact absurd (hE₁_clean hE₁x).1.2 (by simp)
          · exact hx_not_η (Or.inr h2)
          · have hx_I₁₂ : (x : ℂ) ∈ I₁ ∪ I₂ := by
              rcases lt_or_gt_of_ne hx0 with hn | hp <;>
                rcases hI_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [Or.inl ⟨x, ⟨(abs_lt.mp hxabs).1, hn⟩, rfl⟩,
                Or.inr ⟨x, ⟨(abs_lt.mp hxabs).1, hn⟩, rfl⟩,
                Or.inr ⟨x, ⟨hp, (abs_lt.mp hxabs).2⟩, rfl⟩,
                Or.inl ⟨x, ⟨hp, (abs_lt.mp hxabs).2⟩, rfl⟩]
            rcases hx_I₁₂ with hxI₁ | hxI₂
            · exact (hfrD₂ ▸ hB ▸ Or.inl hB₁x : (x : ℂ) ∈ range η₁ ∪ A₂).elim
                (fun h1 => hx_not_η (Or.inl h1))
                fun hxA₂ => (hI₁ hxI₁).2 (hABi.le ⟨(hI₁ hxI₁).1, hxA₂⟩)
            · exact (hI₂_B₂ hxI₂).2 (hBi.le ⟨hB₁x, (hI₂_B₂ hxI₂).1⟩)
        let r_rect : ℝ := s / 3
        have hr_pos : 0 < r_rect := by positivity
        have hε_of : ∀ c : ℝ, |c| = r_rect → ∃ ε > 0, Metric.ball (c : ℂ) ε ⊆ K_badᶜ :=
          fun c hc => Metric.isOpen_iff.mp hK_closed.isOpen_compl (c : ℂ) (hreal_not_bad c
            (by rw [hc]; dsimp [r_rect]; linarith) fun h0 => by simp [h0] at hc; linarith)
        obtain ⟨εL, hεL, hεL_sub⟩ := hε_of (-r_rect) (by rw [abs_neg, abs_of_pos hr_pos])
        obtain ⟨εR, hεR, hεR_sub⟩ := hε_of r_rect (abs_of_pos hr_pos)
        let δ_rect : ℝ := min (min (εL / 2) (εR / 2)) (s / 6)
        have hδ_rect : 0 < δ_rect := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
        have hrδ_lt : r_rect + δ_rect < s := by
          have : δ_rect ≤ s / 6 := min_le_right _ _; dsimp [r_rect] at *; linarith
        have hseg_not_K : ∀ {w : ℂ} {c ε : ℝ}, w.re = c → w.im ∈ Set.Icc (-δ_rect) δ_rect →
            δ_rect ≤ ε / 2 → 0 < ε → Metric.ball (c : ℂ) ε ⊆ K_badᶜ → w ∉ K_bad :=
          fun {w c ε} hwre hwim hδ_le hε hsub => hsub (by
            have hdiff : w - (c : ℂ) = (w.im : ℂ) * I := Complex.ext (by simp [hwre]) (by simp)
            rw [Metric.mem_ball, dist_eq_norm, hdiff, Complex.norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one]
            exact (abs_le.mpr hwim).trans_lt (hδ_le.trans_lt (half_lt_self hε)))
        have hcorner_V : ∀ sgn : ℝ, |sgn| = r_rect → (sgn : ℂ) + (δ_rect : ℂ) * I ∉ K_bad →
            φ ((sgn : ℂ) + (δ_rect : ℂ) * I) ∈ V := fun sgn hsgn hwK => by
          have hwH : (sgn : ℂ) + (δ_rect : ℂ) * I ∈ H := ⟨by
            rw [Metric.mem_ball, dist_zero_right]
            exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
              (by simp [hsgn, abs_of_pos hδ_rect, hrδ_lt]), by simp [hδ_rect]⟩
          rcases hcov3.subset ⟨hwH, fun h => hwK (Or.inl h)⟩ with hw1 | hwE₁ | hw2
          exacts [hsub_V hD₁ hD₁_clean hD₁_in hmeet1 ⟨_, hw1, rfl⟩,
            absurd (Or.inr (subset_closure hwE₁)) hwK,
            hsub_V hE₂ hE₂_clean hE₂_in hmeet2 ⟨_, hw2, rfl⟩]
        refine rectangle_logarithm_contradiction hΩ hΩc hVo hVc hV_sub hsr hr_pos hδ_rect
          hrδ_lt hφd hφinj hφ0 (hΩ.isOpen.frontier_eq.subset hpΩ).2
          (hΩc.isOpen.frontier_eq.subset hpΩc).2 hUsΩ (fun w hw hfr => ?_)
          (by simpa only [Complex.ofReal_neg] using hcorner_V (-r_rect)
                (by rw [abs_neg, abs_of_pos hr_pos])
                (hseg_not_K (w := ((-r_rect : ℝ) : ℂ) + (δ_rect : ℂ) * I) (c := -r_rect)
                  (by simp) (Set.mem_Icc.mpr ⟨by simp; linarith, by simp⟩)
                  ((min_le_left _ _).trans (min_le_left _ _)) hεL hεL_sub))
          (hcorner_V r_rect (abs_of_pos hr_pos)
            (hseg_not_K (w := (r_rect : ℂ) + (δ_rect : ℂ) * I) (c := r_rect)
              (by simp) (Set.mem_Icc.mpr ⟨by simp; linarith, by simp⟩)
              ((min_le_left _ _).trans (min_le_right _ _)) hεR hεR_sub))
        have hw_s : w ∈ Metric.ball (0 : ℂ) s := by
          rw [Metric.mem_ball, dist_zero_right]
          refine (Complex.norm_le_abs_re_add_abs_im w).trans_lt ?_
          rcases hw with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩
          · have := abs_le.mpr him; rw [hre, abs_neg, abs_of_pos hr_pos]; linarith
          · have := abs_le.mpr hre; rw [him, abs_neg, abs_of_pos hδ_rect]; linarith
          · have := abs_le.mpr him; rw [hre, abs_of_pos hr_pos]; linarith
        obtain ⟨w', ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, hw'B⟩, hw'eq⟩ := hUsfr.subset ⟨⟨w, hw_s, rfl⟩, hfr⟩
        have hw_eq : γ (t : ℂ) = w :=
          hφinj (Metric.ball_subset_ball hsr hw'B) (Metric.ball_subset_ball hsr hw_s) hw'eq
        have hoo := (hcross t ht).1.mp (by simpa [Metric.mem_ball, dist_zero_right] using hw'B)
        by_cases ht0 : t = 0
        · have hw0 : w = 0 := hw_eq.symm.trans (ht0 ▸ hγ0)
          rcases hw with ⟨hre, _⟩ | ⟨_, him⟩ | ⟨hre, _⟩ <;> (subst hw0; simp at *; linarith)
        · obtain ⟨_, hw_η⟩ := hw_eq ▸ hγ_oo_in t hoo ht0
          rcases hw with ⟨hre, him⟩ | ⟨_, him⟩ | ⟨hre, him⟩
          exacts [hseg_not_K hre him ((min_le_left _ _).trans (min_le_left _ _)) hεL hεL_sub
              (Or.inl hw_η), by linarith,
            hseg_not_K hre him ((min_le_left _ _).trans (min_le_right _ _)) hεR hεR_sub
              (Or.inl hw_η)]
      · exact hsector hD₁.isConnected hD₁_sub hD₁_in fun z hz =>
          (hUV_12 hz).resolve_right fun h2 => hmeet2 ⟨z, hz.2, h2⟩
    · exact hsector hE₂.isConnected (hE₂_clean.trans sdiff_subset) hE₂_in fun z hz =>
        (hUV_12 hz).resolve_left fun h1 => hmeet1 ⟨z, hz.2, h1⟩
  · have hE₂_out : φ '' E₂ ⊆ (closure Ωc)ᶜ := hopp2.elim (·.2) fun ⟨_, hE₁'⟩ =>
      let ⟨w, hw⟩ := hE₁.nonempty
      absurd (hE₁' ⟨w, hw, rfl⟩) (hdisj_Ωc.notMem_of_mem_left (hE₁_in ⟨w, hw, rfl⟩))
    refine hsector hE₁.isConnected (hE₁_clean.trans sdiff_subset) hE₁_in fun z hz => ?_
    obtain ⟨w, hw1 | hwE₁ | hw2, rfl⟩ := hUV_in_clean z hz
    exacts [absurd (subset_closure (hV_sub hz.2).2) (hD₁_out ⟨w, hw1, rfl⟩), ⟨w, hwE₁, rfl⟩,
      absurd (subset_closure (hV_sub hz.2).2) (hE₂_out ⟨w, hw2, rfl⟩)]

/-- At an intersection point `p ∈ frontier V ∩ frontier Ω ∩ frontier (conj '' Ω)`, `V` has
preconnected approach regions (`TauCeti.IsPreconnectedApproachAt V p`). -/
theorem isPreconnectedApproachAt_at_intersection {Ω V : Set ℂ}
    (hΩ : TauCeti.IsJordanDomain Ω) (hΩ_an : Complex.IsRegularAnalyticCurve (frontier Ω))
    (hS_fin : (frontier Ω ∩ frontier (starRingEnd ℂ '' Ω)).Finite)
    (hVc : IsConnected V) (hV_sub : V ⊆ Ω ∩ starRingEnd ℂ '' Ω)
    (hV_comp : ∀ ⦃A : Set ℂ⦄, IsConnected A → A ⊆ Ω ∩ starRingEnd ℂ '' Ω →
      (V ∩ A).Nonempty → A ⊆ V)
    {p : ℂ} (hpV : p ∈ frontier V) (hpΩ : p ∈ frontier Ω)
    (hpΩc : p ∈ frontier (starRingEnd ℂ '' Ω)) :
    TauCeti.IsPreconnectedApproachAt V p := by
  let Ωc : Set ℂ := starRingEnd ℂ '' Ω
  have hΩc : TauCeti.IsJordanDomain Ωc := Complex.isJordanDomain_conj hΩ
  have hVo : IsOpen V := isOpen_iff_forall_mem_open.mpr fun z hzV => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hΩ.isOpen.inter hΩc.isOpen) z (hV_sub hzV)
    exact ⟨Metric.ball z δ, hV_comp ⟨⟨z, Metric.mem_ball_self hδ⟩,
      (convex_ball z δ).isPreconnected⟩ hball ⟨z, hzV, Metric.mem_ball_self hδ⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  have hfr_c : frontier Ωc = starRingEnd ℂ '' frontier Ω := by
    convert (Complex.conjCLE.toHomeomorph.image_frontier Ω).symm using 2 <;> rfl
  obtain ⟨r₁, W₁, φ, hr₁, hW₁o, hpW₁, hφd, hφ0, _, hφbij, hW₁Ω, hW₁fr, hW₁ext⟩ :=
    exists_halfPlane_chart_of_isJordanDomain hΩ hΩ_an hpΩ
  obtain ⟨r₂, W₂, ψ, hr₂, _, _, hψd, hψ0, hψ'0, hψbij, hW₂Ωc, hW₂fr, hW₂ext⟩ :=
    exists_halfPlane_chart_of_isJordanDomain hΩc (hfr_c ▸ isRegularAnalyticCurve_conj hΩ_an) hpΩc
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp
    ((hS_fin.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl) p fun h => h.2 rfl
  let e₁ := hφd.toOpenPartialHomeomorph Metric.isOpen_ball hφbij.injOn
  have he₁_src : e₁.source = Metric.ball (0 : ℂ) r₁ :=
    DifferentiableOn.toOpenPartialHomeomorph_source hφd Metric.isOpen_ball hφbij.injOn
  have he₁_tgt : e₁.target = W₁ := by
    rw [DifferentiableOn.toOpenPartialHomeomorph_target, hφbij.image_eq]
  have he₁_app : ∀ w, e₁ w = φ w :=
    DifferentiableOn.toOpenPartialHomeomorph_apply hφd Metric.isOpen_ball hφbij.injOn
  have he₁_symm_diff : DifferentiableOn ℂ e₁.symm W₁ := by
    simpa only [e₁, DifferentiableOn.toOpenPartialHomeomorph_coe_symm, hφbij.image_eq] using
      hφd.differentiableOn_toOpenPartialHomeomorph_symm Metric.isOpen_ball hφbij.injOn
  obtain ⟨rW₁, hrW₁, hrW₁_sub⟩ := Metric.isOpen_iff.mp hW₁o p hpW₁
  obtain ⟨r₂', hr₂'_pos, hr₂'_ball⟩ := Metric.continuousAt_iff.mp
    (hψd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))).continuousAt
    rW₁ hrW₁
  let r₂'' : ℝ := min r₂ r₂'; have hr₂'' : 0 < r₂'' := lt_min hr₂ hr₂'_pos
  have hψ_W₁ : ψ '' Metric.ball (0 : ℂ) r₂'' ⊆ W₁ := fun _ ⟨w, hw, hzw⟩ => hzw ▸ hrW₁_sub (by
    rw [Metric.mem_ball, ← hψ0]
    exact hr₂'_ball ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _)))
  let γ : ℂ → ℂ := fun w => e₁.symm (ψ w)
  have hγ_sub : MapsTo γ (Metric.ball (0 : ℂ) r₂'') (Metric.ball (0 : ℂ) r₁) := fun w hw =>
    he₁_src ▸ e₁.map_target (he₁_tgt ▸ hψ_W₁ ⟨w, hw, rfl⟩)
  have hφγ : ∀ w ∈ Metric.ball (0 : ℂ) r₂'', φ (γ w) = ψ w := fun w hw => by
    rw [← he₁_app]; exact e₁.right_inv (he₁_tgt ▸ hψ_W₁ ⟨w, hw, rfl⟩)
  have hγd : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) r₂'') :=
    he₁_symm_diff.comp (hψd.mono (Metric.ball_subset_ball (min_le_left _ _)))
      fun w hw => hψ_W₁ ⟨w, hw, rfl⟩
  have hγinj : InjOn γ (Metric.ball (0 : ℂ) r₂'') := fun w₁ hw₁ w₂ hw₂ heq =>
    hψbij.injOn (Metric.ball_subset_ball (min_le_left _ _) hw₁)
      (Metric.ball_subset_ball (min_le_left _ _) hw₂) (by rw [← hφγ w₁ hw₁, ← hφγ w₂ hw₂, heq])
  have hγ0 : γ 0 = 0 := by
    simpa [γ, hψ0, ← hφ0, he₁_app] using e₁.left_inv (he₁_src ▸ Metric.mem_ball_self hr₁)
  have hγ'0 : deriv γ 0 ≠ 0 := by
    have he₁_at := he₁_symm_diff.differentiableAt (hW₁o.mem_nhds hpW₁)
    have hmul1 : deriv e₁.symm p * deriv φ 0 = 1 :=
      ((hφ0 ▸ he₁_at.hasDerivAt : HasDerivAt e₁.symm _ (φ 0)).comp 0
        (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hr₁))).hasDerivAt).unique
        ((hasDerivAt_id 0).congr_of_eventuallyEq (by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with w hw
          simpa [Function.comp_apply, he₁_app] using e₁.left_inv (he₁_src ▸ hw)))
    have hγ_at : HasDerivAt (e₁.symm ∘ ψ) (deriv e₁.symm p * deriv ψ 0) 0 :=
      (hψ0 ▸ he₁_at.hasDerivAt : HasDerivAt e₁.symm _ (ψ 0)).comp 0
        (hψd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂))).hasDerivAt
    change deriv (e₁.symm ∘ ψ) 0 ≠ 0; rw [hγ_at.deriv]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hmul1) hψ'0
  obtain ⟨t₀, ht₀, ht₀r₂, hanti, hmono⟩ :=
    exists_strictMono_norm_of_analytic_zero hr₂'' hγd hγ0 hγ'0
  have ht₀_r₂ : t₀ ≤ r₂ := ht₀r₂.le.trans (min_le_left _ _)
  let Wt₀ : Set ℂ := ψ '' Metric.ball (0 : ℂ) t₀
  obtain ⟨hWt₀o, hpWt₀, _, _, _, _, hWt₀fr, _⟩ :=
    shrink_halfPlane_chart ht₀ ht₀_r₂ hψd hψ0 hψbij hW₂Ωc hW₂fr hW₂ext
  rw [TauCeti.isPreconnectedApproachAt_def]; intro N hN
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
  let O : Set ℂ := Metric.ball p ε ∩ Metric.ball p r₀ ∩ Wt₀
  obtain ⟨rO, hrO, hrO_sub⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball.inter Metric.isOpen_ball).inter hWt₀o) p
    ⟨⟨Metric.mem_ball_self hε, Metric.mem_ball_self hr₀⟩, hpWt₀⟩
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.continuousAt_iff.mp
    (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr₁))).continuousAt rO hrO
  have hm₁ : 0 < ‖γ ((-t₀ : ℝ) : ℂ)‖ := by
    simpa [hγ0] using hanti ⟨le_rfl, (neg_lt_zero.mpr ht₀).le⟩ ⟨neg_nonpos.mpr ht₀.le, le_rfl⟩
      (neg_lt_zero.mpr ht₀)
  have hm₂ : 0 < ‖γ (t₀ : ℂ)‖ := by
    simpa [hγ0] using hmono ⟨le_rfl, ht₀.le⟩ ⟨ht₀.le, le_rfl⟩ ht₀
  let s : ℝ := min (r₁ / 2) (min (δ₁ / 2) (min ‖γ ((-t₀ : ℝ) : ℂ)‖ ‖γ (t₀ : ℂ)‖ / 2))
  have hs0 : 0 < s := lt_min (half_pos hr₁) (lt_min (half_pos hδ₁) (half_pos (lt_min hm₁ hm₂)))
  have hsr₁ : s ≤ r₁ := (min_le_left _ _).trans (half_le_self hr₁.le)
  have hslt : s < min ‖γ ((-t₀ : ℝ) : ℂ)‖ ‖γ (t₀ : ℂ)‖ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (lt_min hm₁ hm₂)))
  have hcl_O : φ '' Metric.closedBall (0 : ℂ) s ⊆ O := fun _ ⟨w, hw, hzw⟩ => hzw ▸ hrO_sub
    (by rw [Metric.mem_ball, ← hφ0]; exact hδ₁_ball ((Metric.mem_closedBall.mp hw).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))))
  let Us : Set ℂ := φ '' Metric.ball (0 : ℂ) s
  obtain ⟨hUso, hpUs, _, _, _, hUsΩ, _, _⟩ :=
    shrink_halfPlane_chart hs0 hsr₁ hφd hφ0 hφbij hW₁Ω hW₁fr hW₁ext
  have hUs_sub_O : Us ⊆ O := (image_mono Metric.ball_subset_closedBall).trans hcl_O
  have hUs_frΩc : Us ∩ frontier Ωc =
      φ '' (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀) ∩ Metric.ball (0 : ℂ) s) := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨w, hw, rfl⟩, hzfr⟩
      obtain ⟨u, ⟨huB, huim⟩, hueq⟩ := hWt₀fr.subset ⟨(hUs_sub_O ⟨w, hw, rfl⟩).2, hzfr⟩
      have hur : (u.re : ℂ) = u := Complex.ext rfl (by simpa using huim.symm)
      have huB' : (u.re : ℂ) ∈ Metric.ball (0 : ℂ) r₂'' :=
        Metric.ball_subset_ball ht₀r₂.le (hur.symm ▸ huB)
      have hw_eq : γ (u.re : ℂ) = w := hφbij.injOn (hγ_sub huB')
        (Metric.ball_subset_ball hsr₁ hw) (by rw [hφγ _ huB', hur, hueq])
      rw [← hur, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at huB
      exact ⟨w, ⟨⟨(u.re : ℂ), ⟨u.re, abs_lt.mp huB, rfl⟩, hw_eq⟩, hw⟩, rfl⟩
    · rintro _ ⟨w, ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, hwB⟩, rfl⟩
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) t₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
      exact ⟨⟨_, hwB, rfl⟩, hφγ _ (Metric.ball_subset_ball ht₀r₂.le htB) ▸
        (hWt₀fr.ge ⟨(t : ℂ), ⟨htB, by simp⟩, rfl⟩).2⟩
  have hγ_cont_Icc : ContinuousOn (fun t : ℝ => γ (t : ℂ)) (Set.Icc (-t₀) t₀) :=
    hγd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht => by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr ht).trans_lt ht₀r₂
  obtain ⟨tm, tp, htm_mem, htp_mem, htm_eq, htp_eq, hcross⟩ :=
    exists_ball_crossing_times ht₀ hs0 hγ_cont_Icc hγ0 hanti hmono
      (hslt.trans_le (min_le_left _ _)) (hslt.trans_le (min_le_right _ _))
  have htm_neg : tm < 0 := htm_mem.2; have htp_pos : 0 < tp := htp_mem.1
  have him_ne0 : ∀ t ∈ Set.Icc tm tp, t ≠ 0 → (γ (t : ℂ)).im ≠ 0 := fun t ht htne him => by
    have ht_oo : t ∈ Set.Ioo (-t₀) t₀ := ⟨htm_mem.1.trans_le ht.1, ht.2.trans_lt htp_mem.2⟩
    have hmem_cl : γ (t : ℂ) ∈ Metric.closedBall (0 : ℂ) s := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hcross t ht_oo).2 ht
    have hmem_ball : ∀ {ρ : ℝ}, t₀ ≤ ρ → (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ := fun hρ => by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨(neg_le_neg hρ).trans_lt ht_oo.1, ht_oo.2.trans_le hρ⟩
    have hz_eq : ψ (t : ℂ) = p := by_contra fun hne => hr₀_sub
      (hφγ _ (hmem_ball ht₀r₂.le) ▸ (hcl_O ⟨γ (t : ℂ), hmem_cl, rfl⟩).1.2)
      ⟨⟨hφγ _ (hmem_ball ht₀r₂.le) ▸ (hW₁fr.ge ⟨γ (t : ℂ), ⟨Metric.closedBall_subset_ball
          ((min_le_left _ _).trans_lt (half_lt_self hr₁)) hmem_cl, him⟩, rfl⟩).2,
        (hW₂fr.ge ⟨(t : ℂ), ⟨hmem_ball ht₀_r₂, by simp⟩, rfl⟩).2⟩, hne⟩
    exact htne (Complex.ofReal_eq_zero.mp
      (hψbij.injOn (hmem_ball ht₀_r₂) (Metric.mem_ball_self hr₂) (hz_eq.trans hψ0.symm)))
  have him_cont : ContinuousOn (fun t : ℝ => (γ (t : ℂ)).im) (Set.Icc (-t₀) t₀) :=
    Complex.continuous_im.comp_continuousOn hγ_cont_Icc
  have hIco_sign := sign_dichotomy_of_isPreconnected (S := Set.Ico tm 0) isPreconnected_Ico
    (him_cont.mono fun _ ht => ⟨htm_mem.1.le.trans ht.1, ht.2.le.trans ht₀.le⟩)
    fun t ht => him_ne0 t ⟨ht.1, ht.2.le.trans htp_pos.le⟩ ht.2.ne
  have hIoc_sign := sign_dichotomy_of_isPreconnected (S := Set.Ioc 0 tp) isPreconnected_Ioc
    (him_cont.mono fun _ ht => ⟨(neg_lt_zero.mpr ht₀).le.trans ht.1.le, ht.2.trans htp_mem.2.le⟩)
    fun t ht => him_ne0 t ⟨htm_neg.le.trans ht.1.le, ht.2⟩ ht.1.ne'
  have hconn_of : ∀ (_ : IsConnected (Us ∩ V)), ∃ t ∈ 𝓝 p, t ⊆ N ∧ IsPreconnected (V ∩ t) :=
    fun hc => ⟨Us, hUso.mem_nhds hpUs, fun _ hz => hεN (hUs_sub_O hz).1.1,
      inter_comm V Us ▸ hc.isPreconnected⟩
  have hφγ_t₀ : ∀ w ∈ Metric.ball (0 : ℂ) t₀, φ (γ w) = ψ w :=
    fun w hw => hφγ w (Metric.ball_subset_ball ht₀r₂.le hw)
  have hγd_t₀ : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) t₀) :=
    hγd.mono (Metric.ball_subset_ball ht₀r₂.le)
  have hγinj_t₀ : InjOn γ (Metric.ball (0 : ℂ) t₀) := hγinj.mono (Metric.ball_subset_ball ht₀r₂.le)
  have hone_cut : ∀ {c : ℝ}, c ∈ Set.Ioo (-t₀) t₀ → c ≠ 0 → ‖γ (c : ℂ)‖ = s →
      (∀ θ : ℝ, 0 < θ → θ < 1 → θ * c ∈ Set.Ioo tm tp) →
      (∀ θ : ℝ, 0 < θ → θ ≤ 1 → 0 < (γ (((θ * c : ℝ) : ℂ))).im) →
      (∀ t ∈ Set.Ioo tm tp, 0 < (γ (t : ℂ)).im → 0 ≤ t * c ∧ t * c ≤ c * c) →
      ∃ t ∈ 𝓝 p, t ⊆ N ∧ IsPreconnected (V ∩ t) := fun {c} hcoo hcne hcn hcball hcim hbranch => by
    obtain ⟨hq, η, hη_inj, hη_int, hη_sub, hmid_oo, hmid_mem, _, hη_mem⟩ :=
      exists_gamma_ray_branch hγd_t₀ hγinj_t₀ hγ0 hcross hcoo hcne hcn hcball hcim
    refine hconn_of (isConnected_inter_of_one_cut hΩc.isOpen hV_sub hV_comp hpV ht₀_r₂ hs0 hsr₁
      hφd hφbij.injOn hW₂Ωc hW₂fr hW₂ext hγd_t₀ hγinj_t₀ hφγ_t₀ hUso hpUs hUsΩ hUs_frΩc hq η
      hη_inj hη_int hη_sub hmid_oo hmid_mem ?_)
    rintro z ⟨⟨hzB, hzim⟩, ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩
    obtain ⟨h0, h1⟩ := hbranch t ((hcross t ht).1.mp
      (by simpa [Metric.mem_ball, dist_zero_right] using hzB)) hzim
    exact hη_mem t h0 h1
  rcases hIco_sign with hposL | hnegL <;> rcases hIoc_sign with hposR | hnegR
  · exact hconn_of (isConnected_inter_of_two_cuts hΩ hΩc hVo hVc hV_sub hV_comp hpV hpΩ hpΩc
      ht₀ ht₀_r₂ hs0 hsr₁ hφd hφbij.injOn hφ0 hW₂Ωc hW₂fr hW₂ext hγd_t₀ hγinj_t₀ hγ0 hφγ_t₀
      hUso hpUs hUsΩ hUs_frΩc htm_mem htp_mem htm_eq htp_eq hcross hposL hposR)
  · exact hone_cut ⟨htm_mem.1, htm_neg.trans ht₀⟩ htm_neg.ne htm_eq
      (fun θ h0 _ => ⟨by nlinarith [htm_neg], (mul_neg_of_pos_of_neg h0 htm_neg).trans htp_pos⟩)
      (fun θ h0 _ => hposL _ ⟨by nlinarith [htm_neg], mul_neg_of_pos_of_neg h0 htm_neg⟩)
      fun t hoo hzim =>
        have hlt : t < 0 := by_contra fun hge => (eq_or_lt_of_le (not_lt.mp hge)).elim
          (fun h0 => absurd hzim (by simp [← h0, hγ0]))
          fun hp => by linarith [hnegR t ⟨hp, hoo.2.le⟩]
        ⟨mul_nonneg_of_nonpos_of_nonpos hlt.le htm_neg.le,
          mul_le_mul_of_nonpos_right hoo.1.le htm_neg.le⟩
  · exact hone_cut ⟨(neg_lt_zero.mpr ht₀).trans htp_pos, htp_mem.2⟩ htp_pos.ne' htp_eq
      (fun θ h0 _ => ⟨htm_neg.trans (mul_pos h0 htp_pos), by nlinarith [htp_pos]⟩)
      (fun θ h0 _ => hposR _ ⟨mul_pos h0 htp_pos, by nlinarith [htp_pos]⟩)
      fun t hoo hzim =>
        have hgt : 0 < t := by_contra fun hle => (eq_or_lt_of_le (not_lt.mp hle)).elim
          (fun h0 => absurd hzim (by simp [h0, hγ0]))
          fun hn => by linarith [hnegL t ⟨hoo.1.le, hn⟩]
        ⟨mul_nonneg hgt.le htp_pos.le, mul_le_mul_of_nonneg_right hoo.2.le htp_pos.le⟩
  · have hH_disj : Disjoint (Metric.ball (0 : ℂ) s ∩ {w : ℂ | 0 < w.im})
        (γ '' (Complex.ofReal '' Set.Ioo (-t₀) t₀)) :=
      disjoint_left.mpr fun _ ⟨hwB, hwim⟩ ⟨_, ⟨t, ht, rfl⟩, heq⟩ => by
        have hoo := (hcross t ht).1.mp (by simpa [Metric.mem_ball, dist_zero_right, heq] using hwB)
        have him : 0 < (γ (t : ℂ)).im := heq ▸ hwim
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · linarith [hnegL t ⟨hoo.1.le, hlt⟩]
        · simp [hγ0] at him
        · linarith [hnegR t ⟨hgt, hoo.2.le⟩]
    have hH_side := image_sector_subset_or_compl_closure hΩc.isOpen hsr₁ hφd hφbij.injOn
      hUs_frΩc (isJordanDomain_halfDisc hs0).1.isConnected inter_subset_left hH_disj
    obtain ⟨z₀, hz₀Us, hz₀V⟩ := mem_closure_iff.mp hpV.1 Us hUso hpUs
    refine hconn_of (isConnected_inter_of_subset_sector hV_comp hpV hsr₁ hφd hUso hpUs hUsΩ
      (isJordanDomain_halfDisc hs0).1.isConnected subset_rfl
      (hH_side.resolve_right fun hbad => ?_) fun z hz => hUsΩ ▸ ⟨hz.1, (hV_sub hz.2).1⟩)
    exact absurd (subset_closure (hV_sub hz₀V).2) (hbad (hUsΩ ▸ ⟨hz₀Us, (hV_sub hz₀V).1⟩))

end Papers.arxiv_2608_12844

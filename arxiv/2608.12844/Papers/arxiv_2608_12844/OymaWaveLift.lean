module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili, "The Hayman--Wu constant
   is $\pi^2$", arXiv:2608.12844v2, https://arxiv.org/abs/2608.12844v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_12844.OymaSubdivision

import PaperLib.MeasureTheory.Geometric.CurveArcLength
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Circle.Metric

/-!
# Single-Step Wave Lifting, Separation, Domain Tracking, and Cut Capture

This module proves the reusable building blocks for one sweep of the iterated mushroom
construction (`Papers.«arxiv-2608.12844».OymaWaveSweep`):

1. **Index-separation and summation helpers**: list-pairwise separation along `[η₀, 2π - η₀]`,
   dyadic scale choice `oymaWave_choose_scale`, and subdivided interval list properties.
2. **Circle-lift mapping of intervals under `oymaRotG`**: `oymaRotG_lift_strictMonoOn` and
   `oymaRotG_lift_interval`, preserving endpoints, closed-arc images, and strict ordering.
3. **Domain ball preimage under `oymaRotPsi`**: `oymaRotPsi_closedBall_preimage`, propagating
   open-domain neighborhood balls across steps via `oymaRotPsi_explicit_domain_and_c1`.
4. **Single-cut mushroom capture**: `oymaRotCurve_cut_capture`, combining `oymaRotG_cut_bounds`
   and `oymaRotCurve_trim_length` to capture `(1 - 4 * ε₁) * (π / 2) * (α + β)` of `μH[1]`.

## Source correspondence

Supports Section 1 and Section 4 (`\label{thm:main}`, `\cite{OymaConstant}`) of
`S-V3.tex`.

-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_12844

/-! ### Section 1: Elementary index-separation, harmonic, and subdivision lemmas -/

/-- Decay bound `((n : ℝ) + 6) * (3 / 4 : ℝ) ^ n ≤ 6` for all `n : ℕ`. -/
theorem nat_add_six_mul_three_fourths_pow_le (n : ℕ) :
    ((n : ℝ) + 6) * (3 / 4 : ℝ) ^ n ≤ 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hstep : ((n : ℝ) + 1 + 6) * (3 / 4 : ℝ) ≤ (n : ℝ) + 6 := by linarith
    calc (((n + 1 : ℕ) : ℝ) + 6) * (3 / 4 : ℝ) ^ (n + 1)
        = (((n : ℝ) + 1 + 6) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ n := by
            push_cast; rw [pow_succ']; ring
      _ ≤ ((n : ℝ) + 6) * (3 / 4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ 6 := ih

/-- For every `ε > 0`, there exists `K ≥ 4` such that `((K : ℝ) + 6) * (1 / 2 : ℝ) ^ K < ε`. -/
theorem exists_dyadic_add_six_mul_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 4 ≤ K ∧ ((K : ℝ) + 6) * (1 / 2 : ℝ) ^ K < ε := by
  have htend : Tendsto (fun K : ℕ ↦ 6 * (2 / 3 : ℝ) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul 6
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let K := max 4 K₀
  refine ⟨K, le_max_left 4 K₀, ?_⟩
  have h1 := hK₀ K (le_max_right 4 K₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have h2 := nat_add_six_mul_three_fourths_pow_le K
  have hpow : (1 / 2 : ℝ) ^ K = (3 / 4 : ℝ) ^ K * (2 / 3 : ℝ) ^ K := by
    rw [← mul_pow]; norm_num
  calc ((K : ℝ) + 6) * (1 / 2 : ℝ) ^ K
      = (((K : ℝ) + 6) * (3 / 4 : ℝ) ^ K) * (2 / 3 : ℝ) ^ K := by
          rw [hpow]; ring
    _ ≤ 6 * (2 / 3 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
    _ < ε := h1

/-- Minimum interval length of a nonempty list of positive-length pairs `(lo, hi)`. -/
theorem exists_min_pair_len {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hpos : ∀ p ∈ l, 0 < p.2 - p.1) :
    ∃ d > 0, ∀ p ∈ l, d ≤ p.2 - p.1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hpos a (by simp)
    rcases t with _ | ⟨b, t'⟩
    · exact ⟨a.2 - a.1, ha, fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]⟩
    · obtain ⟨d, hd, hdt⟩ := ih (List.cons_ne_nil _ _) fun p hp ↦ hpos p (by simp [hp])
      refine ⟨min (a.2 - a.1) d, lt_min ha hd, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hpt
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hdt p hpt)

/-- Separation lower bound for a pairwise-ordered list `l` whose elements all have width `≥ w`. -/
theorem list_pairwise_sep_left {α : Type*} (lo hi : α → ℝ) {w : ℝ} :
    ∀ {l : List α}, l.Pairwise (fun x y ↦ hi x ≤ lo y) →
      (∀ x ∈ l, w ≤ hi x - lo x) →
      ∀ i : ℕ, 1 ≤ i → (hi_lt : i < l.length) → ∀ x₀, l.head? = some x₀ →
        hi x₀ + (((i : ℕ) - 1 : ℕ) : ℝ) * w ≤ lo l[i] := by
  intro l
  induction l with
  | nil => intro _ _ i _ hi_lt; simp at hi_lt
  | cons a t ih =>
    intro hpair hwid i hi1 hi_lt x₀ hx₀
    simp only [List.head?_cons, Option.some.injEq] at hx₀
    subst hx₀
    rcases i with _ | j
    · omega
    · rw [List.length_cons] at hi_lt
      have hj_lt : j < t.length := Nat.succ_lt_succ_iff.mp hi_lt
      have ht_pair : t.Pairwise (fun x y ↦ hi x ≤ lo y) := (List.pairwise_cons.mp hpair).2
      have ha_t : ∀ y ∈ t, hi a ≤ lo y := (List.pairwise_cons.mp hpair).1
      cases t with
      | nil => simp at hj_lt
      | cons b t' =>
        rcases j with _ | j'
        · simp only [Nat.add_one_sub_one, Nat.cast_zero, zero_mul, add_zero,
            List.getElem_cons_succ, List.getElem_cons_zero]
          exact ha_t b (by simp)
        · have hb_mem : b ∈ b :: t' := by simp
          have ih_b := ih ht_pair (fun x hx ↦ hwid x (by simp [hx])) (j' + 1) (by omega)
            hj_lt b rfl
          have hba := ha_t b hb_mem
          have hbw := hwid b (by simp)
          simp only [List.getElem_cons_succ] at ih_b ⊢
          have hcast : (((j' + 1 + 1 : ℕ) - 1 : ℕ) : ℝ) = ((j' + 1 - 1 : ℕ) : ℝ) + 1 := by
            have : (j' + 1 + 1) - 1 = (j' + 1 - 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hcast]
          linarith

/-- Symmetric separation lower bound for a reverse-ordered list `l` (`Pairwise (hi y ≤ lo x)`). -/
theorem list_pairwise_sep_right {α : Type*} (lo hi : α → ℝ) {w : ℝ} :
    ∀ {l : List α}, l.Pairwise (fun x y ↦ hi y ≤ lo x) →
      (∀ x ∈ l, w ≤ hi x - lo x) →
      ∀ i : ℕ, (hi_lt : i < l.length) → ∀ bound : ℝ,
        (∀ x ∈ l, hi x ≤ bound) →
        hi l[i] + (i : ℝ) * w ≤ bound := by
  intro l
  induction l with
  | nil => intro _ _ i hi_lt; simp at hi_lt
  | cons a t ih =>
    intro hpair hwid i hi_lt bound hbd
    rcases i with _ | j
    · simp only [Nat.cast_zero, zero_mul, add_zero, List.getElem_cons_zero]
      exact hbd a (by simp)
    · rw [List.length_cons] at hi_lt
      have hj_lt : j < t.length := Nat.succ_lt_succ_iff.mp hi_lt
      have ht_pair : t.Pairwise (fun x y ↦ hi y ≤ lo x) := (List.pairwise_cons.mp hpair).2
      have ha_t : ∀ y ∈ t, hi y ≤ lo a := (List.pairwise_cons.mp hpair).1
      have ih_j := ih ht_pair (fun x hx ↦ hwid x (by simp [hx])) j hj_lt (lo a) ha_t
      have haw := hwid a (by simp)
      have habd := hbd a (by simp)
      simp only [List.getElem_cons_succ, Nat.cast_succ]
      linarith

/-- Subdividing a pairwise-ordered list `arcs` of intervals in `[lo₀, hi₀]` at scale `s`
preserves ordering, length sum, closed-arc union, and gives subintervals of width `(s / 2, s]`. -/
theorem oymaSubdivide_list_properties {arcs : List (ℝ × ℝ)} {s lo₀ hi₀ : ℝ} (hs : 0 < s)
    (hne : arcs ≠ []) (hpair : arcs.Pairwise (fun p q ↦ p.2 ≤ q.1))
    (hbounds : ∀ p ∈ arcs, lo₀ ≤ p.1 ∧ s ≤ p.2 - p.1 ∧ p.2 ≤ hi₀) :
    let sub := arcs.flatMap fun p ↦ oymaSubdivideInterval s p.1 p.2
    sub ≠ [] ∧
      sub.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
      (∀ p ∈ sub, lo₀ ≤ p.1 ∧ s / 2 < p.2 - p.1 ∧ p.2 - p.1 ≤ s ∧ p.1 < p.2 ∧ p.2 ≤ hi₀) ∧
      (sub.map fun p ↦ p.2 - p.1).sum = (arcs.map fun p ↦ p.2 - p.1).sum ∧
      (⋃ p ∈ sub, Icc p.1 p.2) = (⋃ p ∈ arcs, Icc p.1 p.2) := by
  induction arcs with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hbounds a (by simp)
    have ha_sub := oymaSubdivideInterval_properties hs ha.2.1
    rcases t with _ | ⟨b, t'⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨ha_sub.2.2.2.1, ha_sub.2.2.2.2.2.2.1, fun p hp ↦ ?_, ?_, ?_⟩
      · have hm := ha_sub.2.2.2.2.1 p hp
        exact ⟨ha.1.trans hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hm.2.1.trans ha.2.2⟩
      · simpa using ha_sub.2.2.2.2.2.1
      · simp [ha_sub.2.2.2.2.2.2.2.1]
    · have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have ht_pair := (List.pairwise_cons.mp hpair).2
      have ha_t := (List.pairwise_cons.mp hpair).1
      obtain ⟨ht_sub_ne, ht_sub_pair, ht_sub_bd, ht_sub_sum, ht_sub_union⟩ :=
        ih ht_ne ht_pair fun p hp ↦ hbounds p (by simp [hp])
      dsimp only
      rw [List.flatMap_cons]
      have hne_app : oymaSubdivideInterval s a.1 a.2 ++
          (b :: t').flatMap (fun p ↦ oymaSubdivideInterval s p.1 p.2) ≠ [] := by
        intro h; exact ha_sub.2.2.2.1 (List.append_eq_nil_iff.mp h).1
      have hpair_app : (oymaSubdivideInterval s a.1 a.2 ++
          (b :: t').flatMap (fun p ↦ oymaSubdivideInterval s p.1 p.2)).Pairwise
          (fun p q ↦ p.2 ≤ q.1) := by
        rw [List.pairwise_append]
        refine ⟨ha_sub.2.2.2.2.2.2.1, ht_sub_pair, fun p hp q hq ↦ ?_⟩
        have hp_bd := ha_sub.2.2.2.2.1 p hp
        rw [List.mem_flatMap] at hq
        obtain ⟨r, hr, hqr⟩ := hq
        have hr_sub := oymaSubdivideInterval_properties hs (hbounds r (by simp [hr])).2.1
        have hqr_bd := hr_sub.2.2.2.2.1 q hqr
        exact hp_bd.2.1.trans ((ha_t r hr).trans hqr_bd.1)
      have hbd_app : ∀ p ∈ oymaSubdivideInterval s a.1 a.2 ++
          (b :: t').flatMap (fun p ↦ oymaSubdivideInterval s p.1 p.2),
          lo₀ ≤ p.1 ∧ s / 2 < p.2 - p.1 ∧ p.2 - p.1 ≤ s ∧ p.1 < p.2 ∧ p.2 ≤ hi₀ := by
        intro p hp
        rcases List.mem_append.mp hp with hpa | hpt
        · have hm := ha_sub.2.2.2.2.1 p hpa
          exact ⟨ha.1.trans hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hm.2.1.trans ha.2.2⟩
        · exact ht_sub_bd p hpt
      have hsum_app : ((oymaSubdivideInterval s a.1 a.2 ++
          (b :: t').flatMap (fun p ↦ oymaSubdivideInterval s p.1 p.2)).map
          fun p ↦ p.2 - p.1).sum =
          ((a :: b :: t').map fun p ↦ p.2 - p.1).sum := by
        rw [List.map_append, List.sum_append, ha_sub.2.2.2.2.2.1, ht_sub_sum]
        rfl
      have hunion_app : (⋃ p ∈ oymaSubdivideInterval s a.1 a.2 ++
          (b :: t').flatMap (fun p ↦ oymaSubdivideInterval s p.1 p.2), Icc p.1 p.2) =
          (⋃ p ∈ a :: b :: t', Icc p.1 p.2) := by
        ext x; simp only [mem_iUnion, List.mem_append]
        constructor
        · rintro ⟨p, hpa | hpt, hxp⟩
          · have : x ∈ ⋃ q ∈ oymaSubdivideInterval s a.1 a.2, Icc q.1 q.2 :=
              mem_iUnion₂.mpr ⟨p, hpa, hxp⟩
            rw [ha_sub.2.2.2.2.2.2.2.1] at this
            exact ⟨a, List.mem_cons_self, this⟩
          · have : x ∈ ⋃ q ∈ (b :: t').flatMap (fun r ↦ oymaSubdivideInterval s r.1 r.2),
                Icc q.1 q.2 := mem_iUnion₂.mpr ⟨p, hpt, hxp⟩
            rw [ht_sub_union] at this
            obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp this
            exact ⟨r, List.mem_cons_of_mem a hr, hxr⟩
        · rintro ⟨r, hr, hxr⟩
          rcases List.mem_cons.mp hr with rfl | hrt
          · rw [← ha_sub.2.2.2.2.2.2.2.1] at hxr
            obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxr
            exact ⟨p, Or.inl hp, hxp⟩
          · have : x ∈ ⋃ q ∈ b :: t', Icc q.1 q.2 := mem_iUnion₂.mpr ⟨r, hrt, hxr⟩
            rw [← ht_sub_union] at this
            obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp this
            exact ⟨p, Or.inr hp, hxp⟩
      exact ⟨hne_app, hpair_app, hbd_app, hsum_app, hunion_app⟩

/-- Telescoping `Finset.Icc` step on the left: `f (i + 1) + ∑ n ∈ Icc (i + 2) (i + 1 + k), f n`
equals `∑ n ∈ Icc (i + 1) (i + (k + 1)), f n`. -/
theorem finset_sum_Icc_tail_step (f : ℕ → ℝ) (i k : ℕ) :
    ∑ n ∈ Finset.Icc (i + 2) (i + 1 + k), f n + f (i + 1) =
      ∑ n ∈ Finset.Icc (i + 1) (i + (k + 1)), f n := by
  have h1 : i + 1 + k = i + (k + 1) := by omega
  rw [h1, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : i + 1 ≤ i + (k + 1))]
  rw [Finset.sum_insert (by simp), show i + 1 + 1 = i + 2 by omega, add_comm]

/-! ### Section 2: Circle-lift mapping and strict monotonicity under `oymaRotG` -/

/-- Any continuous injective unimodular map on `[u, v] ⊆ (0, 2π)` avoiding `1` whose lifted
image strictly increases on a subpair `[x, y] ⊆ [u, v]` gives a strictly increasing lift on
all of `[u, v]`. -/
theorem oymaRotG_lift_strictMonoOn {g : ℂ → ℂ} {W : Set ℂ} {u v x y : ℝ}
    (huv : u < v) (hu0 : 0 < u) (hv2 : v < 2 * π)
    (hux : u ≤ x) (hxy : x < y) (hyv : y ≤ v)
    (harc_sub : ((↑) : Circle → ℂ) '' (Circle.exp '' Icc u v) ⊆ W)
    (hg_diff : DifferentiableOn ℂ g W)
    (hg_inj : InjOn g (((↑) : Circle → ℂ) '' (Circle.exp '' Icc u v)))
    (hg_circle : ∀ t ∈ Icc u v, ‖g (Circle.exp t : ℂ)‖ = 1)
    (hg_ne1 : ∀ t ∈ Icc u v, g (Circle.exp t : ℂ) ≠ 1)
    (hord : circleLift ⟨g (Circle.exp x : ℂ),
        mem_sphere_zero_iff_norm.mpr (hg_circle x ⟨hux, hxy.le.trans hyv⟩)⟩ <
      circleLift ⟨g (Circle.exp y : ℂ),
        mem_sphere_zero_iff_norm.mpr (hg_circle y ⟨hux.trans hxy.le, hyv⟩)⟩) :
    let ψ : ℝ → ℝ := fun t ↦
      if h : ‖g (Circle.exp t : ℂ)‖ = 1 then
        circleLift ⟨g (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr h⟩
      else 0
    StrictMonoOn ψ (Icc u v) ∧
      (∀ t ∈ Icc u v, ψ t ∈ Ioo 0 (2 * π) ∧ (Circle.exp (ψ t) : ℂ) = g (Circle.exp t : ℂ)) := by
  intro ψ
  classical
  have hψ_val : ∀ (t : ℝ) (ht : t ∈ Icc u v),
      ψ t = circleLift ⟨g (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr (hg_circle t ht)⟩ :=
    fun t ht ↦ by dsimp only [ψ]; split_ifs with h <;> first | rfl | exact absurd (hg_circle t ht) h
  have hψ_prop : ∀ t ∈ Icc u v,
      ψ t ∈ Ioo 0 (2 * π) ∧ (Circle.exp (ψ t) : ℂ) = g (Circle.exp t : ℂ) := by
    intro t ht
    rw [hψ_val t ht]
    have hne : (⟨g (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr (hg_circle t ht)⟩ : Circle) ≠
        1 := fun h1 ↦ hg_ne1 t ht (by simpa using congrArg ((↑) : Circle → ℂ) h1)
    obtain ⟨hm, he⟩ := circleLift_properties.2.1 _ hne
    exact ⟨hm, congrArg ((↑) : Circle → ℂ) he⟩
  have hψ_cont : ContinuousOn ψ (Icc u v) := by
    let fc : Circle → Circle := fun ξ ↦
      if h : ‖g (ξ : ℂ)‖ = 1 then ⟨g (ξ : ℂ), mem_sphere_zero_iff_norm.mpr h⟩ else 1
    have hfc_eq : ∀ t ∈ Icc u v, (fc (Circle.exp t) : ℂ) = g (Circle.exp t : ℂ) := fun t ht ↦
      congrArg ((↑) : Circle → ℂ) (dite_eq_left (hg_circle t ht))
    have hfc_cont : ContinuousOn fc (Circle.exp '' Icc u v) := by
      refine (Topology.IsInducing.subtypeVal (Y := ℂ)).continuousOn_iff.mpr ?_
      have hcont_g : ContinuousOn (fun ξ : Circle ↦ g (ξ : ℂ)) (Circle.exp '' Icc u v) :=
        hg_diff.continuousOn.comp continuous_subtype_val.continuousOn
          fun ξ hξ ↦ harc_sub (mem_image_of_mem _ hξ)
      exact hcont_g.congr fun ξ ⟨t, ht, hteq⟩ ↦ hteq ▸ hfc_eq t ht
    have hne_c : ∀ ξ ∈ Circle.exp '' Icc u v, fc ξ ≠ 1 := by
      rintro _ ⟨t, ht, rfl⟩ h1
      have hc := congrArg ((↑) : Circle → ℂ) h1
      rw [hfc_eq t ht, Circle.coe_one] at hc
      exact hg_ne1 t ht hc
    have hcomp : ContinuousOn (fun t ↦ circleLift (fc (Circle.exp t))) (Icc u v) :=
      circleLift_properties.2.2.comp
        (hfc_cont.comp Circle.exp.continuous.continuousOn (mapsTo_image _ _))
        fun t ht ↦ hne_c _ (mem_image_of_mem _ ht)
    refine hcomp.congr fun t ht ↦ ?_
    rw [hψ_val t ht]
    congr 1; apply Subtype.ext; exact (hfc_eq t ht).symm
  have hψ_inj : InjOn ψ (Icc u v) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 := (hψ_prop t₁ ht₁).2
    have h2 := (hψ_prop t₂ ht₂).2
    have hgeq : g (Circle.exp t₁ : ℂ) = g (Circle.exp t₂ : ℂ) := by rw [← h1, ← h2, heq]
    have heq_c : (Circle.exp t₁ : ℂ) = (Circle.exp t₂ : ℂ) :=
      hg_inj ⟨Circle.exp t₁, ⟨t₁, ht₁, rfl⟩, rfl⟩ ⟨Circle.exp t₂, ⟨t₂, ht₂, rfl⟩, rfl⟩ hgeq
    exact (Circle.exp_injOn_Ico (show (2 * π) - 0 ≤ 2 * π by linarith))
      ⟨hu0.le.trans ht₁.1, ht₁.2.trans_lt hv2⟩ ⟨hu0.le.trans ht₂.1, ht₂.2.trans_lt hv2⟩
      (Circle.coe_injective heq_c)
  rcases hψ_cont.strictMonoOn_of_injOn_Icc' huv.le hψ_inj with hstr | hanti
  · exact ⟨hstr, hψ_prop⟩
  · have h1 := hanti ⟨hux, hxy.le.trans hyv⟩ ⟨hux.trans hxy.le, hyv⟩ hxy
    rw [hψ_val x ⟨hux, hxy.le.trans hyv⟩, hψ_val y ⟨hux.trans hxy.le, hyv⟩] at h1
    exact absurd h1 (not_lt_of_gt hord)

/-- Near-cut and off-cut image bounds for `oymaRotG (Circle.exp t₀) θ a` on a subinterval `[u, v]`
outside `(t₀ - cut, t₀ + cut)`: every `t ∈ [u, v]` maps into `Circle \ {1}`, with explicit
`circleLift` angle control and `Ioo`/`Icc` image equality. -/
theorem oymaRotG_arc_avoid_one_and_bound {t₀ θ a t d_cut : ℝ} (hθ : θ ∈ Ioo 0 (π / 4))
    (ha : 0 < a) (ha_tan : a ≤ Real.tan (θ / 2) / 2) (ha_half : a ≤ 1 / 2)
    {η : ℝ} (ht : t ∈ Icc η (2 * π - η)) (ht₀ : t₀ ∈ Icc η (2 * π - η))
    (hcut : 2 * Real.arctan a < |t - t₀|) (hcut_upper : |t - t₀| < 2 * π - 2 * Real.arctan a)
    (ha_eta : 40 * a < (2 / π) * η) (hd : 0 < d_cut)
    (h4a_or : (4 * a ≤ d_cut ∧ d_cut ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t : ℂ)‖ ∧
      8 * a ^ 2 / d_cut < (2 / π) * η) ∨ |t - t₀| ≤ 8 * a) :
    let g := oymaRotG (Circle.exp t₀) θ a
    ‖g (Circle.exp t : ℂ)‖ = 1 ∧ g (Circle.exp t : ℂ) ≠ 1 := by
  intro g
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  obtain ⟨_, _, _, _, _, _, _, hunimod⟩ := oymaRotG_properties (Circle.exp t₀) hθ2 ha
  have harc : Circle.exp t ∈ oymaRotArc (Circle.exp t₀) a :=
    oymaRot_mem_rotArc_of_abs_sub ha hcut hcut_upper
  have hnorm1 : ‖g (Circle.exp t : ℂ)‖ = 1 := hunimod _ harc
  let ζ : Circle := ⟨g (Circle.exp t : ℂ), mem_sphere_zero_iff_norm.mpr hnorm1⟩
  have hζ_ne1 : ζ ≠ 1 := by
    rcases h4a_or with ⟨h4a, hd_le, hdη⟩ | hnear
    · have hst := (oymaRotG_c1_stability (Circle.exp t₀) hθ2 ha ha_tan ha_half hd h4a
        (by rw [Circle.norm_coe]) hd_le).1
      exact (circleLift_sub_angle_le ht hdη hst).1
    · have h8a_le : 8 * a ≤ π / 2 := by
        have hη_le : η ≤ π := by linarith [ht.1, ht.2]
        have h2 : (2 / π) * η ≤ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]; linarith
        linarith [Real.pi_gt_three, ha_eta, h2]
      have hnear_bd := oymaRotG_near_cut_dist_le t₀ hθ ha (by simpa [sub_eq_add_neg] using hcut)
        (hnear.trans h8a_le)
      have h5 : ‖(ζ : ℂ) - (Circle.exp t₀ : ℂ)‖ ≤ 40 * a := by
        have hsub : (Circle.exp (t₀ + (t - t₀)) : ℂ) = (Circle.exp t : ℂ) := by ring_nf
        change ‖g (Circle.exp t : ℂ) - (Circle.exp t₀ : ℂ)‖ ≤ 40 * a
        rw [← hsub]
        exact hnear_bd.trans (by linarith)
      exact (circleLift_sub_angle_le ht₀ ha_eta h5).1
  exact ⟨hnorm1, fun h1 ↦ hζ_ne1 (Subtype.ext (by simpa [ζ] using h1))⟩

/-! ### Section 3: Open-domain ball preimage under `oymaRotPsi` and single-cut capture -/

/-- Propagating a closed-ball neighborhood `closedBall (exp t) r_old ⊆ N` backward through
`oymaRotPsi ζ₀ θ a` when `exp t'` (`t' = g(t)`) has chord distance `≥ d` from `ζ₀`. -/
theorem oymaRotPsi_closedBall_preimage {t₀ θ a d r_old r_new t t' : ℝ}
    {Ω N : Set ℂ} (hθ : θ ∈ Ioo 0 (π / 4)) (ha : 0 < a)
    (hd0 : 0 < d) (hd2 : d ≤ 2) (ha_d : a ≤ (θ / 1024) * d)
    (hd_dist : d ≤ ‖(Circle.exp t₀ : ℂ) - (Circle.exp t' : ℂ)‖)
    (hΩ_sub : ∀ {d' : ℝ} {ξ : Circle}, 0 < d' → d' ≤ 2 → a ≤ (θ / 1024) * d' →
      d' ≤ ‖(Circle.exp t₀ : ℂ) - (ξ : ℂ)‖ →
      closedBall (ξ : ℂ) ((θ / 1024) * d') ⊆ Ω ∧
      ∀ w ∈ closedBall (ξ : ℂ) ((θ / 1024) * d'),
        ‖oymaRotPsi (Circle.exp t₀) θ a w - w‖ ≤ 64 * a ^ 2 / d' ∧
          ‖deriv (oymaRotPsi (Circle.exp t₀) θ a) w - 1‖ ≤ 64 * a ^ 2 / ((θ / 1024) * d' ^ 2))
    (hΩ_open : IsOpen Ω) (hpsi_diff : DifferentiableOn ℂ (oymaRotPsi (Circle.exp t₀) θ a) Ω)
    (hpsi_eq : oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ) = (Circle.exp t : ℂ))
    (hr_new_pos : 0 < r_new) (hr_cap : r_new ≤ (θ / 1024) * d)
    (hr_old : closedBall (Circle.exp t : ℂ) r_old ⊆ N)
    (hr_mul : (1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2)) * r_new ≤ r_old) :
    closedBall (Circle.exp t' : ℂ) r_new ⊆ Ω ∩ oymaRotPsi (Circle.exp t₀) θ a ⁻¹' N := by
  have hθ0 : 0 < θ := hθ.1
  obtain ⟨hcb_sub, hc1⟩ := hΩ_sub (ξ := Circle.exp t') hd0 hd2 ha_d hd_dist
  have hsub_rb : closedBall (Circle.exp t' : ℂ) r_new ⊆
      closedBall (Circle.exp t' : ℂ) ((θ / 1024) * d) :=
    Metric.closedBall_subset_closedBall hr_cap
  refine subset_inter (hsub_rb.trans hcb_sub) fun w hw ↦ hr_old ?_
  rw [Metric.mem_closedBall, Complex.dist_eq, ← hpsi_eq]
  have hconv := Convex.norm_image_sub_le_of_norm_deriv_le (f := oymaRotPsi (Circle.exp t₀) θ a)
    (s := closedBall (Circle.exp t' : ℂ) r_new)
    (C := 1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2))
    (fun z hz ↦ hpsi_diff.differentiableAt (hΩ_open.mem_nhds (hcb_sub (hsub_rb hz))))
    (fun z hz ↦ by
      have htri := norm_add_le (deriv (oymaRotPsi (Circle.exp t₀) θ a) z - 1) 1
      rw [sub_add_cancel, norm_one] at htri
      linarith [(hc1 z (hsub_rb hz)).2])
    (convex_closedBall _ _)
    (Metric.mem_closedBall_self hr_new_pos.le) hw
  have hw_r : ‖w - (Circle.exp t' : ℂ)‖ ≤ r_new := by
    simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
  calc ‖oymaRotPsi (Circle.exp t₀) θ a w - oymaRotPsi (Circle.exp t₀) θ a (Circle.exp t' : ℂ)‖
      ≤ (1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2)) * ‖w - (Circle.exp t' : ℂ)‖ := hconv
    _ ≤ (1 + 64 * a ^ 2 / ((θ / 1024) * d ^ 2)) * r_new :=
        mul_le_mul_of_nonneg_left hw_r (by positivity)
    _ ≤ r_old := hr_mul

/-- Single-cut mushroom construction: cuts `[j_lo, j_hi]` around midpoint `t₀ = (j_lo + j_hi) / 2`
by `cut = 2 * arctan ((1 + c_cut) * a)`, extracts the trimmed interior curve `C_set ⊆ ball 0 1`,
maps `oymaRotPsi '' C_set` inside `Circle.exp '' Icc j_lo j_hi`, and proves the measure bound
`ENNReal.ofReal ((1 - 4 * ε₁) * (π / 2) * (α + β)) ≤ μH[1] C_set`. -/
theorem oymaRotCurve_cut_capture {j_lo j_hi θ a c_cut ε₁ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ min (π / 8) (ε₁ * π / 2))
    (hε₁ : ε₁ ∈ Ioo 0 (1 / 16))
    (ha : 0 < a) (ha_le : a ≤ Real.tan (θ / 2) / 2)
    (hc_cut : c_cut ∈ Ioo 0 (1 / 16)) (hcc_eps : 4 * Real.sqrt (c_cut / 2) ≤ ε₁ / 4)
    (hca : (1 + c_cut) * a ≤ 1 / 2)
    (hδ_eps : oymaDelta θ a ≤ ε₁ / 8)
    (hδ_sq : oymaDelta θ a ^ 2 / 6 ≤ ε₁)
    (hj_cut : 2 * (1 + c_cut) * a ≤ (j_hi - j_lo) / 4)
    (hη_cut : 2 * Real.sin (Real.arctan a) < (2 / π) * (min j_lo (2 * π - j_hi)))
    (hj_lt : j_lo < j_hi) :
    let t₀ := (j_lo + j_hi) / 2
    let cut := 2 * Real.arctan ((1 + c_cut) * a)
    let δ := oymaDelta θ a
    let ζ₀ := Circle.exp t₀
    2 * Real.arctan a < cut ∧ cut ≤ (j_hi - j_lo) / 4 ∧
      ∃ α β : ℝ, δ < α ∧ α ≤ (1 + ε₁) * δ ∧ δ < β ∧ β ≤ (1 + ε₁) * δ ∧
        oymaRotG ζ₀ θ a (Circle.exp (t₀ - cut) : ℂ) = (Circle.exp (t₀ - α) : ℂ) ∧
        oymaRotG ζ₀ θ a (Circle.exp (t₀ + cut) : ℂ) = (Circle.exp (t₀ + β) : ℂ) ∧
        ∃ C_set : Set ℂ, IsCompact C_set ∧ C_set ⊆ ball (0 : ℂ) 1 ∧
          C_set ⊆ closedBall (ζ₀ : ℂ) (2 * δ) ∧
          oymaRotPsi ζ₀ θ a '' C_set ⊆ (((↑) : Circle → ℂ) '' (Circle.exp '' Icc j_lo j_hi)) ∧
          ENNReal.ofReal ((1 - 4 * ε₁) * (π / 2) * (α + β)) ≤ μH[1] C_set := by
  intro t₀ cut δ ζ₀
  have hθ4 : θ ∈ Ioo 0 (π / 4) := ⟨hθ_pos, lt_of_le_of_lt (hθ_le.trans (min_le_left _ _))
    (by linarith [Real.pi_pos])⟩
  have hθ2 : θ ∈ Ioo 0 (π / 2) := ⟨hθ_pos, lt_trans hθ4.2 (by linarith [Real.pi_pos])⟩
  have hε_c : ε₁ ∈ Ioo 0 (1 / 4) := ⟨hε₁.1, by linarith [hε₁.2]⟩
  obtain ⟨hcut_gt, hcut_le, α, β, hδα, hαub, hδβ, hβub, hα_eq, hβ_eq⟩ :=
    oymaRotG_cut_bounds t₀ hθ4 ha hc_cut hca hε_c hcc_eps hδ_eps
  obtain ⟨hφδ_pos, hφδ_lt, _, _, _, hloc, hbdry, _⟩ :=
    oymaRotCurve_properties ζ₀ hθ4 ha ha_le
  obtain ⟨s₁, s₂, hs₁_pos, hs₁₂, htrim⟩ :=
    oymaRotCurve_trim_length ζ₀ hθ4 ha ha_le ⟨hε₁.1, by linarith [hε₁.2]⟩
  let C_set : Set ℂ := oymaRotCurve ζ₀ θ a '' Icc s₁ s₂
  have hC_comp : IsCompact C_set := isCompact_Icc.image_of_continuousOn
    ((oymaRotCurve_properties ζ₀ hθ4 ha ha_le).2.2.1.continuousOn.mono
      fun r hr ↦ hs₁_pos.trans_le hr.1)
  have hC_ball : C_set ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨r, hr, rfl⟩; exact (hloc r (hs₁_pos.trans_le hr.1)).1
  have hC_cb : C_set ⊆ closedBall (ζ₀ : ℂ) (2 * δ) := by
    rintro _ ⟨r, hr, rfl⟩
    exact Metric.mem_closedBall.mpr
      (by rw [Complex.dist_eq]; exact (hloc r (hs₁_pos.trans_le hr.1)).2.le)
  have hC_psi : oymaRotPsi ζ₀ θ a '' C_set ⊆
      (((↑) : Circle → ℂ) '' (Circle.exp '' Icc j_lo j_hi)) := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨hn, hdist⟩ := hbdry r (hs₁_pos.trans_le hr.1)
    let ξ : Circle := ⟨oymaRotPsi ζ₀ θ a (oymaRotCurve ζ₀ θ a r), mem_sphere_zero_iff_norm.mpr hn⟩
    have ht₀_mem : t₀ ∈ Icc (min j_lo (2 * π - j_hi)) (2 * π - min j_lo (2 * π - j_hi)) := by
      refine ⟨(min_le_left _ _).trans (by dsimp [t₀]; linarith), ?_⟩
      have hmin : min j_lo (2 * π - j_hi) ≤ 2 * π - j_hi := min_le_right _ _
      dsimp [t₀]; linarith
    have hξ_dist : ‖(ξ : ℂ) - (Circle.exp t₀ : ℂ)‖ ≤ 2 * Real.sin (Real.arctan a) := by
      change ‖oymaRotPsi ζ₀ θ a (oymaRotCurve ζ₀ θ a r) - (ζ₀ : ℂ)‖ ≤ _
      rw [norm_sub_rev]; exact hdist.le
    obtain ⟨hξ_ne1, hξ_ang⟩ := circleLift_sub_angle_le ht₀_mem hη_cut hξ_dist
    have hsin_le : 2 * Real.sin (Real.arctan a) ≤ 2 * Real.arctan a := by
      linarith [Real.sin_le (Real.arctan_nonneg.mpr ha.le)]
    have hpi_le : (π / 2) * (2 * Real.sin (Real.arctan a)) ≤ π * Real.arctan a := by
      nlinarith [Real.pi_pos, hsin_le]
    have harc_mem : circleLift ξ ∈ Icc j_lo j_hi := by
      have h1 : |circleLift ξ - t₀| ≤ π * Real.arctan a := hξ_ang.trans hpi_le
      have hpi_4 : π * Real.arctan a ≤ (j_hi - j_lo) / 2 := by
        nlinarith [Real.pi_lt_four, Real.arctan_pos.mpr ha]
      rw [abs_sub_le_iff] at h1
      dsimp [t₀] at h1; exact ⟨by linarith, by linarith⟩
    refine ⟨ξ, ⟨circleLift ξ, harc_mem, (circleLift_properties.2.1 ξ hξ_ne1).2⟩, rfl⟩
  have hmeas_ge : ENNReal.ofReal ((1 - 4 * ε₁) * (π / 2) * (α + β)) ≤ μH[1] C_set := by
    refine le_trans ?_ htrim
    refine ENNReal.ofReal_le_ofReal ?_
    set φ := oymaBeta θ * (θ / 2)
    have hδpos : 0 < δ := by
      dsimp [δ]; rw [oymaDelta_def, oymaBeta_def]
      exact mul_pos (mul_pos two_pos (div_pos Real.pi_pos (by linarith [hθ2.2, Real.pi_pos])))
        (Real.arctan_pos.mpr ha)
    have hβ_le : oymaBeta θ ≤ 1 := by
      rw [oymaBeta_def]
      exact div_le_one_of_le₀ (by linarith [hθ2.2, Real.pi_pos]) (by linarith [hθ2.2, Real.pi_pos])
    have hφ_le : φ ≤ ε₁ * π / 4 := by
      have hθ_eps : θ ≤ ε₁ * π / 2 := hθ_le.trans (min_le_right _ _)
      dsimp [φ]; nlinarith [hβ_le, hθ_pos]
    have hδ_pi : δ ≤ ε₁ * π / 4 := by
      have h1 : 1 ≤ π := by linarith [Real.pi_gt_three]
      nlinarith [hδ_eps, hε₁.1]
    have hcos_pos : 0 < Real.cos (φ + δ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφδ_pos, Real.pi_pos], hφδ_lt⟩
    have hcos_le : Real.cos (φ + δ) ≤ 1 := Real.cos_le_one _
    have hsin_ge : (1 - ε₁) * δ ≤ Real.sin δ := by
      have hs := Real.sin_gt_sub_cube hδpos
      have h1 : δ - δ ^ 3 / 6 = δ * (1 - δ ^ 2 / 6) := by ring
      have h2 : δ * (1 - ε₁) ≤ δ * (1 - δ ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (by linarith) hδpos.le
      linarith
    have hsin_nn : 0 ≤ Real.sin δ :=
      le_trans (mul_nonneg (by linarith [hε₁.2]) hδpos.le) hsin_ge
    have hratio_ge : (1 - ε₁) / (1 + ε₁) * (α + β) ≤ 2 * Real.sin δ / Real.cos (φ + δ) := by
      have hαβ : α + β ≤ 2 * (1 + ε₁) * δ := by linarith
      have h1 : 2 * Real.sin δ ≤ 2 * Real.sin δ / Real.cos (φ + δ) :=
        (le_div_iff₀ hcos_pos).mpr (mul_le_of_le_one_right (by positivity) hcos_le)
      have h2 : (1 - ε₁) / (1 + ε₁) * (α + β) ≤ 2 * (1 - ε₁) * δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hε₁.1])]
        have hm := mul_le_mul_of_nonneg_left hαβ (by linarith [hε₁.2] : 0 ≤ 1 - ε₁)
        linarith
      exact (h2.trans (by linarith : 2 * (1 - ε₁) * δ ≤ 2 * Real.sin δ)).trans h1
    have hgap_ge : (1 - ε₁) * (π / 2) ≤ π / 2 - (φ + δ) := by linarith
    have hinv_ge : 1 - ε₁ ≤ 1 / (1 + ε₁) := by
      rw [le_div_iff₀ (by linarith [hε₁.1])]; nlinarith [sq_nonneg ε₁]
    have hprod : (1 - 4 * ε₁) ≤ (1 - ε₁) * ((1 - ε₁) / (1 + ε₁)) * (1 - ε₁) := by
      have h1 : (1 - ε₁) * (1 - ε₁) ≤ (1 - ε₁) / (1 + ε₁) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_ge (by linarith [hε₁.2])
      have h2 := list_prod_one_sub_ge [ε₁, ε₁, ε₁, ε₁] (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨hε₁.1.le, by linarith [hε₁.2]⟩)
      simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one] at h2
      have h3 : 1 - 4 * ε₁ ≤ (1 - ε₁) * (1 - ε₁) * (1 - ε₁) * (1 - ε₁) := by linarith
      have h4 : (1 - ε₁) * ((1 - ε₁) * (1 - ε₁)) * (1 - ε₁) ≤
          (1 - ε₁) * ((1 - ε₁) / (1 + ε₁)) * (1 - ε₁) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by linarith [hε₁.2])) (by linarith [hε₁.2])
      linarith
    have hαβ_nn : 0 ≤ α + β := by linarith
    have h1m_pos : 0 ≤ 1 - ε₁ := by linarith [hε₁.2]
    have h1p_pos : 0 ≤ 1 + ε₁ := by linarith [hε₁.1]
    have hdiv_nn : 0 ≤ 2 * Real.sin δ / Real.cos (φ + δ) := div_nonneg (by positivity) hcos_pos.le
    calc (1 - 4 * ε₁) * (π / 2) * (α + β)
        ≤ ((1 - ε₁) * ((1 - ε₁) / (1 + ε₁)) * (1 - ε₁)) * (π / 2) * (α + β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by positivity)) hαβ_nn
      _ = (1 - ε₁) * (((1 - ε₁) / (1 + ε₁) * (α + β)) * ((1 - ε₁) * (π / 2))) := by ring
      _ ≤ (1 - ε₁) * ((2 * Real.sin δ / Real.cos (φ + δ)) * (π / 2 - (φ + δ))) := by gcongr
  refine ⟨hcut_gt, hcut_le.trans hj_cut, α, β, hδα, hαub, hδβ, hβub, hα_eq, hβ_eq,
    C_set, hC_comp, hC_ball, hC_cb, hC_psi, hmeas_ge⟩

end Papers.arxiv_2608_12844

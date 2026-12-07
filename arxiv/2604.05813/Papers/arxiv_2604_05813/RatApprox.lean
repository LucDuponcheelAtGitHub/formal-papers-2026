module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rational Approximation and Near-Isometric Realization of Retraction Triples

This module formalizes the rational approximation and near-isometric rational realization lemmas
from Section 3 of Bąk, Garbulińska-Węgrzyn, and Popławski (`arXiv:2604.05813v1`), together with the
shared `MetricFun.restrict` and disjoint-union `bridgeMetricFun` constructions, under standard Lean
axioms.

## Main declarations

- `MetricFun.restrict`: restriction of an explicit metric `MetricFun α` to a subset `S : Set α`.
- `bridgeDist`, `bridgeMetricFun`: shortest-path metric on a disjoint union `α ⊕ β` across a
  finite nonempty bridge set.
- `exists_rat_approx_triple` (Lemma 3.1): arbitrarily close rational approximation
  `(ρ, p')` of a finite retraction triple `(M, r, p)` preserving rational distances on `X × X`.
- `exists_ratUrysohn_isometry_near` (Lemma 3.2): near-isometric realization of an
  almost-isometric finite rational space `A'` in `RationalUrysohn` close to a given embedding
  `i : A → CompleteUrysohn`.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

/-! ### Restriction of `MetricFun` and Internal Helpers -/

namespace MetricFun

/-- Restrict an explicit metric `M : MetricFun α` to a subset `S : Set α`. -/
@[expose] def restrict {α : Type*} (M : MetricFun α) (S : Set α) : MetricFun S where
  d x y := M.d x.1 y.1
  dist_self x := M.dist_self x.1
  eq_of_dist_eq_zero h := Subtype.ext (M.eq_of_dist_eq_zero h)
  dist_comm x y := M.dist_comm x.1 y.1
  dist_triangle x y z := M.dist_triangle x.1 y.1 z.1

lemma restrict_def {α : Type*} (M : MetricFun α) (S : Set α) :
    M.restrict S =
      ⟨fun x y ↦ M.d x.1 y.1, fun x ↦ M.dist_self x.1,
       fun h ↦ Subtype.ext (M.eq_of_dist_eq_zero h),
       fun x y ↦ M.dist_comm x.1 y.1, fun x y z ↦ M.dist_triangle x.1 y.1 z.1⟩ := rfl

@[simp, grind =]
lemma restrict_d {α : Type*} (M : MetricFun α) (S : Set α) (x y : S) :
    (M.restrict S).d x y = M.d x.1 y.1 := rfl

end MetricFun

private structure WithMetricFun {α : Type*} (M : MetricFun α) where
  val : α

private instance instFiniteWithMetricFun {α : Type*} [Finite α] (M : MetricFun α) :
    Finite (WithMetricFun M) :=
  Finite.of_injective WithMetricFun.val fun x y h ↦ by cases x; cases y; congr

private noncomputable instance instMetricSpaceWithMetricFun {α : Type*} (M : MetricFun α) :
    MetricSpace (WithMetricFun M) where
  dist x y := M.d x.val y.val
  dist_self x := M.dist_self x.val
  dist_comm x y := M.dist_comm x.val y.val
  dist_triangle x y z := M.dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by cases x; cases y; simpa using M.eq_of_dist_eq_zero h

private def IsRatVal (t : ℝ) : Prop := ∃ q : ℚ, t = (q : ℝ)
private lemma isRatVal_zero : IsRatVal 0 := ⟨0, by simp⟩
private lemma isRatVal_rat (q : ℚ) : IsRatVal (q : ℝ) := ⟨q, rfl⟩
private lemma isRatVal_add {a b : ℝ} (ha : IsRatVal a) (hb : IsRatVal b) : IsRatVal (a + b) := by
  rcases ha with ⟨q₁, rfl⟩; rcases hb with ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, by push_cast; rfl⟩
private lemma isRatVal_sub {a b : ℝ} (ha : IsRatVal a) (hb : IsRatVal b) : IsRatVal (a - b) := by
  rcases ha with ⟨q₁, rfl⟩; rcases hb with ⟨q₂, rfl⟩; exact ⟨q₁ - q₂, by push_cast; rfl⟩
private lemma isRatVal_neg {a : ℝ} (ha : IsRatVal a) : IsRatVal (-a) := by
  rcases ha with ⟨q, rfl⟩; exact ⟨-q, by push_cast; rfl⟩
private lemma isRatVal_add_rat_iff (t : ℝ) (q : ℚ) : IsRatVal (t + (q : ℝ)) ↔ IsRatVal t :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s - q, by push_cast; linarith⟩,
   fun ⟨r, hr⟩ ↦ ⟨r + q, by push_cast; linarith⟩⟩

private noncomputable def ratBetween (a b : ℝ) (h : a < b) : ℚ := (exists_rat_btwn h).choose
private lemma ratBetween_gt {a b : ℝ} (h : a < b) : a < (ratBetween a b h : ℝ) :=
  (exists_rat_btwn h).choose_spec.1
private lemma ratBetween_lt {a b : ℝ} (h : a < b) : (ratBetween a b h : ℝ) < b :=
  (exists_rat_btwn h).choose_spec.2

private noncomputable def minPos (S : Finset ℝ) : ℝ :=
  if h : (S.filter (0 < ·)).Nonempty then (S.filter (0 < ·)).min' h else 1
private lemma minPos_pos (S : Finset ℝ) : 0 < minPos S := by
  dsimp only [minPos]; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact one_pos
private lemma minPos_le {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) (hpos : 0 < x) : minPos S ≤ x := by
  have hm : x ∈ S.filter (0 < ·) := Finset.mem_filter.mpr ⟨hx, hpos⟩
  dsimp only [minPos]; split_ifs with h
  · exact Finset.min'_le _ _ hm
  · exact absurd ⟨x, hm⟩ h

/-! ### Shared Disjoint-Union Bridge Metric -/

/-- Shortest-path bridge distance across a finite nonempty index set `I` between metric spaces
`(α, M₁)` and `(β, M₂)` using bridge length `c`. -/
@[expose] noncomputable def bridgeDist {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) (c : ℝ)
    (u : α) (v : β) : ℝ :=
  I.inf' hIne fun k ↦ M₁.d u (f₁ k) + c + M₂.d (f₂ k) v

lemma bridgeDist_ge {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) (c : ℝ) (u : α) (v : β) :
    c ≤ bridgeDist M₁ M₂ I hIne f₁ f₂ c u v :=
  (Finset.le_inf'_iff hIne _).mpr fun k _ ↦ by
    linarith [M₁.dist_nonneg u (f₁ k), M₂.dist_nonneg (f₂ k) v]

lemma bridgeDist_anchor {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) (c : ℝ)
    {k : ι} (hk : k ∈ I) :
    bridgeDist M₁ M₂ I hIne f₁ f₂ c (f₁ k) (f₂ k) = c := by
  refine le_antisymm ?_ (bridgeDist_ge M₁ M₂ I hIne f₁ f₂ c (f₁ k) (f₂ k))
  have hle := Finset.inf'_le (s := I) (f := fun j ↦ M₁.d (f₁ k) (f₁ j) + c + M₂.d (f₂ j) (f₂ k)) hk
  rw [M₁.dist_self, M₂.dist_self, zero_add, add_zero] at hle; exact hle

/-- Disjoint-union bridge metric `MetricFun (α ⊕ β)` extending `M₁` on `α` and `M₂` on `β` with
`c`-bridges between `f₁ i` and `f₂ i` for `i ∈ I`. -/
@[expose] noncomputable def bridgeMetricFun {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) {c : ℝ} (_ : 0 < c)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, |M₁.d (f₁ i) (f₁ j) - M₂.d (f₂ i) (f₂ j)| ≤ 2 * c) :
    MetricFun (α ⊕ β) := by
  let br := bridgeDist M₁ M₂ I hIne f₁ f₂ c
  have hge : ∀ u v, c ≤ br u v := bridgeDist_ge M₁ M₂ I hIne f₁ f₂ c
  have hleft : ∀ u₁ u₂ v, br u₁ v ≤ M₁.d u₁ u₂ + br u₂ v := fun u₁ u₂ v ↦ by
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hIne
      fun k ↦ M₁.d u₂ (f₁ k) + c + M₂.d (f₂ k) v
    have hle : br u₁ v ≤ M₁.d u₁ (f₁ k) + c + M₂.d (f₂ k) v :=
      Finset.inf'_le (s := I) (f := fun j ↦ M₁.d u₁ (f₁ j) + c + M₂.d (f₂ j) v) hk
    have hbr₂ : br u₂ v = M₁.d u₂ (f₁ k) + c + M₂.d (f₂ k) v := hkeq
    linarith [M₁.dist_triangle u₁ u₂ (f₁ k)]
  have hright : ∀ u v₁ v₂, br u v₁ ≤ br u v₂ + M₂.d v₂ v₁ := fun u v₁ v₂ ↦ by
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hIne
      fun k ↦ M₁.d u (f₁ k) + c + M₂.d (f₂ k) v₂
    have hle : br u v₁ ≤ M₁.d u (f₁ k) + c + M₂.d (f₂ k) v₁ :=
      Finset.inf'_le (s := I) (f := fun j ↦ M₁.d u (f₁ j) + c + M₂.d (f₂ j) v₁) hk
    have hbr₂ : br u v₂ = M₁.d u (f₁ k) + c + M₂.d (f₂ k) v₂ := hkeq
    linarith [M₂.dist_triangle (f₂ k) v₂ v₁]
  have htwo_l : ∀ u₁ u₂ v, M₁.d u₁ u₂ ≤ br u₁ v + br u₂ v := fun u₁ u₂ v ↦ by
    obtain ⟨k₁, hk₁, hkeq₁⟩ := Finset.exists_mem_eq_inf' hIne
      fun k ↦ M₁.d u₁ (f₁ k) + c + M₂.d (f₂ k) v
    obtain ⟨k₂, hk₂, hkeq₂⟩ := Finset.exists_mem_eq_inf' hIne
      fun k ↦ M₁.d u₂ (f₁ k) + c + M₂.d (f₂ k) v
    have hbr₁ : br u₁ v = M₁.d u₁ (f₁ k₁) + c + M₂.d (f₂ k₁) v := hkeq₁
    have hbr₂ : br u₂ v = M₁.d u₂ (f₁ k₂) + c + M₂.d (f₂ k₂) v := hkeq₂
    have h12 := (abs_le.mp (hdist k₁ hk₁ k₂ hk₂)).2
    have htv : M₂.d (f₂ k₁) (f₂ k₂) ≤ M₂.d (f₂ k₁) v + M₂.d (f₂ k₂) v := by
      simpa [M₂.dist_comm v (f₂ k₂)] using M₂.dist_triangle (f₂ k₁) v (f₂ k₂)
    have ht1 := M₁.dist_triangle u₁ (f₁ k₁) u₂; have ht2 := M₁.dist_triangle (f₁ k₁) (f₁ k₂) u₂
    rw [M₁.dist_comm (f₁ k₂) u₂] at ht2
    linarith
  have htwo_r : ∀ v₁ v₂ u, M₂.d v₁ v₂ ≤ br u v₁ + br u v₂ := fun v₁ v₂ u ↦ by
    obtain ⟨k₁, hk₁, hkeq₁⟩ := Finset.exists_mem_eq_inf' hIne
      fun k ↦ M₁.d u (f₁ k) + c + M₂.d (f₂ k) v₁
    obtain ⟨k₂, hk₂, hkeq₂⟩ := Finset.exists_mem_eq_inf' hIne
      fun k ↦ M₁.d u (f₁ k) + c + M₂.d (f₂ k) v₂
    have hbr₁ : br u v₁ = M₁.d u (f₁ k₁) + c + M₂.d (f₂ k₁) v₁ := hkeq₁
    have hbr₂ : br u v₂ = M₁.d u (f₁ k₂) + c + M₂.d (f₂ k₂) v₂ := hkeq₂
    have h12 : M₂.d (f₂ k₁) (f₂ k₂) - M₁.d (f₁ k₁) (f₁ k₂) ≤ 2 * c := by
      linarith [(abs_le.mp (hdist k₁ hk₁ k₂ hk₂)).1]
    have htu : M₁.d (f₁ k₁) (f₁ k₂) ≤ M₁.d u (f₁ k₁) + M₁.d u (f₁ k₂) := by
      simpa [M₁.dist_comm (f₁ k₁) u] using M₁.dist_triangle (f₁ k₁) u (f₁ k₂)
    have ht1 := M₂.dist_triangle v₁ (f₂ k₁) v₂; have ht2 := M₂.dist_triangle (f₂ k₁) (f₂ k₂) v₂
    rw [M₂.dist_comm v₁ (f₂ k₁)] at ht1
    linarith
  exact
    { d := fun x y ↦ match x, y with
        | Sum.inl u₁, Sum.inl u₂ => M₁.d u₁ u₂ | Sum.inr v₁, Sum.inr v₂ => M₂.d v₁ v₂
        | Sum.inl u, Sum.inr v => br u v | Sum.inr v, Sum.inl u => br u v
      dist_self := fun x ↦ by cases x <;> simp [M₁.dist_self, M₂.dist_self]
      eq_of_dist_eq_zero := fun {x y} h0 ↦ by
        cases x with
        | inl u₁ => cases y with
          | inl u₂ => exact congrArg Sum.inl (M₁.eq_of_dist_eq_zero h0)
          | inr v₂ => exfalso; linarith [hge u₁ v₂]
        | inr v₁ => cases y with
          | inl u₂ => exfalso; linarith [hge u₂ v₁]
          | inr v₂ => exact congrArg Sum.inr (M₂.eq_of_dist_eq_zero h0)
      dist_comm := fun x y ↦ by cases x <;> cases y <;> simp [M₁.dist_comm, M₂.dist_comm]
      dist_triangle := fun x y z ↦ by
        cases x with
        | inl u₁ => cases y with
          | inl u₂ => cases z with
            | inl u₃ => exact M₁.dist_triangle u₁ u₂ u₃ | inr v₃ => exact hleft u₁ u₂ v₃
          | inr v₂ => cases z with
            | inl u₃ => exact htwo_l u₁ u₃ v₂ | inr v₃ => linarith [hright u₁ v₃ v₂]
        | inr v₁ => cases y with
          | inl u₂ => cases z with
            | inl u₃ => have h := hleft u₃ u₂ v₁; rw [M₁.dist_comm u₃ u₂] at h; linarith
            | inr v₃ => exact htwo_r v₁ v₃ u₂
          | inr v₂ => cases z with
            | inl u₃ => have h := hright u₃ v₁ v₂; rw [M₂.dist_comm v₂ v₁] at h; linarith
            | inr v₃ => exact M₂.dist_triangle v₁ v₂ v₃ }

@[simp, grind =]
lemma bridgeMetricFun_d_inl_inl {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, |M₁.d (f₁ i) (f₁ j) - M₂.d (f₂ i) (f₂ j)| ≤ 2 * c) (u₁ u₂ : α) :
    (bridgeMetricFun M₁ M₂ I hIne f₁ f₂ hc hdist).d (Sum.inl u₁) (Sum.inl u₂) = M₁.d u₁ u₂ := rfl

@[simp, grind =]
lemma bridgeMetricFun_d_inr_inr {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, |M₁.d (f₁ i) (f₁ j) - M₂.d (f₂ i) (f₂ j)| ≤ 2 * c) (v₁ v₂ : β) :
    (bridgeMetricFun M₁ M₂ I hIne f₁ f₂ hc hdist).d (Sum.inr v₁) (Sum.inr v₂) = M₂.d v₁ v₂ := rfl

@[simp, grind =]
lemma bridgeMetricFun_d_inl_inr {α β ι : Type*} (M₁ : MetricFun α) (M₂ : MetricFun β)
    (I : Finset ι) (hIne : I.Nonempty) (f₁ : ι → α) (f₂ : ι → β) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ i ∈ I, ∀ j ∈ I, |M₁.d (f₁ i) (f₁ j) - M₂.d (f₂ i) (f₂ j)| ≤ 2 * c)
    (u : α) (v : β) :
    (bridgeMetricFun M₁ M₂ I hIne f₁ f₂ hc hdist).d (Sum.inl u) (Sum.inr v) =
      bridgeDist M₁ M₂ I hIne f₁ f₂ c u v := rfl

/-! ### Rational Approximation of Finite Retraction Triples -/

private lemma exists_dyadic_strict_metric {Z : Type*} [Finite Z] (M : MetricFun Z) (r : Z → Z)
    (hr_lip : ∀ x y, M.d (r x) (r y) ≤ M.d x y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : MetricFun Z,
      (∀ x y : Z, IsRatVal (η.d x y) ↔ IsRatVal (M.d x y)) ∧
      (∀ x y : Z, IsRatVal (M.d x y) → η.d x y = M.d x y) ∧
      (∀ x y : Z, M.d x y ≤ η.d x y ∧ η.d x y ≤ M.d x y + δ) ∧
      (∀ x y : Z, η.d (r x) (r y) ≤ η.d x y) ∧
      (∀ x y z : Z, x ≠ y → y ≠ z → η.d x z = η.d x y + η.d y z →
        IsRatVal (η.d x y) ∧ IsRatVal (η.d y z) ∧ IsRatVal (η.d x z)) := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  let irrVals : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ).image fun p : Z × Z ↦ M.d p.1 p.2).filter (fun t ↦ ¬ IsRatVal t)
  let idx : ℝ → ℕ := fun t ↦ (irrVals.filter (· < t)).card + 1
  have hidx_lt : ∀ {t₁ t₂ : ℝ}, t₁ ∈ irrVals → t₁ < t₂ → idx t₁ < idx t₂ := fun {t₁ t₂} ht₁ hlt ↦ by
    apply Nat.add_lt_add_right; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
      lt_trans (Finset.mem_filter.mp hv).2 hlt⟩, fun heq ↦ ?_⟩
    have hm : t₁ ∈ irrVals.filter (· < t₂) := Finset.mem_filter.mpr ⟨ht₁, hlt⟩
    rw [← heq, Finset.mem_filter] at hm; exact lt_irrefl t₁ hm.2
  let ε₁ := minPos (((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ).image
    fun p : (Z × Z) × Z ↦ M.d p.1.1 p.1.2 + M.d p.1.2 p.2 - M.d p.1.1 p.2)
  let ε₂ := minPos ((Finset.univ ×ˢ Finset.univ).image
    fun p : Z × Z ↦ M.d p.1 p.2 - M.d (r p.1) (r p.2))
  have hε₁_pos : 0 < ε₁ := minPos_pos _; have hε₂_pos : 0 < ε₂ := minPos_pos _
  have hbound_pos : 0 < min δ (min ε₁ ε₂) / 2 := by positivity
  let q₀ : ℚ := ratBetween 0 (min δ (min ε₁ ε₂) / 2) hbound_pos
  have hq₀_pos : 0 < (q₀ : ℝ) := ratBetween_gt hbound_pos
  have hq₀_lt : (q₀ : ℝ) < min δ (min ε₁ ε₂) / 2 := ratBetween_lt hbound_pos
  have hδ₀_δ : (q₀ : ℝ) < δ := hq₀_lt.trans_le (by linarith [min_le_left δ (min ε₁ ε₂)])
  have hδ₀_ε₁ : (q₀ : ℝ) < ε₁ / 2 :=
    hq₀_lt.trans_le (by linarith [min_le_right δ (min ε₁ ε₂), min_le_left ε₁ ε₂])
  have hδ₀_ε₂ : (q₀ : ℝ) < ε₂ / 2 :=
    hq₀_lt.trans_le (by linarith [min_le_right δ (min ε₁ ε₂), min_le_right ε₁ ε₂])
  let step : ℝ → ℝ := fun t ↦ if IsRatVal t then t else t + (q₀ : ℝ) / (2 : ℝ) ^ idx t
  have hstep_ge : ∀ t, t ≤ step t := fun t ↦ by
    dsimp only [step]; split_ifs
    · exact le_rfl
    · linarith [show 0 < (q₀ : ℝ) / (2 : ℝ) ^ idx t by positivity]
  have hstep_le : ∀ t, step t ≤ t + (q₀ : ℝ) := fun t ↦ by
    dsimp only [step]; split_ifs
    · linarith
    · have hp : (2 : ℝ) ≤ (2 : ℝ) ^ idx t := by
        dsimp only [idx]; rw [pow_succ]
        linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := (irrVals.filter (· < t)).card)]
      linarith [div_le_div_of_nonneg_left hq₀_pos.le (by norm_num : (0 : ℝ) < 2) hp]
  have hstep_rat_iff : ∀ t, IsRatVal (step t) ↔ IsRatVal t := fun t ↦ by
    dsimp only [step]; split_ifs with ht
    · exact ⟨fun _ ↦ ht, fun _ ↦ ht⟩
    · have hq : (q₀ : ℝ) / (2 : ℝ) ^ idx t = ((q₀ / 2 ^ idx t : ℚ) : ℝ) := by push_cast; rfl
      rw [hq, isRatVal_add_rat_iff]
  have htri_strict : ∀ x y z : Z, x ≠ y → y ≠ z →
      (¬ IsRatVal (M.d x y) ∨ ¬ IsRatVal (M.d y z) ∨ ¬ IsRatVal (M.d x z)) →
      step (M.d x z) < step (M.d x y) + step (M.d y z) := fun x y z hxy hyz hirr ↦ by
    rcases lt_or_eq_of_le (M.dist_triangle x y z) with hlt | heq
    · have h1 : ε₁ ≤ M.d x y + M.d y z - M.d x z :=
        minPos_le (Finset.mem_image.mpr ⟨((x, y), z), by simp, rfl⟩) (by linarith)
      linarith [hstep_le (M.d x z), hstep_ge (M.d x y), hstep_ge (M.d y z)]
    · by_cases hxz_rat : IsRatVal (M.d x z)
      · have hxz_eq : step (M.d x z) = M.d x z := by dsimp only [step]; split_ifs; rfl
        have hpos_irr : ∀ t, ¬ IsRatVal t → t < step t := fun t ht ↦ by
          dsimp only [step]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
          linarith [show 0 < (q₀ : ℝ) / (2 : ℝ) ^ idx t by positivity]
        rcases hirr with h | h | h
        · linarith [hpos_irr _ h, hstep_ge (M.d y z)]
        · linarith [hpos_irr _ h, hstep_ge (M.d x y)]
        · exact absurd hxz_rat h
      · have hxz_eq : step (M.d x z) = M.d x z + (q₀ : ℝ) / (2 : ℝ) ^ idx (M.d x z) := by
          dsimp only [step]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hxz_rat
        have hedge : ∀ (u v : Z) (s : ℝ), 0 < s → M.d x z = M.d u v + s →
            ¬ IsRatVal (M.d u v) → step (M.d x z) < step (M.d u v) + s :=
          fun u v s hs hsum huv_irr ↦ by
            have hm : M.d u v ∈ irrVals :=
              Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), by simp, rfl⟩, huv_irr⟩
            have hdiv : (q₀ : ℝ) / (2 : ℝ) ^ idx (M.d x z) < (q₀ : ℝ) / (2 : ℝ) ^ idx (M.d u v) :=
              div_lt_div_of_pos_left hq₀_pos (by positivity)
                (pow_lt_pow_right₀ (by norm_num) (hidx_lt hm (by linarith)))
            have huv_eq : step (M.d u v) = M.d u v + (q₀ : ℝ) / (2 : ℝ) ^ idx (M.d u v) := by
              dsimp only [step]; exact ite_eq_right_iff.mpr fun h ↦ absurd h huv_irr
            linarith
        by_cases hxy_rat : IsRatVal (M.d x y)
        · have hyz_irr : ¬ IsRatVal (M.d y z) := fun h ↦ hxz_rat (heq ▸ isRatVal_add hxy_rat h)
          linarith [hedge y z (M.d x y) (M.dist_pos_of_ne hxy)
            (by linarith : M.d x z = M.d y z + M.d x y) hyz_irr, hstep_ge (M.d x y)]
        · linarith [hedge x y (M.d y z) (M.dist_pos_of_ne hyz) heq hxy_rat, hstep_ge (M.d y z)]
  have hself : ∀ x : Z, step (M.d x x) = 0 := fun x ↦ by
    dsimp only [step]; rw [M.dist_self x]; split_ifs with h
    · rfl
    · exact absurd isRatVal_zero h
  let η : MetricFun Z :=
    { d := fun x y ↦ step (M.d x y), dist_self := hself
      eq_of_dist_eq_zero := fun {x y} h0 ↦
        M.eq_of_dist_eq_zero (by linarith [M.dist_nonneg x y, hstep_ge (M.d x y)])
      dist_comm := fun x y ↦ by rw [M.dist_comm x y]
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y
        · subst hxy; rw [hself]; linarith
        by_cases hyz : y = z
        · subst hyz; rw [hself]; linarith
        by_cases hall : IsRatVal (M.d x y) ∧ IsRatVal (M.d y z) ∧ IsRatVal (M.d x z)
        · dsimp only [step]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hall.1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hall.2.1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hall.2.2 h]
          exact M.dist_triangle x y z
        · exact le_of_lt (htri_strict x y z hxy hyz (by tauto)) }
  refine ⟨η, fun x y ↦ hstep_rat_iff (M.d x y),
    fun x y hr ↦ by dsimp only [η, step]; split_ifs; rfl,
    fun x y ↦ ⟨hstep_ge (M.d x y), by linarith [hstep_le (M.d x y)]⟩, fun x y ↦ ?_,
    fun x y z hxy hyz heq ↦ ?_⟩
  · rcases lt_or_eq_of_le (hr_lip x y) with hlt | heq
    · have h1 : ε₂ ≤ M.d x y - M.d (r x) (r y) :=
        minPos_le (Finset.mem_image.mpr ⟨(x, y), by simp, rfl⟩) (by linarith)
      change step (M.d (r x) (r y)) ≤ step (M.d x y)
      linarith [hstep_le (M.d (r x) (r y)), hstep_ge (M.d x y)]
    · change step (M.d (r x) (r y)) ≤ step (M.d x y); rw [heq]
  · rw [hstep_rat_iff, hstep_rat_iff, hstep_rat_iff]
    by_contra hnot; exact ne_of_lt (htri_strict x y z hxy hyz (by tauto)) heq

/-- **Rational approximation of finite retraction triples**: given a finite type `Z`, a subset
`X : Set Z` on which `M : MetricFun Z` takes rational values, a retraction triple `(r, p)` for `M`,
and `ε > 0`, there exist a rational metric `ρ : MetricFun Z` and a rational-valued function
`p' : Z → ℝ` such that `ρ.IsTriple r p'`, `ρ` agrees with `M` on `X × X`,
`M.d x y ≤ ρ.d x y ≤ M.d x y + ε` for all `x, y : Z`, and `|p' z - p z| < ε` for all `z : Z`. -/
theorem exists_rat_approx_triple {Z : Type*} [Finite Z] (X : Set Z) (M : MetricFun Z)
    (hXrat : ∀ x ∈ X, ∀ y ∈ X, ∃ q : ℚ, M.d x y = (q : ℝ))
    (r : Z → Z) (p : Z → ℝ) (htr : M.IsTriple r p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : MetricFun Z) (p' : Z → ℝ),
      ρ.IsRational ∧ (∀ z : Z, ∃ q : ℚ, p' z = (q : ℝ)) ∧ ρ.IsTriple r p' ∧
      (∀ x ∈ X, ∀ y ∈ X, ρ.d x y = M.d x y) ∧
      (∀ x y : Z, M.d x y ≤ ρ.d x y ∧ ρ.d x y ≤ M.d x y + ε) ∧
      (∀ z : Z, |p' z - p z| < ε) := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  obtain ⟨η, hη_rat_iff, hη_eq_of_rat, hη_bounds, hη_r_lip, hη_strict⟩ :=
    exists_dyadic_strict_metric M r htr.r_lip (by positivity : 0 < ε / 8)
  let ε₃ := minPos (((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ).image
    fun q : (Z × Z) × Z ↦ η.d q.1.1 q.1.2 + η.d q.1.2 q.2 - η.d q.1.1 q.2)
  let ε₄ := minPos ((Finset.univ ×ˢ Finset.univ).image
    fun q : Z × Z ↦ η.d q.1 q.2 - η.d (r q.1) (r q.2))
  have hε₃_pos : 0 < ε₃ := minPos_pos _; have hε₄_pos : 0 < ε₄ := minPos_pos _
  let ε₅ : ℝ := min (ε / 8) (min ε₃ ε₄); have hε₅_pos : 0 < ε₅ := by positivity
  let e : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let ordPair : Z → Z → Z × Z := fun x y ↦ if (e x).1 ≤ (e y).1 then (x, y) else (y, x)
  have hord_comm : ∀ x y : Z, ordPair x y = ordPair y x := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hne : (e x).1 ≠ (e y).1 := fun h ↦ hxy (e.injective (Fin.ext h))
      dsimp only [ordPair]; split_ifs <;> first | rfl | omega
  have hord_d : ∀ x y : Z, η.d (ordPair x y).1 (ordPair x y).2 = η.d x y := fun x y ↦ by
    dsimp only [ordPair]; split_ifs; exacts [rfl, η.dist_comm y x]
  have hord_fix : ∀ x y : Z,
      (r (ordPair x y).1 = (ordPair x y).1 ∧ r (ordPair x y).2 = (ordPair x y).2) ↔
        (r x = x ∧ r y = y) := fun x y ↦ by
    dsimp only [ordPair]; split_ifs; exacts [Iff.rfl, and_comm]
  let chooseRho : Z × Z → ℝ := fun q ↦
    if IsRatVal (η.d q.1 q.2) then η.d q.1 q.2
    else if r q.1 = q.1 ∧ r q.2 = q.2 then
      (ratBetween (η.d q.1 q.2) (η.d q.1 q.2 + ε₅ / 2) (by linarith) : ℝ)
    else (ratBetween (η.d q.1 q.2 + ε₅ / 2) (η.d q.1 q.2 + ε₅) (by linarith) : ℝ)
  have hcr_bounds : ∀ q : Z × Z, η.d q.1 q.2 ≤ chooseRho q ∧ chooseRho q < η.d q.1 q.2 + ε₅ :=
    fun q ↦ by
      dsimp only [chooseRho]; split_ifs
      · exact ⟨le_rfl, by linarith⟩
      · have h1 := ratBetween_gt (by linarith : η.d q.1 q.2 < η.d q.1 q.2 + ε₅ / 2)
        have h2 := ratBetween_lt (by linarith : η.d q.1 q.2 < η.d q.1 q.2 + ε₅ / 2)
        exact ⟨h1.le, by linarith⟩
      · have h1 := ratBetween_gt (by linarith : η.d q.1 q.2 + ε₅ / 2 < η.d q.1 q.2 + ε₅)
        have h2 := ratBetween_lt (by linarith : η.d q.1 q.2 + ε₅ / 2 < η.d q.1 q.2 + ε₅)
        exact ⟨by linarith, h2⟩
  let ρ_fn : Z → Z → ℝ := fun x y ↦ chooseRho (ordPair x y)
  have hρ_rat : ∀ x y : Z, IsRatVal (ρ_fn x y) := fun x y ↦ by
    dsimp only [ρ_fn, chooseRho]; split_ifs with h1
    · exact h1
    · exact isRatVal_rat _
    · exact isRatVal_rat _
  have hρ_of_rat : ∀ x y : Z, IsRatVal (η.d x y) → ρ_fn x y = η.d x y := fun x y hr ↦ by
    have hr' : IsRatVal (η.d (ordPair x y).1 (ordPair x y).2) := by rwa [hord_d]
    dsimp only [ρ_fn, chooseRho]; split_ifs; exact hord_d x y
  have hρ_bounds_η : ∀ x y : Z, η.d x y ≤ ρ_fn x y ∧ ρ_fn x y < η.d x y + ε₅ := fun x y ↦ by
    have hb := hcr_bounds (ordPair x y); rwa [hord_d x y] at hb
  have hρ_fix_lt : ∀ x y : Z, ¬ IsRatVal (η.d x y) → r x = x ∧ r y = y →
      ρ_fn x y < η.d x y + ε₅ / 2 := fun x y hnr hfx ↦ by
    have hnr' : ¬ IsRatVal (η.d (ordPair x y).1 (ordPair x y).2) := by rwa [hord_d]
    have hfx' := (hord_fix x y).mpr hfx
    have h : chooseRho (ordPair x y) < η.d (ordPair x y).1 (ordPair x y).2 + ε₅ / 2 := by
      dsimp only [chooseRho]; split_ifs; exact ratBetween_lt _
    rwa [hord_d x y] at h
  have hρ_notfix_gt : ∀ x y : Z, ¬ IsRatVal (η.d x y) → ¬ (r x = x ∧ r y = y) →
      η.d x y + ε₅ / 2 < ρ_fn x y := fun x y hnr hnfx ↦ by
    have hnr' : ¬ IsRatVal (η.d (ordPair x y).1 (ordPair x y).2) := by rwa [hord_d]
    have hnfx' : ¬ (r (ordPair x y).1 = (ordPair x y).1 ∧ r (ordPair x y).2 = (ordPair x y).2) :=
      fun hf ↦ hnfx ((hord_fix x y).mp hf)
    have h : η.d (ordPair x y).1 (ordPair x y).2 + ε₅ / 2 < chooseRho (ordPair x y) := by
      dsimp only [chooseRho]; split_ifs; exact ratBetween_gt _
    rwa [hord_d x y] at h
  have hρ_self : ∀ x : Z, ρ_fn x x = 0 := fun x ↦ by
    rw [hρ_of_rat x x (by rw [η.dist_self]; exact isRatVal_zero), η.dist_self]
  let ρ : MetricFun Z :=
    { d := ρ_fn, dist_self := hρ_self
      eq_of_dist_eq_zero := fun {x y} h0 ↦
        η.eq_of_dist_eq_zero (by linarith [η.dist_nonneg x y, (hρ_bounds_η x y).1])
      dist_comm := fun x y ↦ congrArg chooseRho (hord_comm x y)
      dist_triangle := fun x y z ↦ by
        by_cases hxy : x = y
        · subst hxy; rw [hρ_self]; linarith
        by_cases hyz : y = z
        · subst hyz; rw [hρ_self]; linarith
        rcases lt_or_eq_of_le (η.dist_triangle x y z) with hlt | heq
        · have h1 : ε₃ ≤ η.d x y + η.d y z - η.d x z :=
            minPos_le (Finset.mem_image.mpr ⟨((x, y), z), by simp, rfl⟩) (by linarith)
          have h2 : ε₅ ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
          linarith [(hρ_bounds_η x z).2, (hρ_bounds_η x y).1, (hρ_bounds_η y z).1]
        · obtain ⟨hr1, hr2, hr3⟩ := hη_strict x y z hxy hyz heq
          rw [hρ_of_rat x y hr1, hρ_of_rat y z hr2, hρ_of_rat x z hr3, heq] }
  have hρ_r_lip : ∀ x y : Z, ρ.d (r x) (r y) ≤ ρ.d x y := fun x y ↦ by
    rcases lt_or_eq_of_le (hη_r_lip x y) with hlt | heq
    · have h1 : ε₄ ≤ η.d x y - η.d (r x) (r y) :=
        minPos_le (Finset.mem_image.mpr ⟨(x, y), by simp, rfl⟩) (by linarith)
      have h2 : ε₅ ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
      change ρ_fn (r x) (r y) ≤ ρ_fn x y
      linarith [(hρ_bounds_η (r x) (r y)).2, (hρ_bounds_η x y).1]
    · by_cases hrat : IsRatVal (η.d x y)
      · change ρ_fn (r x) (r y) ≤ ρ_fn x y
        rw [hρ_of_rat (r x) (r y) (heq.symm ▸ hrat), hρ_of_rat x y hrat, heq]
      · by_cases hfx : r x = x ∧ r y = y
        · change ρ_fn (r x) (r y) ≤ ρ_fn x y; rw [hfx.1, hfx.2]
        · change ρ_fn (r x) (r y) ≤ ρ_fn x y
          linarith [hρ_fix_lt (r x) (r y) (heq.symm ▸ hrat) ⟨htr.r_idem x, htr.r_idem y⟩,
            hρ_notfix_gt x y hrat hfx]
  have hρ_M_bounds : ∀ x y : Z, M.d x y ≤ ρ.d x y ∧ ρ.d x y ≤ M.d x y + ε / 4 := fun x y ↦ by
    have h1 : ε₅ ≤ ε / 8 := min_le_left _ _
    change M.d x y ≤ ρ_fn x y ∧ ρ_fn x y ≤ M.d x y + ε / 4
    exact ⟨by linarith [(hη_bounds x y).1, (hρ_bounds_η x y).1],
      by linarith [(hη_bounds x y).2, (hρ_bounds_η x y).2]⟩
  let p₀ : Z → ℝ := fun z ↦ max (p z) (ρ.d z (r z) / 2)
  have hp₀_nonneg : ∀ z : Z, 0 ≤ p₀ z := fun z ↦ (htr.p_nonneg z).trans (le_max_left _ _)
  have hp₀_zero_iff : ∀ z : Z, p₀ z = 0 ↔ r z = z := fun z ↦
    ⟨fun h0 ↦ (htr.p_zero_iff z).mp (le_antisymm ((le_max_left _ _).trans h0.le) (htr.p_nonneg z)),
     fun hrz ↦ by
       dsimp only [p₀]; rw [(htr.p_zero_iff z).mpr hrz, hrz, ρ.dist_self, zero_div, max_self]⟩
  have hp₀_diff : ∀ z : Z, 0 ≤ p₀ z - p z ∧ p₀ z - p z ≤ ε / 8 := fun z ↦
    ⟨sub_nonneg.mpr (le_max_left _ _), by
      have hmax : p₀ z ≤ p z + ε / 8 :=
        max_le (by linarith) (by linarith [(hρ_M_bounds z (r z)).2, htr.dist_r_le_two_mul_p z])
      linarith⟩
  have hp₀_lip : ∀ x y : Z, |p₀ x - p₀ y| ≤ ρ.d x y := by
    have haux : ∀ x y : Z, p₀ x - p₀ y ≤ ρ.d x y := fun x y ↦ by
      have hp_xy : p x ≤ p₀ y + ρ.d x y := by
        linarith [(abs_le.mp (htr.p_lip x y)).2, (hρ_M_bounds x y).1,
          le_max_left (p y) (ρ.d y (r y) / 2)]
      have hg_xy : ρ.d x (r x) / 2 ≤ p₀ y + ρ.d x y := by
        have hrl : ρ.d (r y) (r x) ≤ ρ.d x y := by rw [ρ.dist_comm (r y) (r x)]; exact hρ_r_lip x y
        linarith [ρ.dist_triangle x y (r x), ρ.dist_triangle y (r y) (r x),
          le_max_right (p y) (ρ.d y (r y) / 2)]
      linarith [max_le hp_xy hg_xy]
    intro x y; rw [abs_le]; exact ⟨by linarith [haux y x, ρ.dist_comm x y], haux x y⟩
  let S : Setoid Z :=
    { r := fun x y ↦ IsRatVal (p₀ x - p₀ y)
      iseqv :=
        { refl := fun x ↦ by rw [sub_self]; exact isRatVal_zero
          symm := fun h ↦ by have := isRatVal_neg h; rwa [neg_sub] at this
          trans := fun h1 h2 ↦ by have := isRatVal_add h1 h2; convert this using 1; ring } }
  have hstrict_coset : ∀ x y : Z, ¬ S.r x y → 0 < ρ.d x y - |p₀ x - p₀ y| := fun x y hns ↦ by
    rcases lt_or_eq_of_le (hp₀_lip x y) with hlt | heq
    · linarith
    · exfalso; apply hns; obtain ⟨q, hq⟩ := hρ_rat x y
      change |p₀ x - p₀ y| = ρ_fn x y at heq; rw [hq] at heq
      rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
      · exact ⟨q, hpos⟩
      · exact ⟨-q, by push_cast; exact hneg⟩
  let S₅ : Finset ℝ := ((Finset.univ ×ˢ Finset.univ).filter fun q : Z × Z ↦ ¬ S.r q.1 q.2).image
    fun q ↦ ρ.d q.1 q.2 - |p₀ q.1 - p₀ q.2|
  let σ : ℝ := minPos S₅; have hσ_pos : 0 < σ := minPos_pos S₅
  have hσ_le : ∀ x y : Z, ¬ S.r x y → σ ≤ ρ.d x y - |p₀ x - p₀ y| := fun x y hns ↦
    minPos_le (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨by simp, hns⟩, rfl⟩)
      (hstrict_coset x y hns)
  let δ : ℝ := min (σ / 2) (ε / 2); have hδ_pos : 0 < δ := by positivity
  let rep : Z → Z := fun z ↦ (@Quotient.mk' Z S z).out
  have hrep_eq : ∀ x y : Z, S.r x y → rep x = rep y := fun x y h ↦
    congrArg Quotient.out (Quotient.sound h)
  have hrep_rel : ∀ z : Z, S.r z (rep z) := fun z ↦
    Quotient.exact (Quotient.out_eq (@Quotient.mk' Z S z)).symm
  let shift : Z → ℝ := fun w ↦
    if IsRatVal (p₀ w) then 0 else (ratBetween (p₀ w) (p₀ w + δ) (by linarith) : ℝ) - p₀ w
  have hshift_bounds : ∀ w : Z, 0 ≤ shift w ∧ shift w < δ := fun w ↦ by
    dsimp only [shift]; split_ifs
    · exact ⟨le_rfl, hδ_pos⟩
    · exact ⟨by linarith [ratBetween_gt (a := p₀ w) (b := p₀ w + δ) (by linarith)],
        by linarith [ratBetween_lt (a := p₀ w) (b := p₀ w + δ) (by linarith)]⟩
  have hshift_rat : ∀ w : Z, IsRatVal (p₀ w + shift w) := fun w ↦ by
    dsimp only [shift]; split_ifs with hw
    · simpa using hw
    · simp only [add_sub_cancel]; exact isRatVal_rat _
  let p' : Z → ℝ := fun z ↦ p₀ z + shift (rep z)
  have hp'_of_rat : ∀ z : Z, IsRatVal (p₀ z) → p' z = p₀ z := fun z hz ↦ by
    have hrep_rat : IsRatVal (p₀ (rep z)) := by
      have h1 := isRatVal_sub hz (hrep_rel z); convert h1 using 1; ring
    dsimp only [p', shift]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hrep_rat h, add_zero]
  refine ⟨ρ, p', hρ_rat, ?_, ?_, ?_,
    fun x y ↦ ⟨(hρ_M_bounds x y).1, by linarith [(hρ_M_bounds x y).2]⟩, fun z ↦ ?_⟩
  · intro z; have hsum := isRatVal_add (hrep_rel z) (hshift_rat (rep z))
    have heq : p₀ z - p₀ (rep z) + (p₀ (rep z) + shift (rep z)) = p' z := by dsimp only [p']; ring
    rwa [heq] at hsum
  · refine ⟨hρ_r_lip, htr.r_idem, ?_, fun z ↦ add_nonneg (hp₀_nonneg z) (hshift_bounds (rep z)).1,
      fun z ↦ ⟨fun h0 ↦ (hp₀_zero_iff z).mp
          (le_antisymm ((le_add_of_nonneg_right (hshift_bounds (rep z)).1).trans h0.le)
            (hp₀_nonneg z)),
        fun hrz ↦ by
          have hz0 : p₀ z = 0 := (hp₀_zero_iff z).mpr hrz
          rw [hp'_of_rat z (hz0 ▸ isRatVal_zero), hz0]⟩,
      fun z ↦ by linarith [le_max_right (p z) (ρ.d z (r z) / 2), (hshift_bounds (rep z)).1]⟩
    intro x y; by_cases hrel : S.r x y
    · have heq : p' x - p' y = p₀ x - p₀ y := by dsimp only [p']; rw [hrep_eq x y hrel]; ring
      rw [heq]; exact hp₀_lip x y
    · have htri : |p' x - p' y| ≤ |p₀ x - p₀ y| + |shift (rep x) - shift (rep y)| := by
        have heq : p' x - p' y = (p₀ x - p₀ y) + (shift (rep x) - shift (rep y)) := by
          dsimp only [p']; ring
        rw [heq]; exact abs_add_le _ _
      have hsdiff : |shift (rep x) - shift (rep y)| < δ := by
        rw [abs_lt]; exact ⟨by linarith [(hshift_bounds (rep x)).1, (hshift_bounds (rep y)).2],
          by linarith [(hshift_bounds (rep x)).2, (hshift_bounds (rep y)).1]⟩
      linarith [hσ_le x y hrel, min_le_left (σ / 2) (ε / 2)]
  · intro x hx y hy; have hrM : IsRatVal (M.d x y) := hXrat x hx y hy
    change ρ_fn x y = M.d x y
    rw [hρ_of_rat x y ((hη_rat_iff x y).mpr hrM), hη_eq_of_rat x y hrM]
  · rw [abs_lt]; dsimp only [p']; have hδ2 : δ ≤ ε / 2 := min_le_right _ _
    exact ⟨by linarith [(hp₀_diff z).1, (hshift_bounds (rep z)).1],
      by linarith [(hp₀_diff z).2, (hshift_bounds (rep z)).2]⟩

/-! ### Near-Isometric Realization in the Rational Urysohn Space -/

/-- **Near-isometric realization in the rational Urysohn space**: given finite metric spaces `A`
and `A'` with `A'` rational, an equivalence `e : A ≃ A'` distorting pairwise distances by strictly
less than `ε > 0`, and an isometric embedding `i : A → CompleteUrysohn`, there exists an isometric
embedding `i' : A' → RationalUrysohn` such that `dist (i x) (CompleteUrysohn.coeRat (i' (e x))) < ε`
for all `x : A`. -/
theorem exists_ratUrysohn_isometry_near {A A' : Type*} [MetricSpace A] [MetricSpace A']
    [Finite A] (hrat : Metric.IsRationalMetric A') (e : A ≃ A') {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ x y : A, |dist x y - dist (e x) (e y)| < ε)
    (i : A → CompleteUrysohn) (hi : Isometry i) :
    ∃ i' : A' → RationalUrysohn, Isometry i' ∧
      ∀ x : A, dist (i x) (CompleteUrysohn.coeRat (i' (e x))) < ε := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype A' := Fintype.ofEquiv A e
  let S : Finset ℝ := insert 0
    ((Finset.univ ×ˢ Finset.univ).image fun p : A × A ↦ |dist p.1 p.2 - dist (e p.1) (e p.2)|)
  have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  let M : ℝ := S.max' hSne
  have hM_nonneg : 0 ≤ M := Finset.le_max' S 0 (Finset.mem_insert_self 0 _)
  have hM_lt : M < ε := (Finset.max'_lt_iff S hSne).mpr fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hε
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv'; exact hdist p.1 p.2
  have hle_M : ∀ x y : A, |dist x y - dist (e x) (e y)| ≤ M := fun x y ↦
    Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), by simp, rfl⟩))
  by_cases hAemp : IsEmpty A
  · have : IsEmpty A' := e.symm.isEmpty
    exact ⟨isEmptyElim, isometry_iff_dist_eq.mpr fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  have hAne_type : Nonempty A := not_isEmpty_iff.mp hAemp
  have hAne : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty
  let σ : ℝ := ε - M; have hσ_pos : 0 < σ := by linarith
  have hb₀_ex : ∀ x : A, ∃ b : RationalUrysohn, dist (CompleteUrysohn.coeRat b) (i x) < σ / 4 := by
    intro x; obtain ⟨_, hw, b, rfl⟩ :=
      Metric.dense_iff.mp CompleteUrysohn.dense_rationalSubset (i x) (σ / 4) (by positivity)
    exact ⟨b, hw⟩
  choose b₀ hb₀ using hb₀_ex
  have hpair : ∀ x y : A, |dist (e x) (e y) - dist (b₀ x) (b₀ y)| < ε - σ / 2 := fun x y ↦ by
    have hixy := hi.dist_eq x y; have hbxy := CompleteUrysohn.dist_coeRat (b₀ x) (b₀ y)
    have hdb : |dist x y - dist (b₀ x) (b₀ y)| < σ / 2 := by
      have h1 := dist_triangle (CompleteUrysohn.coeRat (b₀ x)) (i x) (CompleteUrysohn.coeRat (b₀ y))
      have h2 := dist_triangle (i x) (i y) (CompleteUrysohn.coeRat (b₀ y))
      have h3 := dist_triangle (i x) (CompleteUrysohn.coeRat (b₀ x)) (i y)
      have h4 := dist_triangle (CompleteUrysohn.coeRat (b₀ x)) (CompleteUrysohn.coeRat (b₀ y)) (i y)
      rw [hbxy] at h1 h4; rw [hixy] at h2 h3
      rw [dist_comm (i x) (CompleteUrysohn.coeRat (b₀ x))] at h3
      rw [dist_comm (i y) (CompleteUrysohn.coeRat (b₀ y))] at h2
      rw [abs_lt]; exact ⟨by linarith [hb₀ x, hb₀ y], by linarith [hb₀ x, hb₀ y]⟩
    have hde : |dist (e x) (e y) - dist x y| ≤ ε - σ := by
      rw [abs_sub_comm]; simpa [σ] using hle_M x y
    have htri := abs_add_le (dist (e x) (e y) - dist x y) (dist x y - dist (b₀ x) (b₀ y))
    rw [sub_add_sub_cancel] at htri; linarith
  have hq_ivl : (ε - σ / 2) / 2 < ε - σ / 4 := by linarith
  let q : ℚ := ratBetween ((ε - σ / 2) / 2) (ε - σ / 4) hq_ivl
  have hq_lo : (ε - σ / 2) / 2 < (q : ℝ) := ratBetween_gt hq_ivl
  have hq_hi : (q : ℝ) < ε - σ / 4 := ratBetween_lt hq_ivl
  have hq_pos : 0 < (q : ℝ) := by linarith [hM_nonneg]
  let B' : Finset RationalUrysohn := Finset.univ.image b₀
  let bSub : A → B' := fun k ↦ ⟨b₀ k, Finset.mem_image_of_mem b₀ (Finset.mem_univ k)⟩
  let M_W : MetricFun (A' ⊕ B') :=
    bridgeMetricFun (MetricFun.ofMetricSpace A') (MetricFun.ofMetricSpace B')
      Finset.univ hAne e bSub hq_pos fun x _ y _ ↦ by
        change |dist (e x) (e y) - dist (b₀ x) (b₀ y)| ≤ 2 * (q : ℝ); linarith [hpair x y]
  let W := WithMetricFun M_W
  have : Finite W := instFiniteWithMetricFun M_W
  have hW_rat : Metric.IsRationalMetric W := by
    rintro ⟨u₁ | v₁⟩ ⟨u₂ | v₂⟩
    · exact hrat u₁ u₂
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hAne fun k : A ↦
        (MetricFun.ofMetricSpace A').d u₁ (e k) + (q : ℝ) +
          (MetricFun.ofMetricSpace B').d (bSub k) v₂
      change IsRatVal (Finset.univ.inf' hAne _); rw [hk]
      exact isRatVal_add (isRatVal_add (hrat u₁ (e k)) (isRatVal_rat q))
        (RationalUrysohn.isRationalMetric (b₀ k) v₂.1)
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hAne fun k : A ↦
        (MetricFun.ofMetricSpace A').d u₂ (e k) + (q : ℝ) +
          (MetricFun.ofMetricSpace B').d (bSub k) v₁
      change IsRatVal (Finset.univ.inf' hAne _); rw [hk]
      exact isRatVal_add (isRatVal_add (hrat u₂ (e k)) (isRatVal_rat q))
        (RationalUrysohn.isRationalMetric (b₀ k) v₁.1)
    · exact RationalUrysohn.isRationalMetric v₁.1 v₂.1
  let W₀ : Set W := {w | match w.val with | Sum.inl _ => False | Sum.inr _ => True}
  let f₀ : W₀ → RationalUrysohn := fun w ↦
    match h : w.1.val with
    | Sum.inr v => v.1
    | Sum.inl _ => False.elim (by
        have hm := w.2; dsimp only [W₀] at hm; rw [Set.mem_ofPred_eq, h] at hm; exact hm)
  have hf₀ : Isometry f₀ := by
    rw [isometry_iff_dist_eq]; rintro ⟨⟨u₁ | v₁⟩, hw₁⟩ ⟨⟨u₂ | v₂⟩, hw₂⟩ <;>
      first | exact False.elim hw₁ | exact False.elim hw₂ | rfl
  obtain ⟨g, hg_iso, hg_ext⟩ :=
    RationalUrysohn.hasFiniteRatMetricExtension.exists_isometry_extend W hW_rat W₀ f₀ hf₀
  refine ⟨fun u ↦ g ⟨Sum.inl u⟩,
    isometry_iff_dist_eq.mpr fun u₁ u₂ ↦ hg_iso.dist_eq ⟨Sum.inl u₁⟩ ⟨Sum.inl u₂⟩, fun x ↦ ?_⟩
  have hg_vx : g ⟨Sum.inr (bSub x)⟩ = b₀ x := hg_ext ⟨⟨Sum.inr (bSub x)⟩, trivial⟩
  have hd_bridge : dist (g ⟨Sum.inl (e x)⟩) (b₀ x) = (q : ℝ) := by
    rw [← hg_vx, hg_iso.dist_eq]
    exact bridgeDist_anchor (MetricFun.ofMetricSpace A') (MetricFun.ofMetricSpace B')
      Finset.univ hAne e bSub (q : ℝ) (Finset.mem_univ x)
  have htri := dist_triangle (i x) (CompleteUrysohn.coeRat (b₀ x))
    (CompleteUrysohn.coeRat (g ⟨Sum.inl (e x)⟩))
  rw [dist_comm (i x) (CompleteUrysohn.coeRat (b₀ x)), CompleteUrysohn.dist_coeRat,
    dist_comm (b₀ x), hd_bridge] at htri
  linarith [hb₀ x]

end Papers.arxiv_2604_05813

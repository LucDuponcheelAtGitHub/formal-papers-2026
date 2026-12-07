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

public import Papers.arxiv_2604_05813.RatApprox
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite Metric Amalgamations of Retraction Triples

This module formalizes the maximal and minimal amalgamation constructions of Section 3 of Bąk,
Garbulińska-Węgrzyn, and Popławski (`arXiv:2604.05813v1`), under standard Lean axioms.

## Main declarations

- `maxAmalDist`, `maxAmalMetricFun`, `maxAmalMetricFun_isRational`, `maxAmalR`, `maxAmalP`,
  `maxAmal_isTriple` (Lemma 3.3): maximal amalgamation of finite metric spaces
  and compatible retraction triples across a nonempty intersection.
- `minAmalDist`, `minAmal_isMetric_iff`, `minAmalMetricFun`, `minAmal_isMetric_witness`,
  `minAmal_not_metric_counterexample` (Lemma 3.4): minimal
  amalgamation of two one-point extensions `X ∪ {a}` and `X ∪ {b}`, exact metric-separation
  criterion `∃ z ∈ X, d₁(a, z) ≠ d₂(z, b)`, non-degenerate metric witness, and `Fin 3` rational
  counterexample when separation fails.
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

private def IsRatVal' (t : ℝ) : Prop := ∃ q : ℚ, t = (q : ℝ)
private lemma isRatVal'_add {a b : ℝ} (ha : IsRatVal' a) (hb : IsRatVal' b) :
    IsRatVal' (a + b) := by
  rcases ha with ⟨q₁, rfl⟩; rcases hb with ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, by push_cast; rfl⟩
private lemma isRatVal'_sub {a b : ℝ} (ha : IsRatVal' a) (hb : IsRatVal' b) :
    IsRatVal' (a - b) := by
  rcases ha with ⟨q₁, rfl⟩; rcases hb with ⟨q₂, rfl⟩; exact ⟨q₁ - q₂, by push_cast; rfl⟩
private lemma isRatVal'_abs {a : ℝ} (ha : IsRatVal' a) : IsRatVal' |a| := by
  rcases ha with ⟨q, rfl⟩; exact ⟨|q|, by push_cast; rfl⟩

/-! ### Maximal Amalgamation of Finite Metric Spaces and Retraction Triples -/

/-- Distance function of the **maximal amalgamation** of two metrics `M_X : MetricFun X` and
`M_Y : MetricFun Y` on subsets `X, Y : Set Z` of a finite type `Z` with nonempty intersection
`X ∩ Y`. -/
noncomputable def maxAmalDist {Z : Type*} [Finite Z] {X Y : Set Z}
    (hne : (X ∩ Y).Nonempty) (M_X : MetricFun X) (M_Y : MetricFun Y) (x y : Z) : ℝ := by
  classical
  exact if hxX : x ∈ X then
    if hyX : y ∈ X then M_X.d ⟨x, hxX⟩ ⟨y, hyX⟩
    else if hyY : y ∈ Y then
      ((Set.toFinite (X ∩ Y)).toFinset.attach).inf'
        (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hne))
        fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          M_X.d ⟨x, hxX⟩ ⟨z.1, hz.1⟩ + M_Y.d ⟨z.1, hz.2⟩ ⟨y, hyY⟩
    else 0
  else if hxY : x ∈ Y then
    if hyY : y ∈ Y then M_Y.d ⟨x, hxY⟩ ⟨y, hyY⟩
    else if hyX : y ∈ X then
      ((Set.toFinite (X ∩ Y)).toFinset.attach).inf'
        (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hne))
        fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          M_Y.d ⟨x, hxY⟩ ⟨z.1, hz.2⟩ + M_X.d ⟨z.1, hz.1⟩ ⟨y, hyX⟩
    else 0
  else 0

@[simp, grind =]
lemma maxAmalDist_of_mem_left {Z : Type*} [Finite Z] {X Y : Set Z}
    (hne : (X ∩ Y).Nonempty) (M_X : MetricFun X) (M_Y : MetricFun Y)
    {x y : Z} (hx : x ∈ X) (hy : y ∈ X) :
    maxAmalDist hne M_X M_Y x y = M_X.d ⟨x, hx⟩ ⟨y, hy⟩ :=
  (by classical simp [maxAmalDist, hx, hy] :
    maxAmalDist hne M_X M_Y x y = M_X.d ⟨x, hx⟩ ⟨y, hy⟩)

lemma maxAmalDist_of_mem_right {Z : Type*} [Finite Z] {X Y : Set Z}
    (hne : (X ∩ Y).Nonempty) {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    {x y : Z} (hx : x ∈ Y) (hy : y ∈ Y) :
    maxAmalDist hne M_X M_Y x y = M_Y.d ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  dsimp only [maxAmalDist]; split_ifs with hxX hyX
  · exact hagree x hxX hx y hyX hy
  · apply le_antisymm
    · have hle := Finset.inf'_le (s := (Set.toFinite (X ∩ Y)).toFinset.attach)
        (f := fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          M_X.d ⟨x, hxX⟩ ⟨z.1, hz.1⟩ + M_Y.d ⟨z.1, hz.2⟩ ⟨y, hy⟩)
        (Finset.mem_attach ((Set.toFinite (X ∩ Y)).toFinset)
          ⟨x, (Set.Finite.mem_toFinset _).mpr ⟨hxX, hx⟩⟩)
      simpa only [M_X.dist_self, zero_add] using hle
    · rw [Finset.le_inf'_iff]; intro z _; have hz := (Set.Finite.mem_toFinset _).mp z.2
      rw [hagree x hxX hx z.1 hz.1 hz.2]; exact M_Y.dist_triangle ⟨x, hx⟩ ⟨z.1, hz.2⟩ ⟨y, hy⟩
  · rfl

lemma maxAmalDist_eq_inf_of_mem {Z : Type*} [Finite Z] {X Y : Set Z}
    (hne : (X ∩ Y).Nonempty) {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    {x y : Z} (hx : x ∈ X) (hy : y ∈ Y) :
    maxAmalDist hne M_X M_Y x y =
      ((Set.toFinite (X ∩ Y)).toFinset.attach).inf'
        (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hne))
        fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          M_X.d ⟨x, hx⟩ ⟨z.1, hz.1⟩ + M_Y.d ⟨z.1, hz.2⟩ ⟨y, hy⟩ := by
  classical
  dsimp only [maxAmalDist]; split_ifs with hyX
  · apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro z _; have hz := (Set.Finite.mem_toFinset _).mp z.2
      rw [← hagree z.1 hz.1 hz.2 y hyX hy]; exact M_X.dist_triangle ⟨x, hx⟩ ⟨z.1, hz.1⟩ ⟨y, hyX⟩
    · have hle := Finset.inf'_le (s := (Set.toFinite (X ∩ Y)).toFinset.attach)
        (f := fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          M_X.d ⟨x, hx⟩ ⟨z.1, hz.1⟩ + M_Y.d ⟨z.1, hz.2⟩ ⟨y, hy⟩)
        (Finset.mem_attach ((Set.toFinite (X ∩ Y)).toFinset)
          ⟨y, (Set.Finite.mem_toFinset _).mpr ⟨hyX, hy⟩⟩)
      simpa only [M_Y.dist_self, add_zero] using hle
  · rfl

lemma maxAmalDist_le_add_of_mem_inter {Z : Type*} [Finite Z] {X Y : Set Z}
    (hne : (X ∩ Y).Nonempty) {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    {x y z : Z} (hx : x ∈ X) (hy : y ∈ Y) (hzX : z ∈ X) (hzY : z ∈ Y) :
    maxAmalDist hne M_X M_Y x y ≤ M_X.d ⟨x, hx⟩ ⟨z, hzX⟩ + M_Y.d ⟨z, hzY⟩ ⟨y, hy⟩ := by
  classical
  rw [maxAmalDist_eq_inf_of_mem hne hagree hx hy]
  exact Finset.inf'_le (s := (Set.toFinite (X ∩ Y)).toFinset.attach)
    (f := fun w ↦ have hw := (Set.Finite.mem_toFinset _).mp w.2
      M_X.d ⟨x, hx⟩ ⟨w.1, hw.1⟩ + M_Y.d ⟨w.1, hw.2⟩ ⟨y, hy⟩)
    (Finset.mem_attach ((Set.toFinite (X ∩ Y)).toFinset)
      ⟨z, (Set.Finite.mem_toFinset _).mpr ⟨hzX, hzY⟩⟩)

lemma exists_mem_inter_maxAmalDist_eq {Z : Type*} [Finite Z] {X Y : Set Z}
    (hne : (X ∩ Y).Nonempty) {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    {x y : Z} (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ (z : Z) (hzX : z ∈ X) (hzY : z ∈ Y),
      maxAmalDist hne M_X M_Y x y = M_X.d ⟨x, hx⟩ ⟨z, hzX⟩ + M_Y.d ⟨z, hzY⟩ ⟨y, hy⟩ := by
  classical
  rw [maxAmalDist_eq_inf_of_mem hne hagree hx hy]
  obtain ⟨z, _, hz_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hne))
    fun z : (Set.toFinite (X ∩ Y)).toFinset ↦
      have hz := (Set.Finite.mem_toFinset _).mp z.2
      M_X.d ⟨x, hx⟩ ⟨z.1, hz.1⟩ + M_Y.d ⟨z.1, hz.2⟩ ⟨y, hy⟩
  have hz := (Set.Finite.mem_toFinset _).mp z.2; exact ⟨z.1, hz.1, hz.2, hz_eq⟩

lemma maxAmalDist_comm {Z : Type*} [Finite Z] {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    (hne : (X ∩ Y).Nonempty) {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    (x y : Z) : maxAmalDist hne M_X M_Y x y = maxAmalDist hne M_X M_Y y x := by
  classical
  have hsym : ∀ {u v : Z}, u ∈ X → v ∉ X → v ∈ Y → u ∉ Y →
      maxAmalDist hne M_X M_Y u v = maxAmalDist hne M_X M_Y v u :=
    fun {u v} huX hvX hvY huY ↦ by
      dsimp only [maxAmalDist]; split_ifs
      congr 1; ext z; simp [M_X.dist_comm, M_Y.dist_comm, add_comm]
  by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
  · simp [hxX, hyX, M_X.dist_comm]
  · have hyY := (Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y)).resolve_left hyX
    by_cases hxY : x ∈ Y
    · rw [maxAmalDist_of_mem_right hne hagree hxY hyY,
        maxAmalDist_of_mem_right hne hagree hyY hxY, M_Y.dist_comm]
    · exact hsym hxX hyX hyY hxY
  · have hxY := (Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x)).resolve_left hxX
    by_cases hyY : y ∈ Y
    · rw [maxAmalDist_of_mem_right hne hagree hxY hyY,
        maxAmalDist_of_mem_right hne hagree hyY hxY, M_Y.dist_comm]
    · exact (hsym hyX hxX hxY hyY).symm
  · have hxY := (Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x)).resolve_left hxX
    have hyY := (Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y)).resolve_left hyX
    rw [maxAmalDist_of_mem_right hne hagree hxY hyY,
      maxAmalDist_of_mem_right hne hagree hyY hxY, M_Y.dist_comm]

/-- **Maximal amalgamation metric**: given a finite type `Z` covered by `X ∪ Y = Set.univ` with
`(X ∩ Y).Nonempty`, and metrics `M_X : MetricFun X` and `M_Y : MetricFun Y` agreeing on `X ∩ Y`,
`maxAmalDist` defines a genuine metric `MetricFun Z`. -/
@[expose] noncomputable def maxAmalMetricFun {Z : Type*} [Finite Z] {X Y : Set Z}
    (hcov : X ∪ Y = Set.univ) (hne : (X ∩ Y).Nonempty)
    (M_X : MetricFun X) (M_Y : MetricFun Y)
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩) :
    MetricFun Z where
  d := maxAmalDist hne M_X M_Y
  dist_self x := by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY
    · simp [hxX]
    · rw [maxAmalDist_of_mem_right hne hagree hxY hxY, M_Y.dist_self]
  eq_of_dist_eq_zero {x y} h0 := by
    have hsep : ∀ {u v : Z}, u ∈ X → v ∈ Y → maxAmalDist hne M_X M_Y u v = 0 → u = v :=
      fun {u v} huX hvY huv ↦ by
        obtain ⟨z, hzX, hzY, hz_eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree huX hvY
        rw [hz_eq] at huv
        have hn1 := M_X.dist_nonneg ⟨u, huX⟩ ⟨z, hzX⟩
        have hn2 := M_Y.dist_nonneg ⟨z, hzY⟩ ⟨v, hvY⟩
        have huz : (⟨u, huX⟩ : X) = ⟨z, hzX⟩ := M_X.eq_of_dist_eq_zero (by linarith)
        have hzv : (⟨z, hzY⟩ : Y) = ⟨v, hvY⟩ := M_Y.eq_of_dist_eq_zero (by linarith)
        exact (congrArg Subtype.val huz).trans (congrArg Subtype.val hzv)
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY <;>
      rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y) with hyX | hyY
    · rw [maxAmalDist_of_mem_left hne M_X M_Y hxX hyX] at h0
      exact congrArg Subtype.val (M_X.eq_of_dist_eq_zero h0)
    · exact hsep hxX hyY h0
    · exact (hsep hyX hxY ((maxAmalDist_comm hcov hne hagree y x).trans h0)).symm
    · rw [maxAmalDist_of_mem_right hne hagree hxY hyY] at h0
      exact congrArg Subtype.val (M_Y.eq_of_dist_eq_zero h0)
  dist_comm := maxAmalDist_comm hcov hne hagree
  dist_triangle x y z := by
    have hc := maxAmalDist_comm hcov hne hagree
    have hXXY : ∀ u v w, u ∈ X → v ∈ X → w ∈ Y →
        maxAmalDist hne M_X M_Y u w ≤ maxAmalDist hne M_X M_Y u v + maxAmalDist hne M_X M_Y v w :=
      fun u v w hu hv hw ↦ by
        obtain ⟨s, hsX, hsY, hseq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hv hw
        have hle := maxAmalDist_le_add_of_mem_inter hne hagree hu hw hsX hsY
        rw [maxAmalDist_of_mem_left hne M_X M_Y hu hv, hseq]
        linarith [M_X.dist_triangle ⟨u, hu⟩ ⟨v, hv⟩ ⟨s, hsX⟩]
    have hXYX : ∀ u v w, u ∈ X → v ∈ Y → w ∈ X →
        maxAmalDist hne M_X M_Y u w ≤ maxAmalDist hne M_X M_Y u v + maxAmalDist hne M_X M_Y v w :=
      fun u v w hu hv hw ↦ by
        obtain ⟨s₁, hs₁X, hs₁Y, hs₁eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hu hv
        obtain ⟨s₂, hs₂X, hs₂Y, hs₂eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hw hv
        rw [hc v w, maxAmalDist_of_mem_left hne M_X M_Y hu hw, hs₁eq, hs₂eq]
        have h12 : M_X.d ⟨s₁, hs₁X⟩ ⟨s₂, hs₂X⟩ ≤
            M_Y.d ⟨s₁, hs₁Y⟩ ⟨v, hv⟩ + M_Y.d ⟨s₂, hs₂Y⟩ ⟨v, hv⟩ := by
          rw [hagree s₁ hs₁X hs₁Y s₂ hs₂X hs₂Y, M_Y.dist_comm ⟨s₂, hs₂Y⟩ ⟨v, hv⟩]
          exact M_Y.dist_triangle ⟨s₁, hs₁Y⟩ ⟨v, hv⟩ ⟨s₂, hs₂Y⟩
        rw [M_X.dist_comm ⟨w, hw⟩ ⟨s₂, hs₂X⟩]
        linarith [M_X.dist_triangle ⟨u, hu⟩ ⟨s₁, hs₁X⟩ ⟨w, hw⟩,
          M_X.dist_triangle ⟨s₁, hs₁X⟩ ⟨s₂, hs₂X⟩ ⟨w, hw⟩]
    have hXYY : ∀ u v w, u ∈ X → v ∈ Y → w ∈ Y →
        maxAmalDist hne M_X M_Y u w ≤ maxAmalDist hne M_X M_Y u v + maxAmalDist hne M_X M_Y v w :=
      fun u v w hu hv hw ↦ by
        obtain ⟨s, hsX, hsY, hseq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hu hv
        have hle := maxAmalDist_le_add_of_mem_inter hne hagree hu hw hsX hsY
        rw [hseq, maxAmalDist_of_mem_right hne hagree hv hw]
        linarith [M_Y.dist_triangle ⟨s, hsY⟩ ⟨v, hv⟩ ⟨w, hw⟩]
    have hYXY : ∀ u v w, u ∈ Y → v ∈ X → w ∈ Y →
        maxAmalDist hne M_X M_Y u w ≤ maxAmalDist hne M_X M_Y u v + maxAmalDist hne M_X M_Y v w :=
      fun u v w hu hv hw ↦ by
        obtain ⟨s₁, hs₁X, hs₁Y, hs₁eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hv hu
        obtain ⟨s₂, hs₂X, hs₂Y, hs₂eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hv hw
        rw [hc u v, maxAmalDist_of_mem_right hne hagree hu hw, hs₁eq, hs₂eq]
        have h12 : M_Y.d ⟨s₁, hs₁Y⟩ ⟨s₂, hs₂Y⟩ ≤
            M_X.d ⟨v, hv⟩ ⟨s₁, hs₁X⟩ + M_X.d ⟨v, hv⟩ ⟨s₂, hs₂X⟩ := by
          rw [← hagree s₁ hs₁X hs₁Y s₂ hs₂X hs₂Y, M_X.dist_comm ⟨v, hv⟩ ⟨s₁, hs₁X⟩]
          exact M_X.dist_triangle ⟨s₁, hs₁X⟩ ⟨v, hv⟩ ⟨s₂, hs₂X⟩
        have ht1 := M_Y.dist_triangle ⟨u, hu⟩ ⟨s₁, hs₁Y⟩ ⟨w, hw⟩
        rw [M_Y.dist_comm ⟨u, hu⟩ ⟨s₁, hs₁Y⟩] at ht1
        linarith [M_Y.dist_triangle ⟨s₁, hs₁Y⟩ ⟨s₂, hs₂Y⟩ ⟨w, hw⟩]
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY <;>
      rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y) with hyX | hyY <;>
      rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ z) with hzX | hzY
    · simp [hxX, hyX, hzX, M_X.dist_triangle]
    · exact hXXY x y z hxX hyX hzY
    · exact hXYX x y z hxX hyY hzX
    · exact hXYY x y z hxX hyY hzY
    · rw [hc x z, hc x y, hc y z]; linarith [hXXY z y x hzX hyX hxY]
    · exact hYXY x y z hxY hyX hzY
    · rw [hc x z, hc x y, hc y z]; linarith [hXYY z y x hzX hyY hxY]
    · rw [maxAmalDist_of_mem_right hne hagree hxY hzY,
        maxAmalDist_of_mem_right hne hagree hxY hyY,
        maxAmalDist_of_mem_right hne hagree hyY hzY]
      exact M_Y.dist_triangle ⟨x, hxY⟩ ⟨y, hyY⟩ ⟨z, hzY⟩

@[simp, grind =]
lemma maxAmalMetricFun_d {Z : Type*} [Finite Z] {X Y : Set Z}
    (hcov : X ∪ Y = Set.univ) (hne : (X ∩ Y).Nonempty)
    (M_X : MetricFun X) (M_Y : MetricFun Y)
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    (x y : Z) :
    (maxAmalMetricFun hcov hne M_X M_Y hagree).d x y = maxAmalDist hne M_X M_Y x y := rfl

/-- Maximal amalgamation preserves rationality of metrics. -/
theorem maxAmalMetricFun_isRational {Z : Type*} [Finite Z] {X Y : Set Z}
    (hcov : X ∪ Y = Set.univ) (hne : (X ∩ Y).Nonempty)
    {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    (hratX : M_X.IsRational) (hratY : M_Y.IsRational) :
    (maxAmalMetricFun hcov hne M_X M_Y hagree).IsRational := fun x y ↦ by
  rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY <;>
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y) with hyX | hyY
  · rw [maxAmalMetricFun_d, maxAmalDist_of_mem_left hne M_X M_Y hxX hyX]
    exact hratX ⟨x, hxX⟩ ⟨y, hyX⟩
  · obtain ⟨z, hzX, hzY, hz_eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hxX hyY
    change IsRatVal' (maxAmalDist hne M_X M_Y x y); rw [hz_eq]
    exact isRatVal'_add (hratX ⟨x, hxX⟩ ⟨z, hzX⟩) (hratY ⟨z, hzY⟩ ⟨y, hyY⟩)
  · change IsRatVal' (maxAmalDist hne M_X M_Y x y); rw [maxAmalDist_comm hcov hne hagree x y]
    obtain ⟨z, hzX, hzY, hz_eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree hyX hxY
    rw [hz_eq]; exact isRatVal'_add (hratX ⟨y, hyX⟩ ⟨z, hzX⟩) (hratY ⟨z, hzY⟩ ⟨x, hxY⟩)
  · change IsRatVal' (maxAmalDist hne M_X M_Y x y)
    rw [maxAmalDist_of_mem_right hne hagree hxY hyY]; exact hratY ⟨x, hxY⟩ ⟨y, hyY⟩

/-- Glued retraction map `r : Z → Z` for a maximal amalgamation on `X ∪ Y = Set.univ`. -/
noncomputable def maxAmalR {Z : Type*} {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    (r_X : X → X) (r_Y : Y → Y) (z : Z) : Z := by
  classical
  exact if hzX : z ∈ X then (r_X ⟨z, hzX⟩).1
  else (r_Y ⟨z, (Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ z)).resolve_left hzX⟩).1

@[simp, grind =]
lemma maxAmalR_of_mem_left {Z : Type*} {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    (r_X : X → X) (r_Y : Y → Y) {z : Z} (hz : z ∈ X) :
    maxAmalR hcov r_X r_Y z = (r_X ⟨z, hz⟩).1 := by
  classical dsimp only [maxAmalR]; split_ifs; rfl

lemma maxAmalR_of_mem_right {Z : Type*} {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    {r_X : X → X} {r_Y : Y → Y}
    (hr_agree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y), (r_X ⟨z, hzX⟩).1 = (r_Y ⟨z, hzY⟩).1)
    {z : Z} (hz : z ∈ Y) :
    maxAmalR hcov r_X r_Y z = (r_Y ⟨z, hz⟩).1 := by
  classical dsimp only [maxAmalR]; split_ifs with hzX
  · exact hr_agree z hzX hz
  · rfl

/-- Glued distance-to-retract function `p : Z → ℝ` for a maximal amalgamation on
`X ∪ Y = Set.univ`. -/
noncomputable def maxAmalP {Z : Type*} {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    (p_X : X → ℝ) (p_Y : Y → ℝ) (z : Z) : ℝ := by
  classical
  exact if hzX : z ∈ X then p_X ⟨z, hzX⟩
  else p_Y ⟨z, (Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ z)).resolve_left hzX⟩

@[simp, grind =]
lemma maxAmalP_of_mem_left {Z : Type*} {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    (p_X : X → ℝ) (p_Y : Y → ℝ) {z : Z} (hz : z ∈ X) :
    maxAmalP hcov p_X p_Y z = p_X ⟨z, hz⟩ := by
  classical dsimp only [maxAmalP]; split_ifs; rfl

lemma maxAmalP_of_mem_right {Z : Type*} {X Y : Set Z} (hcov : X ∪ Y = Set.univ)
    {p_X : X → ℝ} {p_Y : Y → ℝ}
    (hp_agree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y), p_X ⟨z, hzX⟩ = p_Y ⟨z, hzY⟩)
    {z : Z} (hz : z ∈ Y) :
    maxAmalP hcov p_X p_Y z = p_Y ⟨z, hz⟩ := by
  classical dsimp only [maxAmalP]; split_ifs with hzX
  · exact hp_agree z hzX hz
  · rfl

/-- **Maximal amalgamation of finite retraction triples**: compatible retraction triples
`(r_X, p_X)` on `M_X` and `(r_Y, p_Y)` on `M_Y` glue to a retraction triple `(maxAmalR, maxAmalP)`
on `maxAmalMetricFun`. -/
theorem maxAmal_isTriple {Z : Type*} [Finite Z] {X Y : Set Z}
    (hcov : X ∪ Y = Set.univ) (hne : (X ∩ Y).Nonempty)
    {M_X : MetricFun X} {M_Y : MetricFun Y}
    (hagree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y) w (hwX : w ∈ X) (hwY : w ∈ Y),
      M_X.d ⟨z, hzX⟩ ⟨w, hwX⟩ = M_Y.d ⟨z, hzY⟩ ⟨w, hwY⟩)
    {r_X : X → X} {p_X : X → ℝ} (htrX : M_X.IsTriple r_X p_X)
    {r_Y : Y → Y} {p_Y : Y → ℝ} (htrY : M_Y.IsTriple r_Y p_Y)
    (hr_agree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y), (r_X ⟨z, hzX⟩).1 = (r_Y ⟨z, hzY⟩).1)
    (hp_agree : ∀ z (hzX : z ∈ X) (hzY : z ∈ Y), p_X ⟨z, hzX⟩ = p_Y ⟨z, hzY⟩) :
    (maxAmalMetricFun hcov hne M_X M_Y hagree).IsTriple
      (maxAmalR hcov r_X r_Y) (maxAmalP hcov p_X p_Y) where
  r_lip x y := by
    let M := maxAmalMetricFun hcov hne M_X M_Y hagree
    let r := maxAmalR hcov r_X r_Y
    have hcross : ∀ u v, (huX : u ∈ X) → (hvY : v ∈ Y) → M.d (r u) (r v) ≤ M.d u v :=
      fun u v huX hvY ↦ by
        obtain ⟨z, hzX, hzY, hz_eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree huX hvY
        have hru : r u = (r_X ⟨u, huX⟩).1 := maxAmalR_of_mem_left hcov r_X r_Y huX
        have hrv : r v = (r_Y ⟨v, hvY⟩).1 := maxAmalR_of_mem_right hcov hr_agree hvY
        have hrzX : r z = (r_X ⟨z, hzX⟩).1 := maxAmalR_of_mem_left hcov r_X r_Y hzX
        have hrzY : r z = (r_Y ⟨z, hzY⟩).1 := maxAmalR_of_mem_right hcov hr_agree hzY
        have hruX : r u ∈ X := by rw [hru]; exact (r_X ⟨u, huX⟩).2
        have hrzX' : r z ∈ X := by rw [hrzX]; exact (r_X ⟨z, hzX⟩).2
        have hrzY' : r z ∈ Y := by rw [hrzY]; exact (r_Y ⟨z, hzY⟩).2
        have hrvY : r v ∈ Y := by rw [hrv]; exact (r_Y ⟨v, hvY⟩).2
        have hd1 : M.d (r u) (r z) = M_X.d (r_X ⟨u, huX⟩) (r_X ⟨z, hzX⟩) := by
          simp only [M, maxAmalMetricFun_d, maxAmalDist_of_mem_left hne M_X M_Y hruX hrzX']
          congr 1 <;> exact Subtype.ext (by assumption)
        have hd2 : M.d (r z) (r v) = M_Y.d (r_Y ⟨z, hzY⟩) (r_Y ⟨v, hvY⟩) := by
          simp only [M, maxAmalMetricFun_d, maxAmalDist_of_mem_right hne hagree hrzY' hrvY]
          congr 1 <;> exact Subtype.ext (by assumption)
        change M.d (r u) (r v) ≤ maxAmalDist hne M_X M_Y u v; rw [hz_eq]
        linarith [M.dist_triangle (r u) (r z) (r v),
          htrX.r_lip ⟨u, huX⟩ ⟨z, hzX⟩, htrY.r_lip ⟨z, hzY⟩ ⟨v, hvY⟩]
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY <;>
      rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y) with hyX | hyY
    · simp only [maxAmalMetricFun_d, maxAmalR_of_mem_left hcov r_X r_Y hxX,
        maxAmalR_of_mem_left hcov r_X r_Y hyX,
        maxAmalDist_of_mem_left hne M_X M_Y (r_X ⟨x, hxX⟩).2 (r_X ⟨y, hyX⟩).2,
        maxAmalDist_of_mem_left hne M_X M_Y hxX hyX]
      exact htrX.r_lip ⟨x, hxX⟩ ⟨y, hyX⟩
    · exact hcross x y hxX hyY
    · rw [M.dist_comm (r x) (r y), M.dist_comm x y]; exact hcross y x hyX hxY
    · have hrx := maxAmalR_of_mem_right hcov hr_agree hxY
      have hry := maxAmalR_of_mem_right hcov hr_agree hyY
      have hrxY : maxAmalR hcov r_X r_Y x ∈ Y := by rw [hrx]; exact (r_Y ⟨x, hxY⟩).2
      have hryY : maxAmalR hcov r_X r_Y y ∈ Y := by rw [hry]; exact (r_Y ⟨y, hyY⟩).2
      simp only [maxAmalMetricFun_d]
      rw [maxAmalDist_of_mem_right hne hagree hrxY hryY,
        maxAmalDist_of_mem_right hne hagree hxY hyY,
        show (⟨maxAmalR hcov r_X r_Y x, hrxY⟩ : Y) = r_Y ⟨x, hxY⟩ from Subtype.ext hrx,
        show (⟨maxAmalR hcov r_X r_Y y, hryY⟩ : Y) = r_Y ⟨y, hyY⟩ from Subtype.ext hry]
      exact htrY.r_lip ⟨x, hxY⟩ ⟨y, hyY⟩
  r_idem x := by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY
    · rw [maxAmalR_of_mem_left hcov r_X r_Y hxX,
        maxAmalR_of_mem_left hcov r_X r_Y (r_X ⟨x, hxX⟩).2]
      exact congrArg Subtype.val (htrX.r_idem ⟨x, hxX⟩)
    · rw [maxAmalR_of_mem_right hcov hr_agree hxY,
        maxAmalR_of_mem_right hcov hr_agree (r_Y ⟨x, hxY⟩).2]
      exact congrArg Subtype.val (htrY.r_idem ⟨x, hxY⟩)
  p_lip x y := by
    let p := maxAmalP hcov p_X p_Y
    have hcross : ∀ u v, (huX : u ∈ X) → (hvY : v ∈ Y) →
        |p u - p v| ≤ maxAmalDist hne M_X M_Y u v := fun u v huX hvY ↦ by
      obtain ⟨z, hzX, hzY, hz_eq⟩ := exists_mem_inter_maxAmalDist_eq hne hagree huX hvY
      have htri := abs_add_le (p u - p z) (p z - p v); rw [sub_add_sub_cancel] at htri
      have h1 : |p u - p z| = |p_X ⟨u, huX⟩ - p_X ⟨z, hzX⟩| := by
        dsimp only [p]; rw [maxAmalP_of_mem_left hcov p_X p_Y huX,
          maxAmalP_of_mem_left hcov p_X p_Y hzX]
      have h2 : |p z - p v| = |p_Y ⟨z, hzY⟩ - p_Y ⟨v, hvY⟩| := by
        dsimp only [p]; rw [maxAmalP_of_mem_right hcov hp_agree hzY,
          maxAmalP_of_mem_right hcov hp_agree hvY]
      rw [hz_eq]; linarith [htrX.p_lip ⟨u, huX⟩ ⟨z, hzX⟩, htrY.p_lip ⟨z, hzY⟩ ⟨v, hvY⟩]
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY <;>
      rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ y) with hyX | hyY
    · simp only [maxAmalMetricFun_d, maxAmalDist_of_mem_left _ _ _ hxX hyX,
        maxAmalP_of_mem_left hcov p_X p_Y hxX, maxAmalP_of_mem_left hcov p_X p_Y hyX]
      exact htrX.p_lip ⟨x, hxX⟩ ⟨y, hyX⟩
    · exact hcross x y hxX hyY
    · change |p x - p y| ≤ maxAmalDist hne M_X M_Y x y
      rw [abs_sub_comm, maxAmalDist_comm hcov hne hagree x y]; exact hcross y x hyX hxY
    · simp only [maxAmalMetricFun_d, maxAmalDist_of_mem_right hne hagree hxY hyY,
        maxAmalP_of_mem_right hcov hp_agree hxY, maxAmalP_of_mem_right hcov hp_agree hyY]
      exact htrY.p_lip ⟨x, hxY⟩ ⟨y, hyY⟩
  p_nonneg x := by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY
    · rw [maxAmalP_of_mem_left hcov p_X p_Y hxX]; exact htrX.p_nonneg ⟨x, hxX⟩
    · rw [maxAmalP_of_mem_right hcov hp_agree hxY]; exact htrY.p_nonneg ⟨x, hxY⟩
  p_zero_iff x := by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY
    · rw [maxAmalP_of_mem_left hcov p_X p_Y hxX, maxAmalR_of_mem_left hcov r_X r_Y hxX,
        htrX.p_zero_iff ⟨x, hxX⟩]; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    · rw [maxAmalP_of_mem_right hcov hp_agree hxY, maxAmalR_of_mem_right hcov hr_agree hxY,
        htrY.p_zero_iff ⟨x, hxY⟩]; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  dist_r_le_two_mul_p x := by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxY
    · simp only [maxAmalMetricFun_d, maxAmalP_of_mem_left hcov p_X p_Y hxX,
        maxAmalR_of_mem_left hcov r_X r_Y hxX,
        maxAmalDist_of_mem_left _ _ _ hxX (r_X ⟨x, hxX⟩).2]
      exact htrX.dist_r_le_two_mul_p ⟨x, hxX⟩
    · simp only [maxAmalMetricFun_d, maxAmalP_of_mem_right hcov hp_agree hxY,
        maxAmalR_of_mem_right hcov hr_agree hxY,
        maxAmalDist_of_mem_right hne hagree hxY (r_Y ⟨x, hxY⟩).2]
      exact htrY.dist_r_le_two_mul_p ⟨x, hxY⟩

/-! ### Minimal Amalgamation of Two One-Point Extensions -/

/-- Distance function of the **minimal amalgamation** of two one-point extensions `X ∪ {a}` and
`X ∪ {b}` of a nonempty subset `X : Set Z` inside a finite type `Z`. -/
noncomputable def minAmalDist {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    (a b : Z) (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z))
    (x y : Z) : ℝ := by
  classical
  exact if h1 : x ∈ X ∪ {a} ∧ y ∈ X ∪ {a} then M₁.d ⟨x, h1.1⟩ ⟨y, h1.2⟩
  else if h2 : x ∈ X ∪ {b} ∧ y ∈ X ∪ {b} then M₂.d ⟨x, h2.1⟩ ⟨y, h2.2⟩
  else ((Set.toFinite X).toFinset.attach).sup'
    (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hXne))
    fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
      |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩ -
        M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩|

@[grind =]
lemma minAmalDist_of_mem_left {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    (a b : Z) (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z))
    {x y : Z} (hx : x ∈ X ∪ {a}) (hy : y ∈ X ∪ {a}) :
    minAmalDist hXne a b M₁ M₂ x y = M₁.d ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical dsimp only [minAmalDist]; split_ifs with h1 <;> first | rfl | exact absurd ⟨hx, hy⟩ h1

lemma minAmalDist_of_mem_right {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hab : a ≠ b)
    {M₁ : MetricFun (X ∪ {a} : Set Z)} {M₂ : MetricFun (X ∪ {b} : Set Z)}
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
    {x y : Z} (hx : x ∈ X ∪ {b}) (hy : y ∈ X ∪ {b}) :
    minAmalDist hXne a b M₁ M₂ x y = M₂.d ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  have hinter : ∀ {u : Z}, u ∈ X ∪ {a} → u ∈ X ∪ {b} → u ∈ X := fun {u} hu1 hu2 ↦ by
    rcases Set.mem_or_mem_of_mem_union hu1 with huX | hua
    · exact huX
    · have hua' : u = a := Set.mem_singleton_iff.mp hua
      rcases Set.mem_or_mem_of_mem_union hu2 with huX | hub
      · exact False.elim (ha (hua' ▸ huX))
      · exact False.elim (hab (hua'.symm.trans (Set.mem_singleton_iff.mp hub)))
  dsimp only [minAmalDist]; split_ifs with h1 h2
  · exact hagree x (hinter h1.1 hx) y (hinter h1.2 hy)
  · rfl
  · exact absurd ⟨hx, hy⟩ h2

lemma minAmalDist_ab {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b)
    (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z)) :
    minAmalDist hXne a b M₁ M₂ a b =
      ((Set.toFinite X).toFinset.attach).sup'
        (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hXne))
        fun z ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩
              ⟨z.1, Set.mem_union_left {a} hz⟩ -
            M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩
              ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩| := by
  classical
  have hb1 : b ∉ X ∪ {a} := fun h ↦ by
    rcases Set.mem_or_mem_of_mem_union h with hbX | hba
    · exact hb hbX
    · exact hab (Set.mem_singleton_iff.mp hba).symm
  have ha2 : a ∉ X ∪ {b} := fun h ↦ by
    rcases Set.mem_or_mem_of_mem_union h with haX | hab'
    · exact ha haX
    · exact hab (Set.mem_singleton_iff.mp hab')
  dsimp only [minAmalDist]; split_ifs with h1 h2
  · exact absurd h1.2 hb1
  · exact absurd h2.1 ha2
  · rfl

lemma minAmalDist_self {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hab : a ≠ b) (hcov : X ∪ {a, b} = Set.univ)
    {M₁ : MetricFun (X ∪ {a} : Set Z)} {M₂ : MetricFun (X ∪ {b} : Set Z)}
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
    (x : Z) : minAmalDist hXne a b M₁ M₂ x x = 0 := by
  rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ x) with hxX | hxab
  · rw [minAmalDist_of_mem_left hXne a b M₁ M₂
      (Set.mem_union_left {a} hxX) (Set.mem_union_left {a} hxX), M₁.dist_self]
  · rcases Set.mem_insert_iff.mp hxab with hxa | hxb
    · rw [hxa, minAmalDist_of_mem_left hXne a b M₁ M₂
        (Set.mem_union_right X (Set.mem_singleton a))
        (Set.mem_union_right X (Set.mem_singleton a)), M₁.dist_self]
    · rw [Set.mem_singleton_iff.mp hxb, minAmalDist_of_mem_right hXne ha hab hagree
        (Set.mem_union_right X (Set.mem_singleton b))
        (Set.mem_union_right X (Set.mem_singleton b)), M₂.dist_self]

lemma minAmalDist_comm {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z))
    (x y : Z) : minAmalDist hXne a b M₁ M₂ x y = minAmalDist hXne a b M₁ M₂ y x := by
  classical
  by_cases h1 : x ∈ X ∪ {a} ∧ y ∈ X ∪ {a}
  · simp only [minAmalDist, h1.1, h1.2, and_self, ↓reduceDIte]
    exact M₁.dist_comm _ _
  · have h1' : ¬ (y ∈ X ∪ {a} ∧ x ∈ X ∪ {a}) := fun h ↦ h1 ⟨h.2, h.1⟩
    dsimp only [minAmalDist]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1, dite_eq_right_iff.mpr fun h ↦ absurd h h1']
    by_cases h2 : x ∈ X ∪ {b} ∧ y ∈ X ∪ {b}
    · simp only [h2.1, h2.2, and_self, ↓reduceDIte]
      exact M₂.dist_comm _ _
    · have h2' : ¬ (y ∈ X ∪ {b} ∧ x ∈ X ∪ {b}) := fun h ↦ h2 ⟨h.2, h.1⟩
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h h2, dite_eq_right_iff.mpr fun h ↦ absurd h h2']

lemma minAmalDist_nonneg {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    (a b : Z) (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z))
    (x y : Z) : 0 ≤ minAmalDist hXne a b M₁ M₂ x y := by
  classical
  dsimp only [minAmalDist]; split_ifs
  · exact M₁.dist_nonneg _ _
  · exact M₂.dist_nonneg _ _
  · obtain ⟨z₀, hz₀⟩ := hXne
    exact (abs_nonneg _).trans (Finset.le_sup' (s := (Set.toFinite X).toFinset.attach)
      (f := fun z : (Set.toFinite X).toFinset ↦
        have hz := (Set.Finite.mem_toFinset _).mp z.2
        |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩ -
          M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩|)
      (Finset.mem_attach ((Set.toFinite X).toFinset)
        ⟨z₀, (Set.Finite.mem_toFinset _).mpr hz₀⟩))

lemma minAmalDist_triangle {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) (hcov : X ∪ {a, b} = Set.univ)
    {M₁ : MetricFun (X ∪ {a} : Set Z)} {M₂ : MetricFun (X ∪ {b} : Set Z)}
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
    (x y z : Z) :
    minAmalDist hXne a b M₁ M₂ x z ≤
      minAmalDist hXne a b M₁ M₂ x y + minAmalDist hXne a b M₁ M₂ y z := by
  classical
  let d := minAmalDist hXne a b M₁ M₂
  have hmem : ∀ u : Z, u ∈ X ∨ u = a ∨ u = b := fun u ↦ by
    rcases Set.mem_or_mem_of_mem_union (hcov.symm ▸ Set.mem_univ u) with huX | huab
    · exact Or.inl huX
    · rcases Set.mem_insert_iff.mp huab with hua | hub
      · exact Or.inr (Or.inl hua)
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp hub))
  have hle_ab : ∀ w (hw : w ∈ X),
      |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨w, Set.mem_union_left {a} hw⟩ -
        M₂.d ⟨w, Set.mem_union_left {b} hw⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩| ≤
          d a b := fun w hw ↦ by
    dsimp only [d]; rw [minAmalDist_ab hXne ha hb hab M₁ M₂]
    exact Finset.le_sup' (s := (Set.toFinite X).toFinset.attach)
      (f := fun z : (Set.toFinite X).toFinset ↦
        have hz := (Set.Finite.mem_toFinset _).mp z.2
        |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩ -
          M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩|)
      (Finset.mem_attach ((Set.toFinite X).toFinset) ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩)
  have htri_abX : ∀ w (hw : w ∈ X),
      d a b ≤ M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨w, Set.mem_union_left {a} hw⟩ +
        M₂.d ⟨w, Set.mem_union_left {b} hw⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ :=
    fun w hw ↦ by
      dsimp only [d]; rw [minAmalDist_ab hXne ha hb hab M₁ M₂, Finset.sup'_le_iff]
      intro z _; have hz := (Set.Finite.mem_toFinset _).mp z.2; rw [abs_le]
      have h1 := M₁.dist_triangle ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩
        ⟨w, Set.mem_union_left {a} hw⟩ ⟨z.1, Set.mem_union_left {a} hz⟩
      have h2 := M₂.dist_triangle ⟨w, Set.mem_union_left {b} hw⟩
        ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ ⟨z.1, Set.mem_union_left {b} hz⟩
      have h3 := M₂.dist_triangle ⟨z.1, Set.mem_union_left {b} hz⟩
        ⟨w, Set.mem_union_left {b} hw⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩
      have h4 := M₁.dist_triangle ⟨w, Set.mem_union_left {a} hw⟩
        ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩
      have hwz := hagree w hw z.1 hz
      rw [M₂.dist_comm ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩
        ⟨z.1, Set.mem_union_left {b} hz⟩] at h2
      rw [M₂.dist_comm ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨w, Set.mem_union_left {b} hw⟩] at h3
      rw [M₁.dist_comm ⟨w, Set.mem_union_left {a} hw⟩
        ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩] at h4
      exact ⟨by linarith, by linarith⟩
  have hside : ∀ w (hw : w ∈ X), d w b ≤ d w a + d a b ∧ d w a ≤ d w b + d a b := fun w hw ↦ by
    have hdwa : d w a = M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩
        ⟨w, Set.mem_union_left {a} hw⟩ :=
      (minAmalDist_of_mem_left hXne a b M₁ M₂ (Set.mem_union_left {a} hw)
        (Set.mem_union_right X (Set.mem_singleton a))).trans (M₁.dist_comm _ _)
    have hdwb : d w b = M₂.d ⟨w, Set.mem_union_left {b} hw⟩
        ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ :=
      minAmalDist_of_mem_right hXne ha hab hagree (Set.mem_union_left {b} hw)
        (Set.mem_union_right X (Set.mem_singleton b))
    have habs := abs_le.mp (hle_ab w hw); exact ⟨by linarith, by linarith⟩
  have hmid : ∀ w (hw : w ∈ X), d a b ≤ d a w + d w b := fun w hw ↦ by
    have hdaw : d a w = M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩
        ⟨w, Set.mem_union_left {a} hw⟩ :=
      minAmalDist_of_mem_left hXne a b M₁ M₂ (Set.mem_union_right X (Set.mem_singleton a))
        (Set.mem_union_left {a} hw)
    have hdwb : d w b = M₂.d ⟨w, Set.mem_union_left {b} hw⟩
        ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ :=
      minAmalDist_of_mem_right hXne ha hab hagree (Set.mem_union_left {b} hw)
        (Set.mem_union_right X (Set.mem_singleton b))
    linarith [htri_abX w hw]
  have hsub1 : ∀ {u v w : Z}, u ∈ X ∪ {a} → v ∈ X ∪ {a} → w ∈ X ∪ {a} →
      d u w ≤ d u v + d v w := fun hu hv hw ↦ by
    dsimp only [d]
    rw [minAmalDist_of_mem_left hXne a b M₁ M₂ hu hw,
      minAmalDist_of_mem_left hXne a b M₁ M₂ hu hv,
      minAmalDist_of_mem_left hXne a b M₁ M₂ hv hw]
    exact M₁.dist_triangle _ _ _
  have hsub2 : ∀ {u v w : Z}, u ∈ X ∪ {b} → v ∈ X ∪ {b} → w ∈ X ∪ {b} →
      d u w ≤ d u v + d v w := fun hu hv hw ↦ by
    dsimp only [d]
    rw [minAmalDist_of_mem_right hXne ha hab hagree hu hw,
      minAmalDist_of_mem_right hXne ha hab hagree hu hv,
      minAmalDist_of_mem_right hXne ha hab hagree hv hw]
    exact M₂.dist_triangle _ _ _
  have hself0 : ∀ u : Z, d u u = 0 := minAmalDist_self hXne ha hab hcov hagree
  have hcomm : ∀ u v : Z, d u v = d v u := minAmalDist_comm hXne M₁ M₂
  change d x z ≤ d x y + d y z
  by_cases hxy : x = y
  · rw [hxy, hself0 y, zero_add]
  by_cases hyz : y = z
  · rw [← hyz, hself0 y, add_zero]
  by_cases hxz : x = z
  · rw [hxz, hself0 z]; linarith [minAmalDist_nonneg hXne a b M₁ M₂ z y,
      minAmalDist_nonneg hXne a b M₁ M₂ y z]
  by_cases h1 : x ∈ X ∪ {a} ∧ y ∈ X ∪ {a} ∧ z ∈ X ∪ {a}
  · exact hsub1 h1.1 h1.2.1 h1.2.2
  by_cases h2 : x ∈ X ∪ {b} ∧ y ∈ X ∪ {b} ∧ z ∈ X ∪ {b}
  · exact hsub2 h2.1 h2.2.1 h2.2.2
  have ha1 : a ∈ X ∪ {a} := Set.mem_union_right X (Set.mem_singleton a)
  have hb2 : b ∈ X ∪ {b} := Set.mem_union_right X (Set.mem_singleton b)
  rcases hmem x with hxX | hxa | hxb
  · rcases hmem y with hyX | hya | hyb
    · rcases hmem z with hzX | hza | hzb
      · exact False.elim (h1 ⟨Set.mem_union_left {a} hxX, Set.mem_union_left {a} hyX,
          Set.mem_union_left {a} hzX⟩)
      · exact False.elim (h1 ⟨Set.mem_union_left {a} hxX, Set.mem_union_left {a} hyX,
          hza ▸ ha1⟩)
      · exact False.elim (h2 ⟨Set.mem_union_left {b} hxX, Set.mem_union_left {b} hyX,
          hzb ▸ hb2⟩)
    · rcases hmem z with hzX | hza | hzb
      · exact False.elim (h1 ⟨Set.mem_union_left {a} hxX, hya ▸ ha1,
          Set.mem_union_left {a} hzX⟩)
      · exact False.elim (hyz (hya.trans hza.symm))
      · rw [hya, hzb]; exact (hside x hxX).1
    · rcases hmem z with hzX | hza | hzb
      · exact False.elim (h2 ⟨Set.mem_union_left {b} hxX, hyb ▸ hb2,
          Set.mem_union_left {b} hzX⟩)
      · rw [hyb, hza, hcomm b a]; exact (hside x hxX).2
      · exact False.elim (hyz (hyb.trans hzb.symm))
  · rcases hmem y with hyX | hya | hyb
    · rcases hmem z with hzX | hza | hzb
      · exact False.elim (h1 ⟨hxa ▸ ha1, Set.mem_union_left {a} hyX,
          Set.mem_union_left {a} hzX⟩)
      · exact False.elim (hxz (hxa.trans hza.symm))
      · rw [hxa, hzb]; exact hmid y hyX
    · exact False.elim (hxy (hxa.trans hya.symm))
    · rcases hmem z with hzX | hza | hzb
      · rw [hxa, hyb, hcomm a z, hcomm b z]; linarith [(hside z hzX).2]
      · exact False.elim (hxz (hxa.trans hza.symm))
      · exact False.elim (hyz (hyb.trans hzb.symm))
  · rcases hmem y with hyX | hya | hyb
    · rcases hmem z with hzX | hza | hzb
      · exact False.elim (h2 ⟨hxb ▸ hb2, Set.mem_union_left {b} hyX,
          Set.mem_union_left {b} hzX⟩)
      · rw [hxb, hza, hcomm b a, hcomm b y, hcomm y a]; linarith [hmid y hyX]
      · exact False.elim (hxz (hxb.trans hzb.symm))
    · rcases hmem z with hzX | hza | hzb
      · rw [hxb, hya, hcomm b z, hcomm b a, hcomm a z]; linarith [(hside z hzX).1]
      · exact False.elim (hyz (hya.trans hza.symm))
      · exact False.elim (hxz (hxb.trans hzb.symm))
    · exact False.elim (hxy (hxb.trans hyb.symm))

/-- Minimal amalgamation preserves rationality of pairwise distances. -/
lemma minAmalDist_rat {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} {M₁ : MetricFun (X ∪ {a} : Set Z)} {M₂ : MetricFun (X ∪ {b} : Set Z)}
    (hrat₁ : M₁.IsRational) (hrat₂ : M₂.IsRational) (x y : Z) :
    ∃ q : ℚ, minAmalDist hXne a b M₁ M₂ x y = (q : ℝ) := by
  classical
  dsimp only [minAmalDist]; split_ifs
  · exact hrat₁ _ _
  · exact hrat₂ _ _
  · obtain ⟨w, _, hw_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hXne))
      fun z : (Set.toFinite X).toFinset ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
        |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩ -
          M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩|
    change IsRatVal' _; rw [hw_eq]; have hw := (Set.Finite.mem_toFinset _).mp w.2
    exact isRatVal'_abs (isRatVal'_sub
      (hrat₁ ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨w.1, Set.mem_union_left {a} hw⟩)
      (hrat₂ ⟨w.1, Set.mem_union_left {b} hw⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩))

/-- **Exact separation criterion for minimal amalgamation**: the minimal amalgamation `minAmalDist`
separates distinct points if and only if `a` and `b` induce distinct distance profiles on `X`. -/
theorem minAmal_isMetric_iff {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b)
    {M₁ : MetricFun (X ∪ {a} : Set Z)} {M₂ : MetricFun (X ∪ {b} : Set Z)}
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩) :
    (∀ x y : Z, minAmalDist hXne a b M₁ M₂ x y = 0 → x = y) ↔
      ∃ (z : Z) (hz : z ∈ X),
        M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z, Set.mem_union_left {a} hz⟩ ≠
          M₂.d ⟨z, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩ := by
  classical
  constructor
  · intro hsep
    have hpos : 0 < minAmalDist hXne a b M₁ M₂ a b :=
      lt_of_le_of_ne (minAmalDist_nonneg hXne a b M₁ M₂ a b) fun h0 ↦ hab (hsep a b h0.symm)
    rw [minAmalDist_ab hXne ha hb hab M₁ M₂] at hpos
    obtain ⟨w, _, hw_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.attach_nonempty_iff.mpr ((Set.Finite.toFinset_nonempty _).mpr hXne))
      fun z : (Set.toFinite X).toFinset ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
        |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩ -
          M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩|
    rw [hw_eq] at hpos
    exact ⟨w.1, (Set.Finite.mem_toFinset _).mp w.2, sub_ne_zero.mp (abs_pos.mp hpos)⟩
  · rintro ⟨w, hw, hne⟩ x y h0
    have hpos_ab : 0 < minAmalDist hXne a b M₁ M₂ a b := by
      rw [minAmalDist_ab hXne ha hb hab M₁ M₂]
      exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) (Finset.le_sup'
        (s := (Set.toFinite X).toFinset.attach)
        (f := fun z : (Set.toFinite X).toFinset ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          |M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z.1, Set.mem_union_left {a} hz⟩ -
            M₂.d ⟨z.1, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩|)
        (Finset.mem_attach ((Set.toFinite X).toFinset)
          ⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩))
    by_cases h1 : x ∈ X ∪ {a} ∧ y ∈ X ∪ {a}
    · rw [minAmalDist_of_mem_left hXne a b M₁ M₂ h1.1 h1.2] at h0
      exact congrArg Subtype.val (M₁.eq_of_dist_eq_zero h0)
    by_cases h2 : x ∈ X ∪ {b} ∧ y ∈ X ∪ {b}
    · rw [minAmalDist_of_mem_right hXne ha hab hagree h2.1 h2.2] at h0
      exact congrArg Subtype.val (M₂.eq_of_dist_eq_zero h0)
    · exfalso
      have hval : minAmalDist hXne a b M₁ M₂ x y = minAmalDist hXne a b M₁ M₂ a b := by
        rw [minAmalDist_ab hXne ha hb hab M₁ M₂]; dsimp only [minAmalDist]; split_ifs; rfl
      linarith

/-- Package the minimal amalgamation as a `MetricFun Z` under the sharp separation hypothesis
`∃ z ∈ X, d₁(a, z) ≠ d₂(z, b)`. -/
@[expose] noncomputable def minAmalMetricFun {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) (hcov : X ∪ {a, b} = Set.univ)
    (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z))
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
    (hsep : ∃ (z : Z) (hz : z ∈ X),
      M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z, Set.mem_union_left {a} hz⟩ ≠
        M₂.d ⟨z, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩) :
    MetricFun Z where
  d := minAmalDist hXne a b M₁ M₂
  dist_self := minAmalDist_self hXne ha hab hcov hagree
  eq_of_dist_eq_zero {x y} h0 := (minAmal_isMetric_iff hXne ha hb hab hagree).mpr hsep x y h0
  dist_comm := minAmalDist_comm hXne M₁ M₂
  dist_triangle := minAmalDist_triangle hXne ha hb hab hcov hagree

@[simp, grind =]
lemma minAmalMetricFun_d {Z : Type*} [Finite Z] {X : Set Z} (hXne : X.Nonempty)
    {a b : Z} (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) (hcov : X ∪ {a, b} = Set.univ)
    (M₁ : MetricFun (X ∪ {a} : Set Z)) (M₂ : MetricFun (X ∪ {b} : Set Z))
    (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
    (hsep : ∃ (z : Z) (hz : z ∈ X),
      M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z, Set.mem_union_left {a} hz⟩ ≠
        M₂.d ⟨z, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩)
    (x y : Z) :
    (minAmalMetricFun hXne ha hb hab hcov M₁ M₂ hagree hsep).d x y =
      minAmalDist hXne a b M₁ M₂ x y := rfl

/-- Counterexample showing that minimal amalgamation need not satisfy positivity `d(a, b) > 0`
without a separation assumption on `X`: on `Fin 3` with `X = {0}`, `a = 1`, `b = 2`, and discrete
unit metrics on `X ∪ {1}` and `X ∪ {2}`, `minAmalDist 1 2 = 0` even though `1 ≠ 2`. -/
theorem minAmal_not_metric_counterexample :
    ∃ (X : Set (Fin 3)) (hXne : X.Nonempty) (a b : Fin 3),
      a ∉ X ∧ b ∉ X ∧ a ≠ b ∧ X ∪ {a, b} = Set.univ ∧
      ∃ (M₁ : MetricFun (X ∪ {a} : Set (Fin 3))) (M₂ : MetricFun (X ∪ {b} : Set (Fin 3))),
        (∀ x (hx : x ∈ X) y (hy : y ∈ X),
          M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
            M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩) ∧
        M₁.IsRational ∧ M₂.IsRational ∧ minAmalDist hXne a b M₁ M₂ a b = 0 := by
  classical
  let X : Set (Fin 3) := {0}; have hXne : X.Nonempty := ⟨0, rfl⟩
  have ha : (1 : Fin 3) ∉ X := by decide
  have hb : (2 : Fin 3) ∉ X := by decide
  have hab : (1 : Fin 3) ≠ 2 := by decide
  have hcov : X ∪ {(1 : Fin 3), 2} = Set.univ := by ext k; fin_cases k <;> simp [X]
  let disc : ∀ S : Set (Fin 3), MetricFun S := fun S ↦
    { d := fun u v ↦ if u = v then 0 else 1, dist_self := fun u ↦ by simp
      eq_of_dist_eq_zero := fun {u v} h ↦ by by_contra hne; simp [hne] at h
      dist_comm := fun u v ↦ by by_cases h : u = v <;> simp [h, eq_comm]
      dist_triangle := fun u v w ↦ by
        by_cases h1 : u = w <;> by_cases h2 : u = v <;> by_cases h3 : v = w <;> simp_all }
  refine ⟨X, hXne, 1, 2, ha, hb, hab, hcov, disc _, disc _, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; obtain rfl : x = 0 := hx; obtain rfl : y = 0 := hy; simp [disc]
  · intro u v; dsimp only [disc]; split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · intro u v; dsimp only [disc]; split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rw [minAmalDist_ab hXne ha hb hab (disc _) (disc _)]; refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro z _
      have hz := (Set.Finite.mem_toFinset _).mp z.2
      have hz0 : z.1 = 0 := Set.mem_singleton_iff.mp hz
      have hne1 : (⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩ : (X ∪ {1} : Set (Fin 3))) ≠
          ⟨z.1, Set.mem_union_left {1} hz⟩ :=
        fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (hz0 ▸ congrArg Subtype.val h)
      have hne2 : (⟨z.1, Set.mem_union_left {2} hz⟩ : (X ∪ {2} : Set (Fin 3))) ≠
          ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩ :=
        fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hz0 ▸ congrArg Subtype.val h)
      simp [disc, hne1, hne2]
    · exact (abs_nonneg _).trans (Finset.le_sup' (s := (Set.toFinite X).toFinset.attach)
        (f := fun z : (Set.toFinite X).toFinset ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
          |(disc (X ∪ {1})).d ⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩
              ⟨z.1, Set.mem_union_left {1} hz⟩ -
            (disc (X ∪ {2})).d ⟨z.1, Set.mem_union_left {2} hz⟩
              ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩|)
        (Finset.mem_attach ((Set.toFinite X).toFinset)
          ⟨0, (Set.Finite.mem_toFinset _).mpr rfl⟩))

/-- Non-degenerate inhabitant witness for `minAmalMetricFun`: on `Fin 3` with `X = {0}`, `a = 1`,
`b = 2`, `d₁(1, 0) = 1`, and `d₂(0, 2) = 2`, the separation hypothesis holds and `minAmalMetricFun`
yields a rational metric with `d 1 2 = 1`. -/
theorem minAmal_isMetric_witness :
    ∃ (X : Set (Fin 3)) (hXne : X.Nonempty) (a b : Fin 3)
      (ha : a ∉ X) (hb : b ∉ X) (hab : a ≠ b) (hcov : X ∪ {a, b} = Set.univ)
      (M₁ : MetricFun (X ∪ {a} : Set (Fin 3))) (M₂ : MetricFun (X ∪ {b} : Set (Fin 3)))
      (hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
        M₁.d ⟨x, Set.mem_union_left {a} hx⟩ ⟨y, Set.mem_union_left {a} hy⟩ =
          M₂.d ⟨x, Set.mem_union_left {b} hx⟩ ⟨y, Set.mem_union_left {b} hy⟩)
      (hsep : ∃ (z : Fin 3) (hz : z ∈ X),
        M₁.d ⟨a, Set.mem_union_right X (Set.mem_singleton a)⟩ ⟨z, Set.mem_union_left {a} hz⟩ ≠
          M₂.d ⟨z, Set.mem_union_left {b} hz⟩ ⟨b, Set.mem_union_right X (Set.mem_singleton b)⟩),
      (minAmalMetricFun hXne ha hb hab hcov M₁ M₂ hagree hsep).d a b = 1 := by
  classical
  let X : Set (Fin 3) := {0}; have hXne : X.Nonempty := ⟨0, rfl⟩
  have ha : (1 : Fin 3) ∉ X := by decide
  have hb : (2 : Fin 3) ∉ X := by decide
  have hab : (1 : Fin 3) ≠ 2 := by decide
  have hcov : X ∪ {(1 : Fin 3), 2} = Set.univ := by ext k; fin_cases k <;> simp [X]
  let constMF : ∀ (S : Set (Fin 3)) (c : ℝ), 0 < c → MetricFun S := fun S c hc ↦
    { d := fun u v ↦ if u = v then 0 else c
      dist_self := fun u ↦ by simp
      eq_of_dist_eq_zero := fun {u v} h ↦ by
        by_contra hne
        split_ifs at h
        exact hc.ne' h
      dist_comm := fun u v ↦ by by_cases h : u = v <;> simp [h, eq_comm]
      dist_triangle := fun u v w ↦ by
        by_cases h1 : u = w <;> by_cases h2 : u = v <;> by_cases h3 : v = w <;>
          simp_all [hc.le] }
  let M₁ := constMF (X ∪ {1}) 1 zero_lt_one
  let M₂ := constMF (X ∪ {2}) 2 zero_lt_two
  have hagree : ∀ x (hx : x ∈ X) y (hy : y ∈ X),
      M₁.d ⟨x, Set.mem_union_left {1} hx⟩ ⟨y, Set.mem_union_left {1} hy⟩ =
        M₂.d ⟨x, Set.mem_union_left {2} hx⟩ ⟨y, Set.mem_union_left {2} hy⟩ := by
    intro x hx y hy; obtain rfl : x = 0 := hx; obtain rfl : y = 0 := hy; simp [M₁, M₂, constMF]
  have hsep : ∃ (z : Fin 3) (hz : z ∈ X),
      M₁.d ⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩ ⟨z, Set.mem_union_left {1} hz⟩ ≠
        M₂.d ⟨z, Set.mem_union_left {2} hz⟩ ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩ := by
    refine ⟨0, rfl, ?_⟩
    have hne1 : (⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩ : (X ∪ {1} : Set (Fin 3))) ≠
        ⟨0, Set.mem_union_left {1} rfl⟩ := by decide
    have hne2 : (⟨0, Set.mem_union_left {2} rfl⟩ : (X ∪ {2} : Set (Fin 3))) ≠
        ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩ := by decide
    simp [M₁, M₂, constMF, hne1, hne2]
  refine ⟨X, hXne, 1, 2, ha, hb, hab, hcov, M₁, M₂, hagree, hsep, ?_⟩
  rw [minAmalMetricFun_d, minAmalDist_ab hXne ha hb hab M₁ M₂]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro z _
    have hz := (Set.Finite.mem_toFinset _).mp z.2
    have hz0 : z.1 = 0 := Set.mem_singleton_iff.mp hz
    have hne1 : (⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩ : (X ∪ {1} : Set (Fin 3))) ≠
        ⟨z.1, Set.mem_union_left {1} hz⟩ :=
      fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (hz0 ▸ congrArg Subtype.val h)
    have hne2 : (⟨z.1, Set.mem_union_left {2} hz⟩ : (X ∪ {2} : Set (Fin 3))) ≠
        ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩ :=
      fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hz0 ▸ congrArg Subtype.val h)
    simp [M₁, M₂, constMF, hne1, hne2]; norm_num
  · have hne1 : (⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩ : (X ∪ {1} : Set (Fin 3))) ≠
        ⟨0, Set.mem_union_left {1} rfl⟩ := by decide
    have hne2 : (⟨0, Set.mem_union_left {2} rfl⟩ : (X ∪ {2} : Set (Fin 3))) ≠
        ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩ := by decide
    have hle := Finset.le_sup' (s := (Set.toFinite X).toFinset.attach)
      (f := fun z : (Set.toFinite X).toFinset ↦ have hz := (Set.Finite.mem_toFinset _).mp z.2
        |M₁.d ⟨1, Set.mem_union_right X (Set.mem_singleton 1)⟩ ⟨z.1, Set.mem_union_left {1} hz⟩ -
          M₂.d ⟨z.1, Set.mem_union_left {2} hz⟩ ⟨2, Set.mem_union_right X (Set.mem_singleton 2)⟩|)
      (Finset.mem_attach ((Set.toFinite X).toFinset)
        ⟨0, (Set.Finite.mem_toFinset _).mpr rfl⟩)
    simp only [M₁, M₂, constMF, hne1, hne2, ↓reduceIte] at hle
    linarith [abs_nonneg ((1 : ℝ) - 2), show |(1 : ℝ) - 2| = 1 by norm_num]

end Papers.arxiv_2604_05813

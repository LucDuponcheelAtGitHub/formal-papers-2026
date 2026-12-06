module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33841.CompactnessProperties
public import Papers.arxiv_2609_33841.RegularSubmetric
public import Mathlib.Topology.UniformSpace.Uniformizable

import Mathlib.Topology.Order.LeftRightNhds

/-!
# Reversibly Càdlàg Functions and Compactness in Hausdorff Spaces

This module formalizes Section 5 (`Cadlaguity_ArXiv.tex:555–677`) of Adam Jakubowski,
*Càdlàguity and compactness in submetric spaces* (`arXiv:2609.33841v1`), establishing the
elementary covering criterion for the compactness of the extended value set $K_x$ of a reversibly
càdlàg trajectory in an arbitrary Hausdorff space, together with its application to completely
regular spaces.

## Main declarations

- `Papers.arxiv_2609_33841.leftLimitFun`: the left-limit trajectory $y_x$ defined by
  $y_x(t) = x(t-)$ for $t > 0$ and $y_x(t) = x(0)$ for $t \le 0$ (Eq. (15), Definition 5.1).
- `Papers.arxiv_2609_33841.IsCagladOn`, `Papers.arxiv_2609_33841.IsReversiblyCadlagOn`:
  càglàd functions on $[0, T]$ and reversibly càdlàg functions (`IsCadlagOn T x` with
  `leftLimitFun x` càglàd on $[0, T]$).
- `Papers.arxiv_2609_33841.extendCadlag`, `Papers.arxiv_2609_33841.isGoodInterval`,
  `Papers.arxiv_2609_33841.goodIntervalUnion`, `Papers.arxiv_2609_33841.cadlagBadSet`,
  `Papers.arxiv_2609_33841.finite_cadlagBadSet`: constant extension of $x$ outside $[0, T]$, good
  open intervals, and finiteness of the exceptional set $B = [0, T] \setminus S$ (Lemma 5.3).
- `Papers.arxiv_2609_33841.exists_finset_cover_cadlagValues`,
  `Papers.arxiv_2609_33841.exists_finset_cover_cagladValues`,
  `Papers.arxiv_2609_33841.isCompact_extendedCadlagValues_of_isReversiblyCadlagOn`: finite
  subcovers of $V_x$ and $V_{y_x}$ and $\tau$-compactness of $K_x$ in any Hausdorff space for
  reversibly càdlàg functions (Theorem 5.2).
- `Papers.arxiv_2609_33841.not_isReversiblyCadlagOn_of_not_isCompact_extendedCadlagValues`:
  contrapositive showing that any trajectory in a Hausdorff space whose extended value set $K_x$ is
  not compact fails to be reversibly càdlàg (Example 5.4, revisiting Example 4.4).
- `Papers.arxiv_2609_33841.isReversiblyCadlagOn_of_completelyRegularSpace`,
  `Papers.arxiv_2609_33841.isCompact_extendedCadlagValues_of_completelyRegularSpace`: every
  càdlàg trajectory in a completely regular Hausdorff space is reversibly càdlàg and has compact
  extended value set $K_x$ (Corollary 5.5, `Cadlaguity_ArXiv.tex:662–677`).

## Source correspondence

- Definition 5.1 and Eq. (15) (`Cadlaguity_ArXiv.tex:562–567`):
  `Papers.arxiv_2609_33841.leftLimitFun`,
  `Papers.arxiv_2609_33841.IsCagladOn`, `Papers.arxiv_2609_33841.IsReversiblyCadlagOn`.
- Extension and good-interval setup (`Cadlaguity_ArXiv.tex:573–593`):
  `Papers.arxiv_2609_33841.extendCadlag`, `Papers.arxiv_2609_33841.isGoodInterval`,
  `Papers.arxiv_2609_33841.goodIntervalUnion`, `Papers.arxiv_2609_33841.cadlagBadSet`.
- Lemma 5.3 (`Cadlaguity_ArXiv.tex:595–627`): `Papers.arxiv_2609_33841.finite_cadlagBadSet`.
- Theorem 5.2 (`Cadlaguity_ArXiv.tex:570–656`):
  `Papers.arxiv_2609_33841.exists_finset_cover_cadlagValues`,
  `Papers.arxiv_2609_33841.exists_finset_cover_cagladValues`,
  `Papers.arxiv_2609_33841.isCompact_extendedCadlagValues_of_isReversiblyCadlagOn`.
- Example 5.4 (`Cadlaguity_ArXiv.tex:658–660`, revisiting Example 4.4):
  `Papers.arxiv_2609_33841.not_isReversiblyCadlagOn_of_not_isCompact_extendedCadlagValues`.
- Corollary 5.5 (`Cadlaguity_ArXiv.tex:662–677`):
  `Papers.arxiv_2609_33841.isReversiblyCadlagOn_of_completelyRegularSpace`,
  `Papers.arxiv_2609_33841.isCompact_extendedCadlagValues_of_completelyRegularSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter TopologicalSpace
open scoped Topology Uniformity

section ReversiblyCadlagDefinitions

/-- The left-limit trajectory `y_x` (Eq. (15), Definition 5.1), given by `y_x(t) = x(t-)` for
`t > 0` and `y_x(t) = x(0)` for `t ≤ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leftLimitFun {X : Type*} [TopologicalSpace X] [Nonempty X] (x : ℝ → X)
    (t : ℝ) : X :=
  if 0 < t then leftLimitVal x t else x 0

/-- Explicit unfolding of `leftLimitFun`. -/
lemma leftLimitFun_def {X : Type*} [TopologicalSpace X] [Nonempty X] (x : ℝ → X) :
    leftLimitFun x = fun t ↦ if 0 < t then leftLimitVal x t else x 0 :=
  rfl

/-- Evaluation of `leftLimitFun` at positive times `t > 0`. -/
@[simp]
lemma leftLimitFun_of_pos {X : Type*} [TopologicalSpace X] [Nonempty X] (x : ℝ → X) {t : ℝ}
    (ht : 0 < t) :
    leftLimitFun x t = leftLimitVal x t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `leftLimitFun` at nonpositive times `t ≤ 0`. -/
@[simp]
lemma leftLimitFun_of_nonpos {X : Type*} [TopologicalSpace X] [Nonempty X] (x : ℝ → X) {t : ℝ}
    (ht : t ≤ 0) :
    leftLimitFun x t = x 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- A function `y : ℝ → X` is *càglàd on `[0, T]`* if it is left-continuous at every `t ∈ (0, T]`
and admits a right limit at every `t ∈ [0, T)`. -/
@[nolint defsWithUnderscore]
def IsCagladOn {X : Type*} [TopologicalSpace X] (T : ℝ) (y : ℝ → X) : Prop :=
  (∀ t ∈ Set.Ioc (0 : ℝ) T, ContinuousWithinAt y (Set.Iio t) t) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) T, ∃ r : X, Tendsto y (𝓝[>] t) (𝓝 r))

/-- Explicit unfolding of `IsCagladOn`. -/
lemma isCagladOn_def {X : Type*} [TopologicalSpace X] (T : ℝ) (y : ℝ → X) :
    IsCagladOn T y ↔
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ContinuousWithinAt y (Set.Iio t) t) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) T, ∃ r : X, Tendsto y (𝓝[>] t) (𝓝 r)) :=
  Iff.rfl

/-- A function `x : ℝ → X` is *reversibly càdlàg on `[0, T]`* if `x` is càdlàg on `[0, T]` and its
left-limit trajectory `leftLimitFun x` is càglàd on `[0, T]`. -/
@[nolint defsWithUnderscore]
def IsReversiblyCadlagOn {X : Type*} [TopologicalSpace X] [Nonempty X] (T : ℝ) (x : ℝ → X) : Prop :=
  IsCadlagOn T x ∧ IsCagladOn T (leftLimitFun x)

/-- Explicit unfolding of `IsReversiblyCadlagOn`. -/
lemma isReversiblyCadlagOn_def {X : Type*} [TopologicalSpace X] [Nonempty X] (T : ℝ) (x : ℝ → X) :
    IsReversiblyCadlagOn T x ↔ IsCadlagOn T x ∧ IsCagladOn T (leftLimitFun x) :=
  Iff.rfl

private lemma tendsto_sub_nhdsGT {T s : ℝ} :
    Tendsto (fun u ↦ T - u) (𝓝[>] s) (𝓝[<] (T - s)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact (continuous_const.sub continuous_id).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_lt_sub_left hu T

private lemma tendsto_sub_nhdsLT {T s : ℝ} :
    Tendsto (fun u ↦ T - u) (𝓝[<] s) (𝓝[>] (T - s)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact (continuous_const.sub continuous_id).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_lt_sub_left hu T

/-- Time reversal `s ↦ y (T - s)` turns a càglàd function on `[0, T]` into a càdlàg function on
`[0, T]`. -/
lemma IsCagladOn.isCadlagOn_rev {X : Type*} [TopologicalSpace X] {T : ℝ} {y : ℝ → X}
    (hy : IsCagladOn T y) :
    IsCadlagOn T (fun s ↦ y (T - s)) := by
  rw [isCadlagOn_def]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hTs : T - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, sub_le_self T hs.1⟩
    exact Tendsto.comp (hy.1 (T - s) hTs) tendsto_sub_nhdsGT
  · have hTs : T - s ∈ Set.Ico (0 : ℝ) T := ⟨sub_nonneg.mpr hs.2, sub_lt_self T hs.1⟩
    rcases hy.2 (T - s) hTs with ⟨r, hr⟩
    exact ⟨r, hr.comp tendsto_sub_nhdsLT⟩

end ReversiblyCadlagDefinitions

section GoodIntervalsAndLemma1

private lemma tendsto_leftLimitVal_of_isCadlagOn {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {T : ℝ} {x : ℝ → X} (hx : IsCadlagOn T x) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    Tendsto x (𝓝[<] t) (𝓝 (leftLimitVal x t)) := by
  rcases ((isCadlagOn_def T x).mp hx).2 t ht with ⟨l, hl⟩
  have hlim : leftLimitVal x t = l := by
    rw [leftLimitVal_def]
    exact hl.limUnder_eq
  rwa [hlim]

private lemma exists_Ioo_right_of_isCadlagOn {X : Type*} [TopologicalSpace X] {T : ℝ}
    {x : ℝ → X} (hx : IsCadlagOn T x) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T) {W : Set X}
    (hW : IsOpen W) (hxt : x t ∈ W) :
    ∃ ε > 0, ∀ s ∈ Set.Ioo t (t + ε), x s ∈ W := by
  have hmem : ∀ᶠ s in 𝓝[>] t, x s ∈ W := (((isCadlagOn_def T x).mp hx).1 t ht) (hW.mem_nhds hxt)
  rcases (nhdsGT_basis t).eventually_iff.mp hmem with ⟨b, htb, hb⟩
  refine ⟨b - t, sub_pos.mpr htb, fun s hs ↦ hb ?_⟩
  rw [add_sub_cancel] at hs
  exact hs

private lemma exists_Ioo_left_of_isCadlagOn {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {T : ℝ} {x : ℝ → X} (hx : IsCadlagOn T x) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {W : Set X} (hW : IsOpen W) (hxl : leftLimitVal x t ∈ W) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, x s ∈ W := by
  have hmem : ∀ᶠ s in 𝓝[<] t, x s ∈ W :=
    (tendsto_leftLimitVal_of_isCadlagOn hx ht) (hW.mem_nhds hxl)
  rcases (nhdsLT_basis t).eventually_iff.mp hmem with ⟨a, hat, ha⟩
  refine ⟨t - a, sub_pos.mpr hat, fun s hs ↦ ha ?_⟩
  rw [sub_sub_cancel] at hs
  exact hs

/-- Constant extension of `x` from `[0, T]` to `ℝ` (`x(t) = x(0)` for `t < 0` and `x(t) = x(T)`
for `t > T`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def extendCadlag {X : Type*} (T : ℝ) (x : ℝ → X) (t : ℝ) : X :=
  if t < 0 then x 0 else if T < t then x T else x t

/-- Explicit unfolding of `extendCadlag`. -/
lemma extendCadlag_def {X : Type*} (T : ℝ) (x : ℝ → X) :
    extendCadlag T x = fun t ↦ if t < 0 then x 0 else if T < t then x T else x t :=
  rfl

/-- Evaluation of `extendCadlag` for `t < 0`. -/
@[simp]
lemma extendCadlag_of_lt_zero {X : Type*} (T : ℝ) (x : ℝ → X) {t : ℝ} (ht : t < 0) :
    extendCadlag T x t = x 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `extendCadlag` for `t > T` when `0 ≤ T`. -/
@[simp]
lemma extendCadlag_of_gt {X : Type*} {T : ℝ} (x : ℝ → X) (hT : 0 ≤ T) {t : ℝ} (ht : T < t) :
    extendCadlag T x t = x T := by
  have h0 : ¬ t < 0 := not_lt.mpr (hT.trans ht.le)
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h h0).trans (ite_eq_left_iff.mpr fun h ↦ absurd ht h)

/-- Evaluation of `extendCadlag` on `[0, T]`. -/
@[simp]
lemma extendCadlag_of_mem_Icc {X : Type*} {T : ℝ} (x : ℝ → X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    extendCadlag T x t = x t := by
  have h0 : ¬ t < 0 := not_lt.mpr ht.1
  have hT : ¬ T < t := not_lt.mpr ht.2
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h h0).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hT)

/-- The trajectory value set `cadlagValues T` is unchanged by `extendCadlag`. -/
lemma cadlagValues_extendCadlag {X : Type*} {T : ℝ} (x : ℝ → X) :
    cadlagValues T (extendCadlag T x) = cadlagValues T x := by
  ext y
  rw [cadlagValues_def, cadlagValues_def]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (extendCadlag_of_mem_Icc x ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, extendCadlag_of_mem_Icc x ht⟩

/-- The extended value set `extendedCadlagValues T` is unchanged by `extendCadlag`. -/
lemma extendedCadlagValues_extendCadlag {X : Type*} [TopologicalSpace X] [Nonempty X] {T : ℝ}
    (x : ℝ → X) :
    extendedCadlagValues T (extendCadlag T x) = extendedCadlagValues T x := by
  have hleft : ∀ t ∈ Set.Ioc (0 : ℝ) T, leftLimitVal (extendCadlag T x) t = leftLimitVal x t := by
    intro t ht
    have heq : extendCadlag T x =ᶠ[𝓝[<] t] x := by
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact extendCadlag_of_mem_Icc x ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [leftLimitVal_def, leftLimitVal_def]
    simp only [Filter.limUnder, Filter.map_congr heq]
  rw [extendedCadlagValues_def, extendedCadlagValues_def, cadlagValues_extendCadlag]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hleft t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, hleft t ht⟩

/-- An open interval `I ⊆ ℝ` is *good* for `x` and an open cover `U` if `extendCadlag T x '' I`
is contained in some cover member `U α`. -/
@[nolint defsWithUnderscore]
def isGoodInterval {X : Type*} {ι : Type*} (U : ι → Set X) (T : ℝ) (x : ℝ → X)
    (I : Set ℝ) : Prop :=
  IsOpen I ∧ Set.OrdConnected I ∧ ∃ α : ι, extendCadlag T x '' I ⊆ U α

/-- Explicit unfolding of `isGoodInterval`. -/
lemma isGoodInterval_def {X : Type*} {ι : Type*} (U : ι → Set X) (T : ℝ) (x : ℝ → X)
    (I : Set ℝ) :
    isGoodInterval U T x I ↔
      IsOpen I ∧ Set.OrdConnected I ∧ ∃ α : ι, extendCadlag T x '' I ⊆ U α :=
  Iff.rfl

/-- The union `S` of all good open intervals for `x` and `U`. -/
@[nolint defsWithUnderscore]
def goodIntervalUnion {X : Type*} {ι : Type*} (U : ι → Set X) (T : ℝ) (x : ℝ → X) : Set ℝ :=
  ⋃ (I : Set ℝ) (_ : isGoodInterval U T x I), I

/-- `goodIntervalUnion U T x` is open in `ℝ`. -/
lemma isOpen_goodIntervalUnion {X : Type*} {ι : Type*} (U : ι → Set X) (T : ℝ) (x : ℝ → X) :
    IsOpen (goodIntervalUnion U T x) := by
  refine isOpen_iUnion fun I ↦ isOpen_iUnion fun hI ↦ hI.1

/-- The negative ray `(-∞, 0)` is contained in `goodIntervalUnion U T x` whenever `x 0` is
covered. -/
lemma Iio_zero_subset_goodIntervalUnion {X : Type*} {ι : Type*} (U : ι → Set X) (T : ℝ)
    (x : ℝ → X) {α : ι} (hx0 : x 0 ∈ U α) :
    Set.Iio (0 : ℝ) ⊆ goodIntervalUnion U T x := by
  have hgood : isGoodInterval U T x (Set.Iio (0 : ℝ)) := by
    refine ⟨isOpen_Iio, Set.ordConnected_Iio, α, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rwa [extendCadlag_of_lt_zero T x ht]
  exact Set.subset_iUnion₂_of_subset (Set.Iio 0) hgood Set.Subset.rfl

/-- The positive ray `(T, +∞)` is contained in `goodIntervalUnion U T x` whenever `0 ≤ T` and
`x T` is covered. -/
lemma Ioi_subset_goodIntervalUnion {X : Type*} {ι : Type*} (U : ι → Set X) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ → X) {α : ι} (hxT : x T ∈ U α) :
    Set.Ioi T ⊆ goodIntervalUnion U T x := by
  have hgood : isGoodInterval U T x (Set.Ioi T) := by
    refine ⟨isOpen_Ioi, Set.ordConnected_Ioi, α, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rwa [extendCadlag_of_gt x hT ht]
  exact Set.subset_iUnion₂_of_subset (Set.Ioi T) hgood Set.Subset.rfl

/-- The exceptional set `B = [0, T] \ S` of points in `[0, T]` not belonging to any good open
interval. -/
@[nolint defsWithUnderscore]
def cadlagBadSet {X : Type*} {ι : Type*} (U : ι → Set X) (T : ℝ) (x : ℝ → X) : Set ℝ :=
  Set.Icc (0 : ℝ) T \ goodIntervalUnion U T x

/-- Lemma 5.3: for a càdlàg function `x` in a Hausdorff space `X` and an open cover `U`
of `extendedCadlagValues T x`, the exceptional set `B = [0, T] \ S` is finite. -/
theorem finite_cadlagBadSet {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {T : ℝ} {x : ℝ → X} (hx : IsCadlagOn T x)
    {ι : Type*} (U : ι → Set X) (hU : ∀ α, IsOpen (U α))
    (hcov : extendedCadlagValues T x ⊆ ⋃ α, U α) :
    (cadlagBadSet U T x).Finite := by
  by_contra hinf
  let emb := Set.Infinite.natEmbedding (cadlagBadSet U T x) hinf
  let t : ℕ → ℝ := fun n ↦ (emb n).1
  have ht_mem : ∀ n : ℕ, t n ∈ cadlagBadSet U T x := fun n ↦ (emb n).2
  have ht_inj : Function.Injective t := Subtype.val_injective.comp emb.injective
  have ht_Icc : ∀ n : ℕ, t n ∈ Set.Icc (0 : ℝ) T := fun n ↦ (ht_mem n).1
  rcases isCompact_Icc.tendsto_subseq ht_Icc with ⟨t₀, ht₀, φ, hφ_mono, hφ_lim⟩
  have hsub_inj : Function.Injective (t ∘ φ) := ht_inj.comp hφ_mono.injective
  have hne_ev : ∀ᶠ k : ℕ in atTop, t (φ k) ≠ t₀ := by
    by_cases hex : ∃ k₀ : ℕ, t (φ k₀) = t₀
    · rcases hex with ⟨k₀, hk₀⟩
      filter_upwards [eventually_gt_atTop k₀] with k hk hcontra
      exact Nat.ne_of_gt hk (hsub_inj (hcontra.trans hk₀.symm))
    · push Not at hex
      exact Eventually.of_forall hex
  by_cases hright : ∃ᶠ k : ℕ in atTop, t₀ < t (φ k)
  · rcases extraction_of_frequently_atTop hright with ⟨ψ, hψ_mono, hψ_gt⟩
    have ht₀_lt_T : t₀ < T := lt_of_lt_of_le (hψ_gt 0) (ht_Icc (φ (ψ 0))).2
    have hxt₀_mem : x t₀ ∈ extendedCadlagValues T x := by
      rw [extendedCadlagValues_def, cadlagValues_def]
      exact Or.inl ⟨t₀, ht₀, rfl⟩
    have hxt₀_cov : x t₀ ∈ ⋃ α, U α := hcov hxt₀_mem
    rcases Set.mem_iUnion.mp hxt₀_cov with ⟨α, hxα⟩
    rcases exists_Ioo_right_of_isCadlagOn hx ⟨ht₀.1, ht₀_lt_T⟩ (hU α) hxα with ⟨ε, hε, hIoo⟩
    let ε' : ℝ := min ε (T - t₀)
    have hε' : 0 < ε' := lt_min hε (sub_pos.mpr ht₀_lt_T)
    have hgood : isGoodInterval U T x (Set.Ioo t₀ (t₀ + ε')) := by
      refine ⟨isOpen_Ioo, Set.ordConnected_Ioo, α, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := by
        refine ⟨ht₀.1.trans hs.1.le, ?_⟩
        dsimp only [ε'] at hs
        linarith [hs.2, min_le_right ε (T - t₀)]
      rw [extendCadlag_of_mem_Icc x hs_Icc]
      exact hIoo s ⟨hs.1, lt_of_lt_of_le hs.2 (add_le_add_right (min_le_left _ _) t₀)⟩
    have hlim_sub : Tendsto (t ∘ φ ∘ ψ) atTop (𝓝 t₀) := hφ_lim.comp hψ_mono.tendsto_atTop
    rcases Filter.eventually_atTop.mp (hlim_sub (Iio_mem_nhds (lt_add_of_pos_right t₀ hε'))) with
      ⟨N, hN⟩
    have hmem_Ioo : t (φ (ψ N)) ∈ Set.Ioo t₀ (t₀ + ε') := ⟨hψ_gt N, hN N le_rfl⟩
    have hmem_S : t (φ (ψ N)) ∈ goodIntervalUnion U T x :=
      Set.mem_iUnion₂.mpr ⟨Set.Ioo t₀ (t₀ + ε'), hgood, hmem_Ioo⟩
    exact (ht_mem (φ (ψ N))).2 hmem_S
  · have hleft : ∃ᶠ k : ℕ in atTop, t (φ k) < t₀ := by
      rw [Filter.not_frequently] at hright
      exact ((hright.and hne_ev).mono fun k ⟨hnot_gt, hne⟩ ↦
        lt_of_le_of_ne (not_lt.mp hnot_gt) hne).frequently
    rcases extraction_of_frequently_atTop hleft with ⟨ψ, hψ_mono, hψ_lt⟩
    have ht₀_pos : 0 < t₀ := lt_of_le_of_lt (ht_Icc (φ (ψ 0))).1 (hψ_lt 0)
    have hxl_mem : leftLimitVal x t₀ ∈ extendedCadlagValues T x := by
      rw [extendedCadlagValues_def]
      exact Or.inr ⟨t₀, ⟨ht₀_pos, ht₀.2⟩, rfl⟩
    have hxl_cov : leftLimitVal x t₀ ∈ ⋃ α, U α := hcov hxl_mem
    rcases Set.mem_iUnion.mp hxl_cov with ⟨β, hxβ⟩
    rcases exists_Ioo_left_of_isCadlagOn hx ⟨ht₀_pos, ht₀.2⟩ (hU β) hxβ with ⟨δ, hδ, hIoo⟩
    let δ' : ℝ := min δ t₀
    have hδ' : 0 < δ' := lt_min hδ ht₀_pos
    have hgood : isGoodInterval U T x (Set.Ioo (t₀ - δ') t₀) := by
      refine ⟨isOpen_Ioo, Set.ordConnected_Ioo, β, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := by
        refine ⟨?_, hs.2.le.trans ht₀.2⟩
        dsimp only [δ'] at hs
        linarith [hs.1, min_le_right δ t₀]
      rw [extendCadlag_of_mem_Icc x hs_Icc]
      exact hIoo s ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) t₀) hs.1, hs.2⟩
    have hlim_sub : Tendsto (t ∘ φ ∘ ψ) atTop (𝓝 t₀) := hφ_lim.comp hψ_mono.tendsto_atTop
    rcases Filter.eventually_atTop.mp (hlim_sub (Ioi_mem_nhds (sub_lt_self t₀ hδ'))) with
      ⟨N, hN⟩
    have hmem_Ioo : t (φ (ψ N)) ∈ Set.Ioo (t₀ - δ') t₀ := ⟨hN N le_rfl, hψ_lt N⟩
    have hmem_S : t (φ (ψ N)) ∈ goodIntervalUnion U T x :=
      Set.mem_iUnion₂.mpr ⟨Set.Ioo (t₀ - δ') t₀, hgood, hmem_Ioo⟩
    exact (ht_mem (φ (ψ N))).2 hmem_S

end GoodIntervalsAndLemma1

section TheoremReversiblyCadlag

/-- Covering of `cadlagValues T x` by finitely many members of an open cover of
`extendedCadlagValues T x` (lines 631–651 of the paper). -/
theorem exists_finset_cover_cadlagValues {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (hx : IsCadlagOn T x)
    {ι : Type*} (U : ι → Set X) (hU : ∀ α, IsOpen (U α))
    (hcov : extendedCadlagValues T x ⊆ ⋃ α, U α) :
    ∃ s : Finset ι, cadlagValues T x ⊆ ⋃ α ∈ s, U α := by
  classical
  have hB_fin : (cadlagBadSet U T x).Finite := finite_cadlagBadSet hx U hU hcov
  let B : Finset ℝ := hB_fin.toFinset
  have hright_ex : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      ∃ (α : ι) (ε : ℝ), 0 < ε ∧ x t ∈ U α ∧
        ∀ s ∈ Set.Icc (0 : ℝ) T, s ∈ Set.Ioo t (t + ε) → x s ∈ U α := by
    intro t ht
    have hxt_mem : x t ∈ extendedCadlagValues T x := by
      rw [extendedCadlagValues_def, cadlagValues_def]
      exact Or.inl ⟨t, ht, rfl⟩
    rcases Set.mem_iUnion.mp (hcov hxt_mem) with ⟨α, hxα⟩
    by_cases htT : t < T
    · rcases exists_Ioo_right_of_isCadlagOn hx ⟨ht.1, htT⟩ (hU α) hxα with ⟨ε, hε, hIoo⟩
      exact ⟨α, ε, hε, hxα, fun s _ hs ↦ hIoo s hs⟩
    · refine ⟨α, 1, zero_lt_one, hxα, fun s hs hIoo ↦ ?_⟩
      linarith [ht.2, hs.2, hIoo.1]
  have hleft_ex : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      ∃ (β : ι) (δ : ℝ), 0 < δ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) T, s ∈ Set.Ioo (t - δ) t → x s ∈ U β := by
    intro t ht
    by_cases ht0 : 0 < t
    · have hxl_mem : leftLimitVal x t ∈ extendedCadlagValues T x := by
        rw [extendedCadlagValues_def]
        exact Or.inr ⟨t, ⟨ht0, ht.2⟩, rfl⟩
      rcases Set.mem_iUnion.mp (hcov hxl_mem) with ⟨β, hxβ⟩
      rcases exists_Ioo_left_of_isCadlagOn hx ⟨ht0, ht.2⟩ (hU β) hxβ with ⟨δ, hδ, hIoo⟩
      exact ⟨β, δ, hδ, fun s _ hs ↦ hIoo s hs⟩
    · have hx0_mem : x 0 ∈ extendedCadlagValues T x := by
        rw [extendedCadlagValues_def, cadlagValues_def]
        exact Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩
      rcases Set.mem_iUnion.mp (hcov hx0_mem) with ⟨β, hxβ⟩
      refine ⟨β, 1, zero_lt_one, fun s hs hIoo ↦ ?_⟩
      linarith [ht.1, hs.1, hIoo.2]
  choose α ε hε_pos hxα hε_cov using fun t (ht : t ∈ B) ↦
    hright_ex t (hB_fin.mem_toFinset.mp ht).1
  choose β δ hδ_pos hδ_cov using fun t (ht : t ∈ B) ↦
    hleft_ex t (hB_fin.mem_toFinset.mp ht).1
  let W_B : Set ℝ := ⋃ (t : ℝ) (ht : t ∈ B), Set.Ioo (t - δ t ht) (t + ε t ht)
  have hWB_open : IsOpen W_B :=
    isOpen_iUnion fun t ↦ isOpen_iUnion fun ht ↦ isOpen_Ioo
  let B₁ : Set ℝ := Set.Icc (0 : ℝ) T \ W_B
  have hB₁_comp : IsCompact B₁ :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.sdiff hWB_open) Set.sdiff_subset
  have hB₁_sub : B₁ ⊆ ⋃ (p : {I : Set ℝ // isGoodInterval U T x I}), p.1 := by
    intro r hr
    by_contra hrS
    have hrS' : r ∉ goodIntervalUnion U T x := by
      intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨I, hI, hrI⟩
      exact hrS (Set.mem_iUnion.mpr ⟨⟨I, hI⟩, hrI⟩)
    have hrB : r ∈ B := hB_fin.mem_toFinset.mpr ⟨hr.1, hrS'⟩
    refine hr.2 (Set.mem_iUnion₂.mpr ⟨r, hrB, ?_⟩)
    exact ⟨sub_lt_self r (hδ_pos r hrB), lt_add_of_pos_right r (hε_pos r hrB)⟩
  rcases hB₁_comp.elim_finite_subcover (fun p : {I : Set ℝ // isGoodInterval U T x I} ↦ p.1)
    (fun p ↦ p.2.1) hB₁_sub with ⟨𝒢, h𝒢_cov⟩
  choose γ hγ_cov using fun p : {I : Set ℝ // isGoodInterval U T x I} ↦ p.2.2.2
  let s_right : Finset ι := B.attach.image fun p ↦ α p.1 p.2
  let s_left : Finset ι := B.attach.image fun p ↦ β p.1 p.2
  let s_good : Finset ι := 𝒢.image fun p ↦ γ p
  refine ⟨s_right ∪ s_left ∪ s_good, ?_⟩
  rw [cadlagValues_def]
  rintro _ ⟨r, hr, rfl⟩
  by_cases hrWB : r ∈ W_B
  · rcases Set.mem_iUnion₂.mp hrWB with ⟨t, htB, hr_Ioo⟩
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · refine Set.mem_iUnion₂.mpr ⟨β t htB, ?_, hδ_cov t htB r hr ⟨hr_Ioo.1, hlt⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨t, htB⟩, Finset.mem_attach _ _, rfl⟩))
    · refine Set.mem_iUnion₂.mpr ⟨α r htB, ?_, hxα r htB⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨r, htB⟩, Finset.mem_attach _ _, rfl⟩))
    · refine Set.mem_iUnion₂.mpr ⟨α t htB, ?_, hε_cov t htB r hr ⟨hgt, hr_Ioo.2⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨t, htB⟩, Finset.mem_attach _ _, rfl⟩))
  · have hrB₁ : r ∈ B₁ := ⟨hr, hrWB⟩
    rcases Set.mem_iUnion₂.mp (h𝒢_cov hrB₁) with ⟨p, hp𝒢, hrp⟩
    have hxr_mem : x r ∈ U (γ p) := by
      have hext : extendCadlag T x r ∈ extendCadlag T x '' p.1 := ⟨r, hrp, rfl⟩
      rw [extendCadlag_of_mem_Icc x hr] at hext
      exact hγ_cov p hext
    refine Set.mem_iUnion₂.mpr ⟨γ p, ?_, hxr_mem⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp𝒢, rfl⟩)

private lemma tendsto_leftLimitFun_nhdsGT_eq_self {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {T : ℝ} {x : ℝ → X} (hx : IsCadlagOn T x) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) T)
    {r : X} (hr : Tendsto (leftLimitFun x) (𝓝[>] t) (𝓝 r)) :
    r = x t := by
  by_contra hne
  rcases t2_separation hne with ⟨U, V, hU, hV, hrU, hxtV, hdisj⟩
  have hmemU : ∀ᶠ s in 𝓝[>] t, leftLimitFun x s ∈ U := hr (hU.mem_nhds hrU)
  rcases (nhdsGT_basis t).eventually_iff.mp hmemU with ⟨b₁, htb₁, hb₁⟩
  rcases exists_Ioo_right_of_isCadlagOn hx ht hV hxtV with ⟨δ₂, hδ₂, hb₂⟩
  let d : ℝ := min (min (b₁ - t) δ₂) (T - t) / 2
  have hd_pos : 0 < d := half_pos (lt_min (lt_min (sub_pos.mpr htb₁) hδ₂) (sub_pos.mpr ht.2))
  let s : ℝ := t + d
  have hs_gt : t < s := lt_add_of_pos_right t hd_pos
  have hs_pos : 0 < s := lt_of_le_of_lt ht.1 hs_gt
  have hs_lt_b₁ : s < b₁ := by
    have hd1 : d < b₁ - t := by
      dsimp only [d]
      linarith [min_le_left (min (b₁ - t) δ₂) (T - t), min_le_left (b₁ - t) δ₂]
    linarith
  have hs_lt_δ₂ : s < t + δ₂ := by
    have hd2 : d < δ₂ := by
      dsimp only [d]
      linarith [min_le_left (min (b₁ - t) δ₂) (T - t), min_le_right (b₁ - t) δ₂]
    linarith
  have hs_le_T : s ≤ T := by
    have hd3 : d ≤ T - t := by
      dsimp only [d]
      linarith [min_le_right (min (b₁ - t) δ₂) (T - t), sub_pos.mpr ht.2]
    linarith
  have hysU : leftLimitVal x s ∈ U := by
    rw [← leftLimitFun_of_pos x hs_pos]
    exact hb₁ ⟨hs_gt, hs_lt_b₁⟩
  rcases exists_Ioo_left_of_isCadlagOn hx ⟨hs_pos, hs_le_T⟩ hU hysU with ⟨η, hη, hIoo_U⟩
  let a : ℝ := max t (s - η)
  have ha_lt_s : a < s := max_lt hs_gt (sub_lt_self s hη)
  obtain ⟨u, hau, hus⟩ := exists_between ha_lt_s
  have hu_gt_t : t < u := lt_of_le_of_lt (le_max_left t (s - η)) hau
  have hu_gt_sη : s - η < u := lt_of_le_of_lt (le_max_right t (s - η)) hau
  have huU : x u ∈ U := hIoo_U u ⟨hu_gt_sη, hus⟩
  have huV : x u ∈ V := hb₂ u ⟨hu_gt_t, lt_trans hus hs_lt_δ₂⟩
  exact Set.disjoint_left.mp hdisj huU huV

/-- Dual finite subcover for `cadlagValues T (leftLimitFun x)` when `x` is reversibly càdlàg
(lines 652–656 of the paper). -/
theorem exists_finset_cover_cagladValues {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (hrev : IsReversiblyCadlagOn T x)
    {ι : Type*} (U : ι → Set X) (hU : ∀ α, IsOpen (U α))
    (hcov : extendedCadlagValues T x ⊆ ⋃ α, U α) :
    ∃ s : Finset ι, cadlagValues T (leftLimitFun x) ⊆ ⋃ α ∈ s, U α := by
  let z : ℝ → X := fun r ↦ leftLimitFun x (T - r)
  have hz_cad : IsCadlagOn T z := hrev.2.isCadlagOn_rev
  have hz_ext_sub : extendedCadlagValues T z ⊆ extendedCadlagValues T x := by
    rw [extendedCadlagValues_def, extendedCadlagValues_def, cadlagValues_def, cadlagValues_def]
    rintro v (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · have hTr : T - r ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr hr.2, sub_le_self T hr.1⟩
      by_cases hTr0 : T - r = 0
      · dsimp only [z]
        rw [hTr0, leftLimitFun_of_nonpos x le_rfl]
        exact Or.inl ⟨0, ⟨le_rfl, hT⟩, rfl⟩
      · have hTr_pos : 0 < T - r := lt_of_le_of_ne hTr.1 (Ne.symm hTr0)
        dsimp only [z]
        rw [leftLimitFun_of_pos x hTr_pos]
        exact Or.inr ⟨T - r, ⟨hTr_pos, hTr.2⟩, rfl⟩
    · have hTr : T - r ∈ Set.Ico (0 : ℝ) T := ⟨sub_nonneg.mpr hr.2, sub_lt_self T hr.1⟩
      rcases hrev.2.2 (T - r) hTr with ⟨w, hw⟩
      have hw_z : Tendsto z (𝓝[<] r) (𝓝 w) := hw.comp tendsto_sub_nhdsLT
      have hlim_z : leftLimitVal z r = w := by
        rw [leftLimitVal_def]
        exact hw_z.limUnder_eq
      have hw_eq : w = x (T - r) := tendsto_leftLimitFun_nhdsGT_eq_self hrev.1 hTr hw
      rw [hlim_z, hw_eq]
      exact Or.inl ⟨T - r, ⟨hTr.1, hTr.2.le⟩, rfl⟩
  rcases exists_finset_cover_cadlagValues hT hz_cad U hU (hz_ext_sub.trans hcov) with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rw [cadlagValues_def]
  rintro _ ⟨t, ht, rfl⟩
  have hTt : T - t ∈ Set.Icc (0 : ℝ) T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hmem_z : z (T - t) ∈ cadlagValues T z := by
    rw [cadlagValues_def]
    exact ⟨T - t, hTt, rfl⟩
  have hzt : z (T - t) = leftLimitFun x t := by
    dsimp only [z]
    rw [sub_sub_cancel]
  rw [← hzt]
  exact hs hmem_z

/-- Theorem 5.2: if `x` is reversibly càdlàg on `[0, T]` with values in a Hausdorff
space `X`, then `extendedCadlagValues T x` (`K_x`) is compact. -/
theorem isCompact_extendedCadlagValues_of_isReversiblyCadlagOn {X : Type*} [TopologicalSpace X]
    [T2Space X] [Nonempty X] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X}
    (hrev : IsReversiblyCadlagOn T x) :
    IsCompact (extendedCadlagValues T x) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  rcases exists_finset_cover_cadlagValues hT hrev.1 U hU hcov with ⟨s₁, hs₁⟩
  rcases exists_finset_cover_cagladValues hT hrev U hU hcov with ⟨s₂, hs₂⟩
  refine ⟨s₁ ∪ s₂, ?_⟩
  rw [extendedCadlagValues_def]
  rintro v (hv | ⟨t, ht, rfl⟩)
  · have hv₁ := hs₁ hv
    rcases Set.mem_iUnion₂.mp hv₁ with ⟨α, hα, hvα⟩
    exact Set.mem_iUnion₂.mpr ⟨α, Finset.mem_union_left _ hα, hvα⟩
  · have hmem_y : leftLimitVal x t ∈ cadlagValues T (leftLimitFun x) := by
      rw [cadlagValues_def]
      refine ⟨t, ⟨ht.1.le, ht.2⟩, leftLimitFun_of_pos x ht.1⟩
    have hv₂ := hs₂ hmem_y
    rcases Set.mem_iUnion₂.mp hv₂ with ⟨α, hα, hvα⟩
    exact Set.mem_iUnion₂.mpr ⟨α, Finset.mem_union_right _ hα, hvα⟩

/-- Example 4.4 revisited: any trajectory in a Hausdorff space whose extended value
set `K_x` is not compact fails to be reversibly càdlàg. -/
theorem not_isReversiblyCadlagOn_of_not_isCompact_extendedCadlagValues {X : Type*}
    [TopologicalSpace X] [T2Space X] [Nonempty X] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X}
    (hnot : ¬ IsCompact (extendedCadlagValues T x)) :
    ¬ IsReversiblyCadlagOn T x :=
  fun hrev ↦ hnot (isCompact_extendedCadlagValues_of_isReversiblyCadlagOn hT hrev)

/-- Example 4.4 revisited (L658–660): Janson's càdlàg trajectory `jansonTrajectory`
into the Hausdorff space `SmirnovReal` is not reversibly càdlàg. -/
theorem not_isReversiblyCadlagOn_jansonTrajectory :
    ¬ @IsReversiblyCadlagOn SmirnovReal smirnovTopology inferInstance 1 jansonTrajectory :=
  @not_isReversiblyCadlagOn_of_not_isCompact_extendedCadlagValues SmirnovReal smirnovTopology
    t2Space_smirnovReal inferInstance 1 zero_le_one jansonTrajectory
    not_isCompact_extendedCadlagValues_jansonTrajectory

/-- Example 5.4 (`Cadlaguity_ArXiv.tex:658–660`, revisiting Example 4.4): the literal endpoint
trajectory `jansonLiteralTrajectory` (`x(1) = 1`) into `SmirnovReal` is also not reversibly
càdlàg. -/
theorem not_isReversiblyCadlagOn_jansonLiteralTrajectory :
    ¬ @IsReversiblyCadlagOn SmirnovReal smirnovTopology inferInstance 1
      jansonLiteralTrajectory :=
  @not_isReversiblyCadlagOn_of_not_isCompact_extendedCadlagValues SmirnovReal smirnovTopology
    t2Space_smirnovReal inferInstance 1 zero_le_one jansonLiteralTrajectory
    not_isCompact_extendedCadlagValues_jansonLiteralTrajectory

end TheoremReversiblyCadlag

section CompletelyRegularCorollary

private lemma isCagladOn_leftLimitFun_of_uniformSpace {X : Type*} [u : UniformSpace X]
    [T2Space X] [Nonempty X] {T : ℝ} {x : ℝ → X} (hx : IsCadlagOn T x) :
    IsCagladOn T (leftLimitFun x) := by
  have htendsto_iff : ∀ (F : Filter ℝ) (f : ℝ → X) (a : X),
      Tendsto f F (𝓝 a) ↔ ∀ U ∈ 𝓤 X, ∀ᶠ s in F, (a, f s) ∈ U := by
    intro F f a
    rw [nhds_eq_comap_uniformity, tendsto_comap_iff]
    rfl
  refine ⟨fun t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
  · rw [ContinuousWithinAt, leftLimitFun_of_pos x ht₀.1, htendsto_iff]
    intro U hU
    rcases comp_symm_mem_uniformity_sets hU with ⟨V, hV, hV_symm, hVV⟩
    have hx_t₀ : ∀ᶠ s' in 𝓝[<] t₀, (leftLimitVal x t₀, x s') ∈ V :=
      (htendsto_iff _ _ _).mp (tendsto_leftLimitVal_of_isCadlagOn hx ht₀) V hV
    rcases (nhdsLT_basis t₀).eventually_iff.mp hx_t₀ with ⟨a, hat₀, ha⟩
    let a' : ℝ := max 0 a
    have ha'_lt : a' < t₀ := max_lt ht₀.1 hat₀
    filter_upwards [Ioo_mem_nhdsLT ha'_lt] with s hs
    have hs_pos : 0 < s := lt_of_le_of_lt (le_max_left 0 a) hs.1
    rw [leftLimitFun_of_pos x hs_pos]
    have hx_s : ∀ᶠ s' in 𝓝[<] s, (leftLimitVal x s, x s') ∈ V :=
      (htendsto_iff _ _ _).mp (tendsto_leftLimitVal_of_isCadlagOn hx ⟨hs_pos, hs.2.le.trans ht₀.2⟩)
        V hV
    have h_ev : ∀ᶠ s' in 𝓝[<] s, s' ∈ Set.Ioo a' s ∧ (leftLimitVal x s, x s') ∈ V :=
      Filter.Eventually.and (Ioo_mem_nhdsLT hs.1) hx_s
    obtain ⟨s', hs'_Ioo, hs'_V⟩ := h_ev.exists
    have hs'_t₀ : (leftLimitVal x t₀, x s') ∈ V :=
      ha ⟨lt_of_le_of_lt (le_max_right 0 a) hs'_Ioo.1, lt_trans hs'_Ioo.2 hs.2⟩
    have hs'_symm : (x s', leftLimitVal x s) ∈ V := hV_symm.symm _ _ hs'_V
    exact hVV ⟨x s', hs'_t₀, hs'_symm⟩
  · refine ⟨x t₀, ?_⟩
    rw [htendsto_iff]
    intro U hU
    rcases comp_symm_mem_uniformity_sets hU with ⟨V, hV, hV_symm, hVV⟩
    have hx_t₀ : ∀ᶠ s' in 𝓝[>] t₀, (x t₀, x s') ∈ V :=
      (htendsto_iff _ _ _).mp (((isCadlagOn_def T x).mp hx).1 t₀ ht₀) V hV
    rcases (nhdsGT_basis t₀).eventually_iff.mp hx_t₀ with ⟨b, ht₀b, hb⟩
    let b' : ℝ := min T b
    have ht₀_lt_b' : t₀ < b' := lt_min ht₀.2 ht₀b
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt_b'] with s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ht₀.1 hs.1
    have hs_le_T : s ≤ T := le_trans hs.2.le (min_le_left T b)
    rw [leftLimitFun_of_pos x hs_pos]
    have hx_s : ∀ᶠ s' in 𝓝[<] s, (leftLimitVal x s, x s') ∈ V :=
      (htendsto_iff _ _ _).mp (tendsto_leftLimitVal_of_isCadlagOn hx ⟨hs_pos, hs_le_T⟩) V hV
    have h_ev : ∀ᶠ s' in 𝓝[<] s, s' ∈ Set.Ioo t₀ s ∧ (leftLimitVal x s, x s') ∈ V :=
      Filter.Eventually.and (Ioo_mem_nhdsLT hs.1) hx_s
    obtain ⟨s', hs'_Ioo, hs'_V⟩ := h_ev.exists
    have hs'_t₀ : (x t₀, x s') ∈ V :=
      hb ⟨hs'_Ioo.1, lt_of_lt_of_le (lt_trans hs'_Ioo.2 hs.2) (min_le_right T b)⟩
    have hs'_symm : (x s', leftLimitVal x s) ∈ V := hV_symm.symm _ _ hs'_V
    exact hVV ⟨x s', hs'_t₀, hs'_symm⟩

/-- Corollary (L662–677): every càdlàg function `x` on `[0, T]` with values in a completely regular
Hausdorff space `X` is reversibly càdlàg. -/
theorem isReversiblyCadlagOn_of_completelyRegularSpace {X : Type*} [tX : TopologicalSpace X]
    [T1Space X] [CompletelyRegularSpace X] [Nonempty X] {T : ℝ} {x : ℝ → X}
    (hx : IsCadlagOn T x) :
    IsReversiblyCadlagOn T x := by
  refine ⟨hx, ?_⟩
  have : RegularSpace X := inferInstance
  have ht2 : T2Space X := inferInstance
  rcases CompletelyRegularSpace.exists_uniformSpace (X := X) with ⟨u, hu⟩
  have h1 : @IsCadlagOn X u.toTopologicalSpace T x := by
    rwa [hu]
  have h2 : @IsCagladOn X u.toTopologicalSpace T (@leftLimitFun X u.toTopologicalSpace _ x) :=
    @isCagladOn_leftLimitFun_of_uniformSpace X u (hu ▸ ht2) _ T x h1
  rwa [hu] at h2

/-- Corollary (L662–677, second part): for every càdlàg function `x` on `[0, T]` with values in a
completely regular Hausdorff space `X`, the extended value set `extendedCadlagValues T x` (`K_x`)
is compact. -/
theorem isCompact_extendedCadlagValues_of_completelyRegularSpace {X : Type*} [TopologicalSpace X]
    [T1Space X] [CompletelyRegularSpace X] [Nonempty X] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X}
    (hx : IsCadlagOn T x) :
    IsCompact (extendedCadlagValues T x) := by
  have : RegularSpace X := inferInstance
  have : T2Space X := inferInstance
  exact isCompact_extendedCadlagValues_of_isReversiblyCadlagOn hT
    (isReversiblyCadlagOn_of_completelyRegularSpace hx)

end CompletelyRegularCorollary

end Papers.arxiv_2609_33841

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereSlice
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_14037.BiconvexSchur
public import Papers.arxiv_2610_14037.GnomonicChart

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Fenchel-Young Incidence Bounds

Formalization of the one-dimensional and multidimensional Fenchel-Young incidence bounds from
Section 3 (`\label{sec:fenchel}`, Proposition `\label{prop:one-dimensional}`, and Theorem
`\label{thm:fenchel-bound}`) of Samuel Korsky, "Sharp Antipode-Neighbor Bounds in Every
Dimension" (`arXiv:2610.14037`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.14037».isGridPoint`: predicate asserting that a point in
  `EuclideanSpace ℝ (Fin m)` lies in the scaled integer lattice `δℤ^m`.
* `Papers.«arxiv-2610.14037».restrictedConj` and `Papers.«arxiv-2610.14037».fenchelGap`:
  restricted Fenchel conjugate `f_Q^*(x) = sup_{p ∈ Q} (⟪p, x⟫ - f p)` and Fenchel-Young gap
  `f p + f_Q^*(x) - ⟪p, x⟫` on `EuclideanSpace ℝ (Fin m)`.
* `Papers.«arxiv-2610.14037».restrictedConjReal` and `Papers.«arxiv-2610.14037».fenchelGapReal`:
  scalar one-dimensional restricted Fenchel conjugate and Fenchel-Young gap, with nonnegativity,
  convexity, continuity, and the cross-difference identity `fenchelGapReal_cross_diff`.
* `Papers.«arxiv-2610.14037».one_dim_fenchel_bound_real` and
  `Papers.«arxiv-2610.14037».one_dim_fenchel_bound`: one-dimensional `L²` Fenchel-Young
  incidence estimate (Proposition `\label{prop:one-dimensional}`).
* `Papers.«arxiv-2610.14037».fenchel_bound_sq`, `Papers.«arxiv-2610.14037».fenchel_bound_norm`,
  and `Papers.«arxiv-2610.14037».fenchel_bound_norm_of_le`: multidimensional `L²` Fenchel-Young
  incidence bounds on `[-1, 1]^m` (Theorem `\label{thm:fenchel-bound}`).
* `Papers.«arxiv-2610.14037».fenchel_witness_dim_two`: concrete two-dimensional non-vacuity
  witness for `f(p) = ‖p‖ ^ 2 / 2` on `closedUnitCube 2`.

## Source correspondence

* `Antipodes_3.tex`, Section 3 (`\label{sec:fenchel}`):
  - `\label{eq:fenchel-gap}`: `fenchelGap`, `fenchelGap_nonneg`.
  - `\label{prop:one-dimensional}`: `one_dim_fenchel_bound_real`, `one_dim_fenchel_bound`.
  - `\label{eq:cross-difference}`: `fenchelGapReal_cross_diff`.
  - `\label{thm:fenchel-bound}`: `fenchel_bound_sq`, `fenchel_bound_norm`,
    `fenchel_bound_norm_of_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_14037

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Section 1: Scaled integer grids and restricted Fenchel conjugates -/

section GridAndConjugate

/-- Predicate asserting that `x ∈ EuclideanSpace ℝ (Fin m)` lies in the scaled integer lattice
`δℤ^m`. -/
def isGridPoint {m : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i : Fin m, ∃ k : ℤ, x i = (k : ℝ) * δ

/-- Definitional unfolding of `isGridPoint`. -/
theorem isGridPoint_def {m : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    isGridPoint δ x = (∀ i : Fin m, ∃ k : ℤ, x i = (k : ℝ) * δ) :=
  rfl

/-- Characterization of `isGridPoint`. -/
@[simp, grind =]
theorem isGridPoint_iff {m : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    isGridPoint δ x ↔ ∀ i : Fin m, ∃ k : ℤ, x i = (k : ℝ) * δ :=
  Iff.rfl

/-- Fenchel conjugate of `f : EuclideanSpace ℝ (Fin m) → ℝ` restricted to `Q`:
`f_Q^*(x) = sup_{p ∈ Q} (⟪p, x⟫ - f p)`. -/
noncomputable def restrictedConj {m : ℕ} (Q : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun p ↦ ⟪p, x⟫ - f p) '' Q)

/-- Definitional unfolding of `restrictedConj`. -/
theorem restrictedConj_def {m : ℕ} (Q : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    restrictedConj Q f x = sSup ((fun p ↦ ⟪p, x⟫ - f p) '' Q) :=
  rfl

private lemma bddAbove_restrictedConj_image {m : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hQc : IsCompact Q) (hf : ContinuousOn f Q)
    (x : EuclideanSpace ℝ (Fin m)) :
    BddAbove ((fun p ↦ ⟪p, x⟫ - f p) '' Q) := by
  have hcont : ContinuousOn (fun p ↦ ⟪p, x⟫ - f p) Q :=
    (continuous_id.inner continuous_const).continuousOn.sub hf
  exact (hQc.image_of_continuousOn hcont).bddAbove

/-- Lower bound on `restrictedConj Q f x` from any `p ∈ Q`. -/
theorem sub_le_restrictedConj {m : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hQc : IsCompact Q) (hf : ContinuousOn f Q)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ Q) (x : EuclideanSpace ℝ (Fin m)) :
    ⟪p, x⟫ - f p ≤ restrictedConj Q f x :=
  le_csSup (bddAbove_restrictedConj_image hQc hf x) ⟨p, hp, rfl⟩

/-- Upper-bound characterization of `restrictedConj Q f x` on a nonempty compact domain `Q`. -/
theorem restrictedConj_le_iff {m : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hQc : IsCompact Q) (hQne : Q.Nonempty)
    (hf : ContinuousOn f Q) (x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    restrictedConj Q f x ≤ r ↔ ∀ p ∈ Q, ⟪p, x⟫ - f p ≤ r := by
  constructor
  · intro hr p hp
    exact (sub_le_restrictedConj hQc hf hp x).trans hr
  · intro hr
    rw [restrictedConj_def]
    exact csSup_le (hQne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hr p hp)

/-- Fenchel-Young gap of `f` restricted to `Q`: `f p + restrictedConj Q f x - ⟪p, x⟫`. -/
noncomputable def fenchelGap {m : ℕ} (Q : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (p x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  f p + restrictedConj Q f x - ⟪p, x⟫

/-- Definitional unfolding of `fenchelGap`. -/
theorem fenchelGap_def {m : ℕ} (Q : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (p x : EuclideanSpace ℝ (Fin m)) :
    fenchelGap Q f p x = f p + restrictedConj Q f x - ⟪p, x⟫ :=
  rfl

/-- Nonnegativity of `fenchelGap Q f p x` for `p ∈ Q` when `Q` is compact and `f` is continuous
on `Q`. -/
theorem fenchelGap_nonneg {m : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hQc : IsCompact Q) (hf : ContinuousOn f Q)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ Q) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ fenchelGap Q f p x := by
  rw [fenchelGap_def]
  linarith [sub_le_restrictedConj hQc hf hp x]

/-- Convexity of `restrictedConj Q f` on `Set.univ` when `Q` is compact and `f` is continuous
on `Q`. -/
theorem convexOn_restrictedConj {m : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hQc : IsCompact Q) (hf : ContinuousOn f Q) :
    ConvexOn ℝ Set.univ (restrictedConj Q f) := by
  by_cases hQne : Q.Nonempty
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [restrictedConj_le_iff hQc hQne hf]
    intro p hp
    have hlin : ⟪p, a • x + b • y⟫ - f p =
        a * (⟪p, x⟫ - f p) + b * (⟪p, y⟫ - f p) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linear_combination (f p) * hab
    have hx := mul_le_mul_of_nonneg_left (sub_le_restrictedConj hQc hf hp x) ha
    have hy := mul_le_mul_of_nonneg_left (sub_le_restrictedConj hQc hf hp y) hb
    simpa only [smul_eq_mul] using hlin.le.trans (add_le_add hx hy)
  · rw [Set.not_nonempty_iff_eq_empty] at hQne
    have hzero : restrictedConj Q f = fun _ ↦ 0 := by
      ext x
      simp [restrictedConj_def, hQne]
    rw [hzero]
    exact convexOn_const 0 convex_univ

/-- Continuity of `restrictedConj Q f` on `EuclideanSpace ℝ (Fin m)` when `Q` is compact and
nonempty and `f` is continuous on `Q`. -/
theorem continuous_restrictedConj {m : ℕ} {Q : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hQc : IsCompact Q) (hQne : Q.Nonempty)
    (hf : ContinuousOn f Q) :
    Continuous (restrictedConj Q f) := by
  obtain ⟨R0, hR0⟩ := hQc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  set R : ℝ := max R0 0
  have hR_nn : 0 ≤ R := le_max_right R0 0
  have hbound : ∀ p ∈ Q, ‖p‖ ≤ R := fun p hp ↦ by
    have hmem : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R0 := hR0 hp
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R0 0)
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin m),
      restrictedConj Q f x ≤ restrictedConj Q f y + R * ‖x - y‖ := fun x y ↦ by
    rw [restrictedConj_le_iff hQc hQne hf]
    intro p hp
    have h1 : ⟪p, x⟫ - f p = (⟪p, y⟫ - f p) + ⟪p, x - y⟫ := by
      rw [inner_sub_right]
      ring
    have h2 : ⟪p, x - y⟫ ≤ R * ‖x - y‖ :=
      (real_inner_le_norm p (x - y)).trans
        (mul_le_mul_of_nonneg_right (hbound p hp) (norm_nonneg _))
    linarith [sub_le_restrictedConj hQc hf hp y]
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (R + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  have hxy : ‖x - y‖ = dist y x := by rw [dist_comm, dist_eq_norm]
  have hyx : ‖y - x‖ = dist y x := dist_eq_norm y x
  have hmul : R * dist y x < ε :=
    (mul_le_mul_of_nonneg_left hy.le hR_nn).trans_lt <|
      (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity))
  have hxy_le := hlip x y
  have hyx_le := hlip y x
  rw [hxy] at hxy_le
  rw [hyx] at hyx_le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end GridAndConjugate

/-! ### Section 2: Scalar one-dimensional Fenchel conjugate, gap, and cross-difference -/

section ScalarFenchel

/-- Scalar one-dimensional Fenchel conjugate of `f : ℝ → ℝ` restricted to `I : Set ℝ`. -/
noncomputable def restrictedConjReal (I : Set ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  sSup ((fun s ↦ s * a - f s) '' I)

/-- Definitional unfolding of `restrictedConjReal`. -/
theorem restrictedConjReal_def (I : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :
    restrictedConjReal I f a = sSup ((fun s ↦ s * a - f s) '' I) :=
  rfl

private lemma bddAbove_restrictedConjReal_image {I : Set ℝ} {f : ℝ → ℝ}
    (hIc : IsCompact I) (hf : ContinuousOn f I) (a : ℝ) :
    BddAbove ((fun s ↦ s * a - f s) '' I) := by
  have hcont : ContinuousOn (fun s ↦ s * a - f s) I :=
    (continuous_id.mul continuous_const).continuousOn.sub hf
  exact (hIc.image_of_continuousOn hcont).bddAbove

/-- Lower bound on `restrictedConjReal I f a` from any `s ∈ I`. -/
theorem sub_le_restrictedConjReal {I : Set ℝ} {f : ℝ → ℝ} (hIc : IsCompact I)
    (hf : ContinuousOn f I) {s : ℝ} (hs : s ∈ I) (a : ℝ) :
    s * a - f s ≤ restrictedConjReal I f a :=
  le_csSup (bddAbove_restrictedConjReal_image hIc hf a) ⟨s, hs, rfl⟩

/-- Upper-bound characterization of `restrictedConjReal I f a` on a nonempty compact set `I`. -/
theorem restrictedConjReal_le_iff {I : Set ℝ} {f : ℝ → ℝ} (hIc : IsCompact I)
    (hIne : I.Nonempty) (hf : ContinuousOn f I) (a r : ℝ) :
    restrictedConjReal I f a ≤ r ↔ ∀ s ∈ I, s * a - f s ≤ r := by
  constructor
  · intro hr s hs
    exact (sub_le_restrictedConjReal hIc hf hs a).trans hr
  · intro hr
    rw [restrictedConjReal_def]
    exact csSup_le (hIne.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hr s hs)

/-- Scalar one-dimensional Fenchel-Young gap of `f` restricted to `I`. -/
noncomputable def fenchelGapReal (I : Set ℝ) (f : ℝ → ℝ) (s a : ℝ) : ℝ :=
  f s + restrictedConjReal I f a - s * a

/-- Definitional unfolding of `fenchelGapReal`. -/
theorem fenchelGapReal_def (I : Set ℝ) (f : ℝ → ℝ) (s a : ℝ) :
    fenchelGapReal I f s a = f s + restrictedConjReal I f a - s * a :=
  rfl

/-- Nonnegativity of `fenchelGapReal I f s a` for `s ∈ I` when `I` is compact and `f` is
continuous on `I`. -/
theorem fenchelGapReal_nonneg {I : Set ℝ} {f : ℝ → ℝ} (hIc : IsCompact I)
    (hf : ContinuousOn f I) {s : ℝ} (hs : s ∈ I) (a : ℝ) :
    0 ≤ fenchelGapReal I f s a := by
  rw [fenchelGapReal_def]
  linarith [sub_le_restrictedConjReal hIc hf hs a]

/-- Convexity of `restrictedConjReal I f` on `Set.univ` when `I` is compact and `f` is continuous
on `I`. -/
theorem convexOn_restrictedConjReal {I : Set ℝ} {f : ℝ → ℝ} (hIc : IsCompact I)
    (hf : ContinuousOn f I) :
    ConvexOn ℝ Set.univ (restrictedConjReal I f) := by
  by_cases hIne : I.Nonempty
  · refine ⟨convex_univ, fun a₁ _ a₂ _ u v hu hv huv ↦ ?_⟩
    rw [restrictedConjReal_le_iff hIc hIne hf]
    intro s hs
    have hlin : s * (u • a₁ + v • a₂) - f s =
        u * (s * a₁ - f s) + v * (s * a₂ - f s) := by
      simp only [smul_eq_mul]
      linear_combination (f s) * huv
    have h1 := mul_le_mul_of_nonneg_left (sub_le_restrictedConjReal hIc hf hs a₁) hu
    have h2 := mul_le_mul_of_nonneg_left (sub_le_restrictedConjReal hIc hf hs a₂) hv
    simpa only [smul_eq_mul] using hlin.le.trans (add_le_add h1 h2)
  · rw [Set.not_nonempty_iff_eq_empty] at hIne
    have hzero : restrictedConjReal I f = fun _ ↦ 0 := by
      ext a
      simp [restrictedConjReal_def, hIne]
    rw [hzero]
    exact convexOn_const 0 convex_univ

/-- Continuity of `restrictedConjReal I f` when `I` is compact and nonempty and `f` is continuous
on `I`. -/
theorem continuous_restrictedConjReal {I : Set ℝ} {f : ℝ → ℝ} (hIc : IsCompact I)
    (hIne : I.Nonempty) (hf : ContinuousOn f I) :
    Continuous (restrictedConjReal I f) := by
  obtain ⟨R0, hR0⟩ := hIc.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R0 0
  have hR_nn : 0 ≤ R := le_max_right R0 0
  have hbound : ∀ s ∈ I, |s| ≤ R := fun s hs ↦ by
    have hmem : s ∈ Metric.closedBall (0 : ℝ) R0 := hR0 hs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R0 0)
  have hlip : ∀ a₁ a₂ : ℝ,
      restrictedConjReal I f a₁ ≤ restrictedConjReal I f a₂ + R * |a₁ - a₂| := fun a₁ a₂ ↦ by
    rw [restrictedConjReal_le_iff hIc hIne hf]
    intro s hs
    have h1 : s * a₁ - f s = (s * a₂ - f s) + s * (a₁ - a₂) := by ring
    have h2 : s * (a₁ - a₂) ≤ R * |a₁ - a₂| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound s hs) (abs_nonneg _)
    linarith [sub_le_restrictedConjReal hIc hf hs a₂]
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε / (R + 1), div_pos hε (by positivity), fun b hb ↦ ?_⟩
  have hdist : |b - a| = dist b a := (Real.dist_eq b a).symm
  have hdist' : |a - b| = dist b a := by rw [abs_sub_comm, Real.dist_eq]
  have hmul : R * dist b a < ε :=
    (mul_le_mul_of_nonneg_left hb.le hR_nn).trans_lt <|
      (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity))
  have hab := hlip a b
  have hba := hlip b a
  rw [hdist'] at hab
  rw [hdist] at hba
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Cross-difference identity eliminating `f`:
`(F(s, a₁) + F(t, a₂)) - F(s, a₂) - F(t, a₁) = (s - t)(a₂ - a₁)`. -/
theorem fenchelGapReal_cross_diff (I : Set ℝ) (f : ℝ → ℝ) (s t a₁ a₂ : ℝ) :
    (fenchelGapReal I f s a₁ + fenchelGapReal I f t a₂) -
        fenchelGapReal I f s a₂ - fenchelGapReal I f t a₁ =
      (s - t) * (a₂ - a₁) := by
  simp only [fenchelGapReal_def]
  ring

end ScalarFenchel

/-! ### Section 3: One-dimensional Fenchel-Young incidence estimate -/

section OneDimensional

private lemma fenchelGapReal_biconvex {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) f)
    (Λ : Finset ℝ) (η : ℝ) :
    IsBiconvexKernel (Set.Icc (-1 : ℝ) 1)
      (fun (s : ℝ) (a : ↥Λ) ↦ if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then 1 else 0) := by
  rw [isBiconvexKernel_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s _ a
    split_ifs <;> simp
  · intro a
    have hconv_left : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
        (fun s ↦ fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a) := by
      refine ⟨convex_Icc (-1 : ℝ) 1, fun s₁ hs₁ s₂ hs₂ u v hu hv huv ↦ ?_⟩
      simp only [fenchelGapReal_def, smul_eq_mul]
      have hfuv := hf_conv.2 hs₁ hs₂ hu hv huv
      simp only [smul_eq_mul] at hfuv
      have hrc : restrictedConjReal (Set.Icc (-1 : ℝ) 1) f a =
          u * restrictedConjReal (Set.Icc (-1 : ℝ) 1) f a +
            v * restrictedConjReal (Set.Icc (-1 : ℝ) 1) f a := by
        linear_combination -restrictedConjReal (Set.Icc (-1 : ℝ) 1) f a * huv
      nlinarith
    have hset : {s ∈ Set.Icc (-1 : ℝ) 1 |
        (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then (1 : ℝ) else 0) = 1} =
        {s ∈ Set.Icc (-1 : ℝ) 1 | fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η} := by
      ext s
      simp only [Set.mem_ofPred_eq]
      split_ifs with h <;> simp [h]
    rw [hset]
    exact (hconv_left.convex_le η).ordConnected
  · intro s _
    have hconv_right : ConvexOn ℝ Set.univ
        (fun a : ℝ ↦ fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a) := by
      have hrc_conv := convexOn_restrictedConjReal isCompact_Icc hf_cont
      refine ⟨convex_univ, fun a₁ _ a₂ _ u v hu hv huv ↦ ?_⟩
      simp only [fenchelGapReal_def, smul_eq_mul]
      have hrcuv := hrc_conv.2 (Set.mem_univ a₁) (Set.mem_univ a₂) hu hv huv
      simp only [smul_eq_mul] at hrcuv
      have hfs : f s = u * f s + v * f s := by linear_combination -(f s) * huv
      nlinarith
    rw [Set.ordConnected_iff]
    intro a₁ ha₁ a₂ ha₂ hle a ⟨ha₁a, haa₂⟩
    have get_le : ∀ b : ↥Λ, b ∈ {b : ↥Λ |
        (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s b ≤ η then (1 : ℝ) else 0) = 1} →
        fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s b ≤ η := fun b hb ↦ by
      simp only [Set.mem_ofPred_eq] at hb
      split_ifs at hb with h <;> first | exact h | norm_num at hb
    have ha₁_le := get_le a₁ ha₁
    have ha₂_le := get_le a₂ ha₂
    have ha_le : fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η := by
      rcases eq_or_lt_of_le (Subtype.coe_le_coe.mpr hle) with heq | hlt
      · have h_eq : (a : ℝ) = (a₁ : ℝ) := by
          linarith [Subtype.coe_le_coe.mpr ha₁a, Subtype.coe_le_coe.mpr haa₂]
        simpa [h_eq] using ha₁_le
      · set u : ℝ := ((a₂ : ℝ) - (a : ℝ)) / ((a₂ : ℝ) - (a₁ : ℝ))
        set v : ℝ := ((a : ℝ) - (a₁ : ℝ)) / ((a₂ : ℝ) - (a₁ : ℝ))
        have hden : 0 < (a₂ : ℝ) - (a₁ : ℝ) := sub_pos.mpr hlt
        have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr haa₂)) hden.le
        have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr ha₁a)) hden.le
        have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
        have hcomb : u • (a₁ : ℝ) + v • (a₂ : ℝ) = (a : ℝ) := by
          simp only [smul_eq_mul, u, v]; field_simp [hden.ne']; ring
        have hcv := hconv_right.2 (Set.mem_univ (a₁ : ℝ)) (Set.mem_univ (a₂ : ℝ)) hu hv huv
        rw [hcomb] at hcv
        simp only [smul_eq_mul] at hcv
        calc fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a
            ≤ u * fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a₁ +
                v * fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a₂ := hcv
          _ ≤ u * η + v * η := add_le_add (mul_le_mul_of_nonneg_left ha₁_le hu)
              (mul_le_mul_of_nonneg_left ha₂_le hv)
          _ = (u + v) * η := by ring
          _ = η := by rw [huv, one_mul]
    simp only [Set.mem_ofPred_eq]
    rw [ite_eq_left ha_le]

private lemma fenchelGapReal_rect_bound {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) (Λ : Finset ℝ)
    (hΛ : ∀ a ∈ Λ, ∃ k : ℤ, a = (k : ℝ) * δ)
    {η : ℝ} (hη : 0 ≤ η)
    (E : Set ℝ) (hEI : E ⊆ Set.Icc (-1 : ℝ) 1)
    (X : Finset ↥Λ)
    (hX : ∀ s ∈ E, ∀ a ∈ X,
      (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then (1 : ℝ) else 0) = 1) :
    volume.real E * (X.card : ℝ) ≤ 4 * (1 + η / δ) := by
  classical
  have hR_ge_two : 2 ≤ 4 * (1 + η / δ) := by
    have hdiv : 0 ≤ η / δ := div_nonneg hη hδ.le
    linarith
  by_cases hEne : E.Nonempty
  · rcases lt_trichotomy X.card 1 with hzero | hone | hge2
    · have hc0 : X.card = 0 := by omega
      rw [hc0, Nat.cast_zero, mul_zero]
      linarith
    · have hI_lt : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by simp [Real.volume_Icc]
      have hvol : volume.real E ≤ 2 := by
        have hm := measureReal_mono hEI hI_lt.ne
        rw [Real.volume_real_Icc_of_le (by norm_num)] at hm
        linarith
      rw [hone, Nat.cast_one, mul_one]
      exact hvol.trans hR_ge_two
    · have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      let aMin : ↥Λ := X.min' hXne
      let aMax : ↥Λ := X.max' hXne
      have haMin_mem : aMin ∈ X := Finset.min'_mem X hXne
      have haMax_mem : aMax ∈ X := Finset.max'_mem X hXne
      have ha_lt : (aMin : ℝ) < (aMax : ℝ) := by
        refine lt_of_le_of_ne
          (Subtype.coe_le_coe.mpr (Finset.min'_le X aMax haMax_mem)) fun heq ↦ ?_
        have h_eq : X.min' hXne = X.max' hXne := Subtype.ext heq
        have hle1 : X.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
          have hx1 := Finset.min'_le X x hx; have hx2 := Finset.le_max' X x hx
          have hy1 := Finset.min'_le X y hy; have hy2 := Finset.le_max' X y hy
          rw [← h_eq] at hx2 hy2
          exact le_antisymm (hx2.trans hy1) (hy2.trans hx1)
        omega
      let zfun : ↥Λ → ℤ := fun a ↦ Classical.choose (hΛ a.1 a.2)
      have hzfun_spec : ∀ a : ↥Λ, (a : ℝ) = (zfun a : ℝ) * δ :=
        fun a ↦ Classical.choose_spec (hΛ a.1 a.2)
      have hzfun_inj : Set.InjOn zfun (X : Set ↥Λ) := fun a _ b _ hab ↦
        Subtype.ext (by rw [hzfun_spec a, hzfun_spec b, hab])
      have hz_sub : X.image zfun ⊆ Finset.Icc (zfun aMin) (zfun aMax) := by
        intro z hz
        obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp hz
        have h1 : (zfun aMin : ℝ) * δ ≤ (zfun a : ℝ) * δ := by
          rw [← hzfun_spec aMin, ← hzfun_spec a]; exact Finset.min'_le X a haX
        have h2 : (zfun a : ℝ) * δ ≤ (zfun aMax : ℝ) * δ := by
          rw [← hzfun_spec a, ← hzfun_spec aMax]; exact Finset.le_max' X a haX
        exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp (le_of_mul_le_mul_right h1 hδ),
          Int.cast_le.mp (le_of_mul_le_mul_right h2 hδ)⟩
      have hz_le : zfun aMin ≤ zfun aMax := Int.cast_le.mp <| le_of_mul_le_mul_right
        (by rw [← hzfun_spec aMin, ← hzfun_spec aMax]; exact ha_lt.le) hδ
      have hcard_int : (X.card : ℤ) ≤ zfun aMax + 1 - zfun aMin := by
        calc (X.card : ℤ) = ((X.image zfun).card : ℤ) := by
              exact_mod_cast (Finset.card_image_of_injOn hzfun_inj).symm
          _ ≤ ((Finset.Icc (zfun aMin) (zfun aMax)).card : ℤ) :=
              Int.ofNat_le.mpr (Finset.card_le_card hz_sub)
          _ = zfun aMax + 1 - zfun aMin :=
              Int.card_Icc_of_le (a := zfun aMin) (b := zfun aMax) (by omega)
      have hgap_lb : ((X.card : ℝ) - 1) * δ ≤ (aMax : ℝ) - (aMin : ℝ) := by
        have hreal : (X.card : ℝ) - 1 ≤ (zfun aMax : ℝ) - (zfun aMin : ℝ) := by
          have : (X.card : ℝ) ≤ (zfun aMax : ℝ) + 1 - (zfun aMin : ℝ) := by exact_mod_cast hcard_int
          linarith
        calc ((X.card : ℝ) - 1) * δ
            ≤ ((zfun aMax : ℝ) - (zfun aMin : ℝ)) * δ := mul_le_mul_of_nonneg_right hreal hδ.le
          _ = (aMax : ℝ) - (aMin : ℝ) := by rw [sub_mul, ← hzfun_spec aMax, ← hzfun_spec aMin]
      have ha_diff_pos : 0 < (aMax : ℝ) - (aMin : ℝ) := sub_pos.mpr ha_lt
      have hk_sub_pos : 0 < (X.card : ℝ) - 1 := by
        have hk2 : (2 : ℝ) ≤ X.card := by exact_mod_cast hge2
        linarith
      have hE_bdd_above : BddAbove E := ⟨1, fun x hx ↦ (hEI hx).2⟩
      have hE_bdd_below : BddBelow E := ⟨-1, fun x hx ↦ (hEI hx).1⟩
      have hInf_le_Sup : sInf E ≤ sSup E := by
        obtain ⟨x₀, hx₀⟩ := hEne
        exact (csInf_le hE_bdd_below hx₀).trans (le_csSup hE_bdd_above hx₀)
      have hvol_E : volume.real E ≤ sSup E - sInf E := by
        have hIcc_lt : volume (Set.Icc (sInf E) (sSup E)) < ⊤ := by simp [Real.volume_Icc]
        have hsub : E ⊆ Set.Icc (sInf E) (sSup E) := fun x hx ↦
          ⟨csInf_le hE_bdd_below hx, le_csSup hE_bdd_above hx⟩
        have hm := measureReal_mono hsub hIcc_lt.ne
        rwa [Real.volume_real_Icc_of_le hInf_le_Sup] at hm
      have hpair_diff : ∀ s ∈ E, ∀ t ∈ E, s - t ≤ 2 * η / ((aMax : ℝ) - (aMin : ℝ)) := by
        intro s hs t ht
        have hsMin : fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s aMin ≤ η := by
          have h := hX s hs aMin haMin_mem
          split_ifs at h with hle <;> first | exact hle | norm_num at h
        have htMax : fenchelGapReal (Set.Icc (-1 : ℝ) 1) f t aMax ≤ η := by
          have h := hX t ht aMax haMax_mem
          split_ifs at h with hle <;> first | exact hle | norm_num at h
        have hsMax_nn := fenchelGapReal_nonneg isCompact_Icc hf_cont (hEI hs) aMax
        have htMin_nn := fenchelGapReal_nonneg isCompact_Icc hf_cont (hEI ht) aMin
        have hcross := fenchelGapReal_cross_diff (Set.Icc (-1 : ℝ) 1) f s t aMin aMax
        exact (le_div_iff₀ ha_diff_pos).mpr (by linarith)
      have hdiam_le : sSup E - sInf E ≤ 2 * η / ((aMax : ℝ) - (aMin : ℝ)) := by
        have h_sup : ∀ t ∈ E, sSup E - 2 * η / ((aMax : ℝ) - (aMin : ℝ)) ≤ t := fun t ht ↦ by
          have h1 : sSup E ≤ t + 2 * η / ((aMax : ℝ) - (aMin : ℝ)) :=
            csSup_le hEne fun s hs ↦ by linarith [hpair_diff s hs t ht]
          linarith
        linarith [le_csInf hEne h_sup]
      have hvol_le : volume.real E ≤ 2 * η / (((X.card : ℝ) - 1) * δ) :=
        hvol_E.trans (hdiam_le.trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hk_sub_pos hδ) hgap_lb))
      have hcard_ratio : (X.card : ℝ) / ((X.card : ℝ) - 1) ≤ 2 := by
        have hk2 : (2 : ℝ) ≤ X.card := by exact_mod_cast hge2
        exact (div_le_iff₀ hk_sub_pos).mpr (by linarith)
      calc volume.real E * (X.card : ℝ)
          ≤ (2 * η / (((X.card : ℝ) - 1) * δ)) * (X.card : ℝ) :=
            mul_le_mul_of_nonneg_right hvol_le (Nat.cast_nonneg _)
        _ = ((X.card : ℝ) / ((X.card : ℝ) - 1)) * (2 * (η / δ)) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ 2 * (2 * (η / δ)) := mul_le_mul_of_nonneg_right hcard_ratio (by positivity)
        _ ≤ 4 * (1 + η / δ) := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hEne
    rw [hEne, measureReal_empty, zero_mul]
    linarith

/-- **Scalar 1D Fenchel-Young bound**: on `[-1, 1]` for a continuous convex function `f` and a
finite subset `Λ ⊂ δℤ`,
`∫ s in [-1, 1], (∑ a ∈ Λ, c a * 1_{F_f(s, a) ≤ η})^2 ≤ 64 (1 + η / δ) ∑ a ∈ Λ, (c a)^2`. -/
theorem one_dim_fenchel_bound_real {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) f)
    {δ : ℝ} (hδ : 0 < δ) (Λ : Finset ℝ)
    (hΛ : ∀ a ∈ Λ, ∃ k : ℤ, a = (k : ℝ) * δ)
    {η : ℝ} (hη : 0 ≤ η) (c : ℝ → ℝ) :
    ∫ s in Set.Icc (-1 : ℝ) 1,
        (∑ a ∈ Λ, c a *
          (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then 1 else 0)) ^ 2 ≤
      64 * (1 + η / δ) * ∑ a ∈ Λ, (c a) ^ 2 := by
  let K : ℝ → ↥Λ → ℝ := fun s a ↦
    if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then 1 else 0
  have hK : IsBiconvexKernel (Set.Icc (-1 : ℝ) 1) K := fenchelGapReal_biconvex hf_cont hf_conv Λ η
  have hR : 0 < 4 * (1 + η / δ) := by
    have : 0 ≤ η / δ := div_nonneg hη hδ.le
    linarith
  have hschur := biconvex_schur_sq_le isCompact_Icc Set.ordConnected_Icc hK hR
    (fun E _ ↦ fenchelGapReal_rect_bound hf_cont hδ Λ hΛ hη E) (fun a : ↥Λ ↦ c a)
  have hsum_lhs : ∀ s : ℝ, biconvexOp K (fun a : ↥Λ ↦ c a) s =
      ∑ a ∈ Λ, c a * (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then 1 else 0) := by
    intro s
    rw [biconvexOp_apply]
    exact Finset.sum_coe_sort Λ
      (fun a ↦ c a * (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f s a ≤ η then 1 else 0))
  have hsum_rhs : (∑ a : ↥Λ, c a ^ 2) = ∑ a ∈ Λ, c a ^ 2 :=
    Finset.sum_coe_sort Λ (fun a ↦ c a ^ 2)
  simp_rw [hsum_lhs] at hschur
  rw [hsum_rhs] at hschur
  linarith

private noncomputable def euclidOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun s := WithLp.toLp 2 (fun _ : Fin 1 ↦ s)
  invFun p := p 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i; rfl
  norm_map' s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp

private lemma euclidOneEquiv_apply (s : ℝ) (i : Fin 1) : euclidOneEquiv s i = s := rfl

private lemma euclidOneEquiv_preimage_cube :
    euclidOneEquiv ⁻¹' closedUnitCube 1 = Set.Icc (-1 : ℝ) 1 := by
  ext s
  simp only [Set.mem_preimage, mem_closedUnitCube]
  constructor
  · intro hs
    exact hs 0
  · intro hs i
    exact hs

private lemma inner_euclidOneEquiv (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪euclidOneEquiv s, x⟫ = s * x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, euclidOneEquiv_apply]
  change x 0 * s = s * x 0
  ring

private lemma restrictedConj_one_eq (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    restrictedConj (closedUnitCube 1) f x =
      restrictedConjReal (Set.Icc (-1 : ℝ) 1) (fun s ↦ f (euclidOneEquiv s)) (x 0) := by
  rw [restrictedConj_def, restrictedConjReal_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p 0, hp 0, ?_⟩
    have hp_eq : euclidOneEquiv (p 0) = p := euclidOneEquiv.right_inv p
    calc p 0 * x 0 - f (euclidOneEquiv (p 0))
        = ⟪euclidOneEquiv (p 0), x⟫ - f p := by rw [inner_euclidOneEquiv, hp_eq]
      _ = ⟪p, x⟫ - f p := by rw [hp_eq]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨euclidOneEquiv s, fun _ ↦ hs, ?_⟩
    rw [inner_euclidOneEquiv]

private lemma fenchelGap_one_eq (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fenchelGap (closedUnitCube 1) f (euclidOneEquiv s) x =
      fenchelGapReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (euclidOneEquiv t)) s (x 0) := by
  rw [fenchelGap_def, fenchelGapReal_def, inner_euclidOneEquiv, restrictedConj_one_eq]

/-- **One-dimensional `L²` Fenchel-Young incidence bound (`EuclideanSpace ℝ (Fin 1)` form)** on
`closedUnitCube 1`. -/
theorem one_dim_fenchel_bound {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube 1))
    (hf_conv : ConvexOn ℝ (closedUnitCube 1) f)
    {δ : ℝ} (hδ : 0 < δ)
    (Λ : Finset (EuclideanSpace ℝ (Fin 1)))
    (hΛ : ∀ x ∈ Λ, isGridPoint δ x)
    {η : ℝ} (hη : 0 ≤ η) (c : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ p in closedUnitCube 1,
        (∑ x ∈ Λ, c x *
          (if fenchelGap (closedUnitCube 1) f p x ≤ η then 1 else 0)) ^ 2 ≤
      64 * (1 + η / δ) * ∑ x ∈ Λ, (c x) ^ 2 := by
  let f₁ : ℝ → ℝ := fun s ↦ f (euclidOneEquiv s)
  have hf₁_cont : ContinuousOn f₁ (Set.Icc (-1 : ℝ) 1) := by
    refine hf_cont.comp euclidOneEquiv.continuous.continuousOn ?_
    intro s hs _
    exact hs
  have hf₁_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) f₁ := by
    refine ⟨convex_Icc (-1 : ℝ) 1, fun s₁ hs₁ s₂ hs₂ u v hu hv huv ↦ ?_⟩
    have hp₁ : euclidOneEquiv s₁ ∈ closedUnitCube 1 := fun _ ↦ hs₁
    have hp₂ : euclidOneEquiv s₂ ∈ closedUnitCube 1 := fun _ ↦ hs₂
    have hcomb : euclidOneEquiv (u * s₁ + v * s₂) =
        u • euclidOneEquiv s₁ + v • euclidOneEquiv s₂ := by
      ext i
      simp [euclidOneEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [f₁]
    rw [hcomb]
    exact hf_conv.2 hp₁ hp₂ hu hv huv
  let Λ₁ : Finset ℝ := Λ.image (fun x ↦ x 0)
  have hΛ₁ : ∀ a ∈ Λ₁, ∃ k : ℤ, a = (k : ℝ) * δ := fun a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact hΛ x hx 0
  let c₁ : ℝ → ℝ := fun a ↦ c (euclidOneEquiv a)
  have hinj : Set.InjOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (Λ : Set _) :=
    fun x _ y _ hxy ↦ euclidOneEquiv.symm.injective hxy
  have hsum_sq : ∑ a ∈ Λ₁, c₁ a ^ 2 = ∑ x ∈ Λ, c x ^ 2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : euclidOneEquiv (x 0) = x := euclidOneEquiv.right_inv x
    simp [c₁, hx]
  have hsum_val : ∀ s : ℝ,
      (∑ x ∈ Λ, c x *
        (if fenchelGap (closedUnitCube 1) f (euclidOneEquiv s) x ≤ η then 1 else 0)) =
      (∑ a ∈ Λ₁, c₁ a *
        (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f₁ s a ≤ η then 1 else 0)) := by
    intro s
    symm
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : euclidOneEquiv (x 0) = x := euclidOneEquiv.right_inv x
    rw [fenchelGap_one_eq]
    simp [c₁, hx, f₁]
  have hmp : MeasurePreserving euclidOneEquiv volume volume := euclidOneEquiv.measurePreserving
  have hemb : MeasurableEmbedding euclidOneEquiv :=
    euclidOneEquiv.toHomeomorph.measurableEmbedding
  have hint_eq :
      ∫ p in closedUnitCube 1,
          (∑ x ∈ Λ, c x *
            (if fenchelGap (closedUnitCube 1) f p x ≤ η then 1 else 0)) ^ 2 =
        ∫ s in Set.Icc (-1 : ℝ) 1,
          (∑ a ∈ Λ₁, c₁ a *
            (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) f₁ s a ≤ η then 1 else 0)) ^ 2 := by
    rw [← hmp.setIntegral_preimage_emb hemb _ (closedUnitCube 1), euclidOneEquiv_preimage_cube]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [hsum_val s]
  rw [hint_eq, ← hsum_sq]
  exact one_dim_fenchel_bound_real hf₁_cont hf₁_conv hδ Λ₁ hΛ₁ hη c₁

end OneDimensional

/-! ### Section 4: Multidimensional Fenchel-Young incidence bound -/

section Multidimensional

private noncomputable def pairVec (n : ℕ) (q : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (MeasureTheory.euclideanSpaceSuccEquiv n).symm (WithLp.toLp 2 (q, s))

private lemma pairVec_add_smul (n : ℕ) (q₀ q₁ : EuclideanSpace ℝ (Fin n)) (s₀ s₁ u v : ℝ) :
    pairVec n (u • q₀ + v • q₁) (u * s₀ + v * s₁) =
      u • pairVec n q₀ s₀ + v • pairVec n q₁ s₁ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [pairVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [pairVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma pairVec_dist (n : ℕ) (q₁ q₂ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    dist (pairVec n q₁ s) (pairVec n q₂ s) = dist q₁ q₂ := by
  rw [dist_eq_norm, dist_eq_norm, pairVec, pairVec, ← map_sub]
  have hsub : WithLp.toLp 2 (q₁, s) - WithLp.toLp 2 (q₂, s) =
      WithLp.toLp 2 (q₁ - q₂, (0 : ℝ)) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  rw [hsub, LinearIsometryEquiv.norm_map, ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (q₁ - q₂)), WithLp.prod_norm_sq_eq_of_L2]
  simp

private lemma pairVec_mem_closedUnitCube_iff (n : ℕ) (q : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    pairVec n q s ∈ closedUnitCube (n + 1) ↔ q ∈ closedUnitCube n ∧ s ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_closedUnitCube, mem_closedUnitCube]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa [pairVec] using h i.castSucc
    · simpa [pairVec] using h (Fin.last n)
  · rintro ⟨hq, hs⟩ j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [pairVec] using hs
    · simpa [pairVec] using hq i

private lemma pairVec_inner (n : ℕ) (q b : EuclideanSpace ℝ (Fin n)) (s a : ℝ) :
    ⟪pairVec n q s, pairVec n b a⟫ = ⟪q, b⟫ + s * a := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  have hcast : ∀ i : Fin n, pairVec n q s i.castSucc = q i := fun i ↦ by simp [pairVec]
  have hcast2 : ∀ i : Fin n, pairVec n b a i.castSucc = b i := fun i ↦ by simp [pairVec]
  have hlast1 : pairVec n q s (Fin.last n) = s := by simp [pairVec]
  have hlast2 : pairVec n b a (Fin.last n) = a := by simp [pairVec]
  simp_rw [hcast, hcast2, hlast1, hlast2]
  change (∑ i : Fin n, b i * q i) + a * s = (∑ i : Fin n, b i * q i) + s * a
  ring

private lemma pairVec_dropLast_last (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    pairVec n (MeasureTheory.euclideanDropLast n x) (x (Fin.last n)) = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [pairVec]

private lemma dropLast_mem_closedUnitCube {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ closedUnitCube (n + 1)) :
    MeasureTheory.euclideanDropLast n p ∈ closedUnitCube n := by
  rw [mem_closedUnitCube] at hp ⊢
  intro i
  simpa using hp i.castSucc

private lemma last_mem_Icc_of_closedUnitCube {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ closedUnitCube (n + 1)) : p (Fin.last n) ∈ Set.Icc (-1 : ℝ) 1 :=
  hp (Fin.last n)

private noncomputable def splitCubeEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin n) × ℝ :=
  (MeasureTheory.euclideanSpaceSuccEquiv n).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)).symm

private lemma splitCubeEquiv_symm_apply (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    (splitCubeEquiv n).symm z = pairVec n z.1 z.2 :=
  rfl

private lemma measurePreserving_splitCubeEquiv_symm (n : ℕ) :
    MeasurePreserving (splitCubeEquiv n).symm volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
      volume volume :=
    WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n)) ℝ
  have h2 : MeasurePreserving (MeasureTheory.euclideanSpaceSuccEquiv n).symm.toMeasurableEquiv
      volume volume :=
    MeasureTheory.measurePreserving_euclideanSpaceSuccEquiv_symm n
  exact h2.comp h1

private lemma splitCubeEquiv_symm_preimage_cube (n : ℕ) :
    (splitCubeEquiv n).symm ⁻¹' closedUnitCube (n + 1) =
      closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1 := by
  ext z
  simp only [Set.mem_preimage, Set.mem_prod, splitCubeEquiv_symm_apply,
    pairVec_mem_closedUnitCube_iff]

private noncomputable def fiberMin (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : ℝ) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun s ↦ f (pairVec n q s) - a * s) '' Set.Icc (-1 : ℝ) 1)

private lemma fiberMin_eq_neg_restrictedConjReal (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (a : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    fiberMin n f a q =
      -restrictedConjReal (Set.Icc (-1 : ℝ) 1) (fun s ↦ f (pairVec n q s)) a := by
  rw [fiberMin, restrictedConjReal_def, ← neg_neg (sInf _), ← Real.sSup_neg]
  congr 2
  ext r
  simp only [Set.mem_neg, Set.mem_image]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, by linarith⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, by linarith⟩

private lemma pairVec_continuousOn_Icc (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1)))
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ closedUnitCube n) :
    ContinuousOn (fun s ↦ f (pairVec n q s)) (Set.Icc (-1 : ℝ) 1) := by
  have hp : Continuous (fun s ↦ pairVec n q s) :=
    (MeasureTheory.euclideanSpaceSuccEquiv n).symm.continuous.comp
      ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n)) ℝ).comp
        (continuous_const.prodMk continuous_id))
  refine hf_cont.comp hp.continuousOn fun s hs ↦ ?_
  exact (pairVec_mem_closedUnitCube_iff n q s).mpr ⟨hq, hs⟩

private lemma pairVec_convexOn_Icc (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_conv : ConvexOn ℝ (closedUnitCube (n + 1)) f)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ closedUnitCube n) :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun s ↦ f (pairVec n q s)) := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun s₁ hs₁ s₂ hs₂ u v hu hv huv ↦ ?_⟩
  have h1 : pairVec n q s₁ ∈ closedUnitCube (n + 1) :=
    (pairVec_mem_closedUnitCube_iff n q s₁).mpr ⟨hq, hs₁⟩
  have h2 : pairVec n q s₂ ∈ closedUnitCube (n + 1) :=
    (pairVec_mem_closedUnitCube_iff n q s₂).mpr ⟨hq, hs₂⟩
  have hq_comb : u • q + v • q = q := by
    rw [← add_smul, huv, one_smul]
  have hp_comb : pairVec n q (u • s₁ + v • s₂) =
      u • pairVec n q s₁ + v • pairVec n q s₂ := by
    simpa [hq_comb, smul_eq_mul] using pairVec_add_smul n q q s₁ s₂ u v
  dsimp only
  rw [hp_comb]
  exact hf_conv.2 h1 h2 hu hv huv

private lemma fiberMin_attained (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1))) (a : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ closedUnitCube n) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1,
      fiberMin n f a q = f (pairVec n q s) - a * s := by
  have hcont : ContinuousOn (fun s ↦ f (pairVec n q s) - a * s) (Set.Icc (-1 : ℝ) 1) :=
    (pairVec_continuousOn_Icc n hf_cont hq).sub (continuous_const.mul continuous_id).continuousOn
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  refine ⟨s, hs, ?_⟩
  have hle : ∀ t ∈ (fun s ↦ f (pairVec n q s) - a * s) '' Set.Icc (-1 : ℝ) 1,
      f (pairVec n q s) - a * s ≤ t := by
    rintro _ ⟨s', hs', rfl⟩
    exact hmin hs'
  have hcs1 : f (pairVec n q s) - a * s ≤ fiberMin n f a q :=
    le_csInf (hne.image _) hle
  have hcs2 : fiberMin n f a q ≤ f (pairVec n q s) - a * s :=
    csInf_le (isCompact_Icc.image_of_continuousOn hcont).bddBelow ⟨s, hs, rfl⟩
  exact le_antisymm hcs2 hcs1

private lemma fiberMin_le (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1))) (a : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ closedUnitCube n)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    fiberMin n f a q ≤ f (pairVec n q s) - a * s := by
  have hcont : ContinuousOn (fun t ↦ f (pairVec n q t) - a * t) (Set.Icc (-1 : ℝ) 1) :=
    (pairVec_continuousOn_Icc n hf_cont hq).sub (continuous_const.mul continuous_id).continuousOn
  exact csInf_le (isCompact_Icc.image_of_continuousOn hcont).bddBelow ⟨s, hs, rfl⟩

private lemma fiberMin_convexOn (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1)))
    (hf_conv : ConvexOn ℝ (closedUnitCube (n + 1)) f) (a : ℝ) :
    ConvexOn ℝ (closedUnitCube n) (fiberMin n f a) := by
  refine ⟨convex_closedUnitCube n, fun q₀ hq₀ q₁ hq₁ u v hu hv huv ↦ ?_⟩
  obtain ⟨s₀, hs₀, hmin₀⟩ := fiberMin_attained n hf_cont a hq₀
  obtain ⟨s₁, hs₁, hmin₁⟩ := fiberMin_attained n hf_cont a hq₁
  have hsuv : u • s₀ + v • s₁ ∈ Set.Icc (-1 : ℝ) 1 :=
    convex_Icc (-1 : ℝ) 1 hs₀ hs₁ hu hv huv
  have hquv : u • q₀ + v • q₁ ∈ closedUnitCube n :=
    convex_closedUnitCube n hq₀ hq₁ hu hv huv
  have h1 : pairVec n q₀ s₀ ∈ closedUnitCube (n + 1) :=
    (pairVec_mem_closedUnitCube_iff n q₀ s₀).mpr ⟨hq₀, hs₀⟩
  have h2 : pairVec n q₁ s₁ ∈ closedUnitCube (n + 1) :=
    (pairVec_mem_closedUnitCube_iff n q₁ s₁).mpr ⟨hq₁, hs₁⟩
  have hcomb : pairVec n (u • q₀ + v • q₁) (u • s₀ + v • s₁) =
      u • pairVec n q₀ s₀ + v • pairVec n q₁ s₁ := by
    simpa [smul_eq_mul] using pairVec_add_smul n q₀ q₁ s₀ s₁ u v
  have hle := fiberMin_le n hf_cont a hquv hsuv
  have hconv := hf_conv.2 h1 h2 hu hv huv
  simp only [smul_eq_mul] at hle hconv hcomb ⊢
  rw [hcomb] at hle
  calc fiberMin n f a (u • q₀ + v • q₁)
      ≤ f (u • pairVec n q₀ s₀ + v • pairVec n q₁ s₁) - a * (u * s₀ + v * s₁) := hle
    _ ≤ u * f (pairVec n q₀ s₀) + v * f (pairVec n q₁ s₁) - a * (u * s₀ + v * s₁) := by linarith
    _ = u * (f (pairVec n q₀ s₀) - a * s₀) + v * (f (pairVec n q₁ s₁) - a * s₁) := by ring
    _ = u * fiberMin n f a q₀ + v * fiberMin n f a q₁ := by rw [← hmin₀, ← hmin₁]

private lemma fiberMin_continuousOn (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1))) (a : ℝ) :
    ContinuousOn (fiberMin n f a) (closedUnitCube n) := by
  have hunif : UniformContinuousOn f (closedUnitCube (n + 1)) :=
    (isCompact_closedUnitCube (n + 1)).uniformContinuousOn_of_continuous hf_cont
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  refine ⟨δ', hδ', fun q' hq' hdist ↦ ?_⟩
  obtain ⟨s, hs, _⟩ := fiberMin_attained n hf_cont a hq
  obtain ⟨s', hs', _⟩ := fiberMin_attained n hf_cont a hq'
  have h1 : dist (f (pairVec n q' s)) (f (pairVec n q s)) < ε :=
    huc _ ((pairVec_mem_closedUnitCube_iff n q' s).mpr ⟨hq', hs⟩)
      _ ((pairVec_mem_closedUnitCube_iff n q s).mpr ⟨hq, hs⟩) (by rwa [pairVec_dist])
  have h2 : dist (f (pairVec n q s')) (f (pairVec n q' s')) < ε :=
    huc _ ((pairVec_mem_closedUnitCube_iff n q s').mpr ⟨hq, hs'⟩)
      _ ((pairVec_mem_closedUnitCube_iff n q' s').mpr ⟨hq', hs'⟩)
      (by rw [pairVec_dist, dist_comm]; exact hdist)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hle1 := fiberMin_le n hf_cont a hq' hs
  have hle2 := fiberMin_le n hf_cont a hq hs'
  constructor <;> linarith

private lemma restrictedConj_fiberMin_eq (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1)))
    (b : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    restrictedConj (closedUnitCube n) (fiberMin n f a) b =
      restrictedConj (closedUnitCube (n + 1)) f (pairVec n b a) := by
  have hcube_ne : ∀ k : ℕ, (closedUnitCube k).Nonempty := fun k ↦
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hg_cont := fiberMin_continuousOn n hf_cont a
  refine le_antisymm ?_ ?_
  · rw [restrictedConj_le_iff (isCompact_closedUnitCube n) (hcube_ne n) hg_cont]
    intro q hq
    have hq_cont := pairVec_continuousOn_Icc n hf_cont hq
    have hle_conj : -fiberMin n f a q ≤
        restrictedConj (closedUnitCube (n + 1)) f (pairVec n b a) - ⟪q, b⟫ := by
      rw [fiberMin_eq_neg_restrictedConjReal, neg_neg,
        restrictedConjReal_le_iff isCompact_Icc ⟨0, by norm_num⟩ hq_cont]
      intro s hs
      have hsub := sub_le_restrictedConj (isCompact_closedUnitCube (n + 1)) hf_cont
        ((pairVec_mem_closedUnitCube_iff n q s).mpr ⟨hq, hs⟩) (pairVec n b a)
      rw [pairVec_inner] at hsub
      linarith
    linarith
  · rw [restrictedConj_le_iff (isCompact_closedUnitCube (n + 1)) (hcube_ne (n + 1)) hf_cont]
    intro p hp
    have hp_eq : pairVec n (MeasureTheory.euclideanDropLast n p) (p (Fin.last n)) = p :=
      pairVec_dropLast_last n p
    have hq := dropLast_mem_closedUnitCube hp
    have hs := last_mem_Icc_of_closedUnitCube hp
    have h1 := fiberMin_le n hf_cont a hq hs
    have h2 := sub_le_restrictedConj (isCompact_closedUnitCube n) hg_cont hq b
    have hinner : ⟪p, pairVec n b a⟫ =
        ⟪MeasureTheory.euclideanDropLast n p, b⟫ + p (Fin.last n) * a := by
      conv_lhs => rw [← hp_eq]
      exact pairVec_inner n _ b _ a
    calc ⟪p, pairVec n b a⟫ - f p
        = ⟪MeasureTheory.euclideanDropLast n p, b⟫ -
            (f (pairVec n (MeasureTheory.euclideanDropLast n p) (p (Fin.last n))) -
              a * p (Fin.last n)) := by
          conv_rhs => rw [hp_eq]
          rw [hinner]; ring
      _ ≤ ⟪MeasureTheory.euclideanDropLast n p, b⟫ -
            fiberMin n f a (MeasureTheory.euclideanDropLast n p) := by linarith
      _ ≤ restrictedConj (closedUnitCube n) (fiberMin n f a) b := h2

private lemma fenchelGap_factorization (n : ℕ) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1)))
    (q b : EuclideanSpace ℝ (Fin n)) (s a : ℝ) :
    fenchelGap (closedUnitCube (n + 1)) f (pairVec n q s) (pairVec n b a) =
      fenchelGapReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (pairVec n q t)) s a +
        fenchelGap (closedUnitCube n) (fiberMin n f a) q b := by
  simp only [fenchelGap_def, fenchelGapReal_def]
  rw [restrictedConj_fiberMin_eq n hf_cont b a, pairVec_inner, fiberMin_eq_neg_restrictedConjReal]
  ring

private lemma measurable_piecewise_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} {h : α → ℝ}
    [∀ x : α, Decidable (x ∈ s)] (hs : MeasurableSet s) (hh : ContinuousOn h s) :
    Measurable (s.piecewise h 0) :=
  hh.measurable_piecewise continuous_zero.continuousOn hs

private lemma fenchelGap_indicator_bound_integrableOn {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube m))
    (Λ : Finset (EuclideanSpace ℝ (Fin m))) (η : ℝ) (c : EuclideanSpace ℝ (Fin m) → ℝ) :
    IntegrableOn (fun p ↦
        (∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2)
      (closedUnitCube m) := by
  classical
  let f₀ : EuclideanSpace ℝ (Fin m) → ℝ := (closedUnitCube m).piecewise f 0
  have hf₀_meas : Measurable f₀ :=
    measurable_piecewise_zero (measurableSet_closedUnitCube m) hf_cont
  have hf₀_eq : ∀ p ∈ closedUnitCube m, f₀ p = f p := fun p hp ↦ Set.piecewise_eq_of_mem _ _ _ hp
  have hconj_eq : ∀ x : EuclideanSpace ℝ (Fin m),
      restrictedConj (closedUnitCube m) f₀ x = restrictedConj (closedUnitCube m) f x := by
    intro x
    simp only [restrictedConj_def]
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor <;> rintro ⟨p, hp, rfl⟩ <;> exact ⟨p, hp, by simp [hf₀_eq p hp]⟩
  let g₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦
    (∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f₀ p x ≤ η then 1 else 0)) ^ 2
  have hg₀_meas : Measurable g₀ := by
    refine (Finset.measurable_sum Λ fun x _ ↦ ?_).pow_const 2
    refine measurable_const.mul ?_
    have hgap_meas : Measurable (fun p ↦ fenchelGap (closedUnitCube m) f₀ p x) := by
      simp only [fenchelGap_def]
      exact (hf₀_meas.add measurable_const).sub (continuous_id.inner continuous_const).measurable
    exact Measurable.ite (hgap_meas measurableSet_Iic) measurable_const measurable_const
  have hg₀_int : IntegrableOn g₀ (closedUnitCube m) := by
    refine IntegrableOn.of_bound (isCompact_closedUnitCube m).measure_lt_top
      hg₀_meas.aestronglyMeasurable ((∑ x ∈ Λ, |c x|) ^ 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have habs : |∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f₀ p x ≤ η then 1 else 0)| ≤
        ∑ x ∈ Λ, |c x| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [abs_mul]
      split_ifs <;> simp
    have hsq : g₀ p ≤ (∑ x ∈ Λ, |c x|) ^ 2 := by
      dsimp [g₀]
      nlinarith
        [sq_abs (∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f₀ p x ≤ η then 1 else 0)),
        abs_nonneg (∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f₀ p x ≤ η then 1 else 0)),
        Finset.sum_nonneg (fun x (_ : x ∈ Λ) ↦ abs_nonneg (c x))]
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine hg₀_int.congr_fun (fun p hp ↦ ?_) (measurableSet_closedUnitCube m)
  have hsum : (∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f₀ p x ≤ η then 1 else 0)) =
      ∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [fenchelGap_def, hf₀_eq p hp, hconj_eq x]
    by_cases hle : f p + restrictedConj (closedUnitCube m) f x - ⟪p, x⟫ ≤ η <;> simp [hle]
  dsimp [g₀]
  rw [hsum]

private lemma fenchel_bound_sq_succ (n : ℕ)
    (ih : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn g (closedUnitCube n) →
      ConvexOn ℝ (closedUnitCube n) g →
      ∀ {δ : ℝ}, 0 < δ →
      ∀ (Λ' : Finset (EuclideanSpace ℝ (Fin n))),
      (∀ b ∈ Λ', isGridPoint δ b) →
      ∀ {η : ℝ}, 0 ≤ η → ∀ (c' : EuclideanSpace ℝ (Fin n) → ℝ),
      ∫ q in closedUnitCube n,
          (∑ b ∈ Λ', c' b *
            (if fenchelGap (closedUnitCube n) g q b ≤ η then 1 else 0)) ^ 2 ≤
        ((8 : ℝ) ^ n) ^ 2 * (1 + η / δ) ^ n * ∑ b ∈ Λ', (c' b) ^ 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube (n + 1)))
    (hf_conv : ConvexOn ℝ (closedUnitCube (n + 1)) f)
    {δ : ℝ} (hδ : 0 < δ)
    (Λ : Finset (EuclideanSpace ℝ (Fin (n + 1))))
    (hΛ : ∀ x ∈ Λ, isGridPoint δ x)
    {η : ℝ} (hη : 0 ≤ η) (c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ p in closedUnitCube (n + 1),
        (∑ x ∈ Λ, c x *
          (if fenchelGap (closedUnitCube (n + 1)) f p x ≤ η then 1 else 0)) ^ 2 ≤
      ((8 : ℝ) ^ (n + 1)) ^ 2 * (1 + η / δ) ^ (n + 1) * ∑ x ∈ Λ, (c x) ^ 2 := by
  classical
  let Λ_last : Finset ℝ := Λ.image (fun x ↦ x (Fin.last n))
  let Λ_fiber : ℝ → Finset (EuclideanSpace ℝ (Fin n)) := fun a ↦
    (Λ.filter (fun x ↦ x (Fin.last n) = a)).image (MeasureTheory.euclideanDropLast n)
  have hΛ_last : ∀ a ∈ Λ_last, ∃ k : ℤ, a = (k : ℝ) * δ := fun a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact hΛ x hx (Fin.last n)
  have hΛ_fiber : ∀ a : ℝ, ∀ b ∈ Λ_fiber a, isGridPoint δ b := fun a b hb ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have hxΛ : x ∈ Λ := (Finset.mem_filter.mp hx).1
    exact fun i ↦ by simpa [MeasureTheory.euclideanDropLast_apply] using hΛ x hxΛ i.castSucc
  have hfiber_sum : ∀ (h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      ∑ x ∈ Λ, h x = ∑ a ∈ Λ_last, ∑ b ∈ Λ_fiber a, h (pairVec n b a) := fun h ↦ by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := Λ) (t := Λ_last)
      (g := fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y (Fin.last n))
      (fun x hx ↦ Finset.mem_image_of_mem _ hx) h).symm
    rw [h1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hinj : Set.InjOn (MeasureTheory.euclideanDropLast n)
        ((Λ.filter (fun x ↦ x (Fin.last n) = a) : Finset _) : Set _) := by
      intro x hx y hy hxy
      rw [← pairVec_dropLast_last n x, ← pairVec_dropLast_last n y, hxy,
        (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← (Finset.mem_filter.mp hx).2, pairVec_dropLast_last]
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun a q ↦
    ∑ b ∈ Λ_fiber a, |c (pairVec n b a)| *
      (if fenchelGap (closedUnitCube n) (fiberMin n f a) q b ≤ η then 1 else 0)
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun p ↦
    (∑ x ∈ Λ, c x * (if fenchelGap (closedUnitCube (n + 1)) f p x ≤ η then 1 else 0)) ^ 2
  let G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    (∑ a ∈ Λ_last, u a z.1 *
      (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (pairVec n z.1 t)) z.2 a ≤ η
        then 1 else 0)) ^ 2
  have hpoint : ∀ q ∈ closedUnitCube n, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      F (pairVec n q s) ≤ G (q, s) := fun q hq s hs ↦ by
    have hq_cont := pairVec_continuousOn_Icc n hf_cont hq
    have h_abs : |∑ x ∈ Λ, c x *
        (if fenchelGap (closedUnitCube (n + 1)) f (pairVec n q s) x ≤ η then 1 else 0)| ≤
        ∑ a ∈ Λ_last, u a q *
          (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (pairVec n q t)) s a ≤ η
            then 1 else 0) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ x ∈ Λ,
          |c x * (if fenchelGap (closedUnitCube (n + 1)) f (pairVec n q s) x ≤ η
            then 1 else 0)| = |c x| *
            (if fenchelGap (closedUnitCube (n + 1)) f (pairVec n q s) x ≤ η then 1 else 0) :=
        fun x _ ↦ by rw [abs_mul]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, hfiber_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      dsimp only [u]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hgap1_nn := fenchelGapReal_nonneg isCompact_Icc hq_cont hs a
      have hgap2_nn := fenchelGap_nonneg (isCompact_closedUnitCube n)
        (fiberMin_continuousOn n hf_cont a) hq b
      rw [fenchelGap_factorization n hf_cont q b s a, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      split_ifs with hsum h1 h2
      · simp
      · exact (h2 (by linarith)).elim
      · exact (h1 (by linarith)).elim
      · exact (h1 (by linarith)).elim
      all_goals simp
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    simpa only [F, G, sq_abs] using hsq
  have hF_int := fenchelGap_indicator_bound_integrableOn hf_cont Λ η c
  have hmp := measurePreserving_splitCubeEquiv_symm n
  have hemb := (splitCubeEquiv n).symm.measurableEmbedding
  have hF_prod_int : IntegrableOn (fun z ↦ F (pairVec n z.1 z.2))
      (closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1) := by
    change IntegrableOn (fun z ↦ F ((splitCubeEquiv n).symm z)) _
    rw [← splitCubeEquiv_symm_preimage_cube n]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hF_int
  have hF_eq_prod : ∫ p in closedUnitCube (n + 1), F p =
      ∫ z in closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1, F (pairVec n z.1 z.2) := by
    rw [← splitCubeEquiv_symm_preimage_cube n,
      ← hmp.setIntegral_preimage_emb hemb F (closedUnitCube (n + 1))]
    rfl
  let f₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := (closedUnitCube (n + 1)).piecewise f 0
  have hf₀_meas : Measurable f₀ :=
    measurable_piecewise_zero (measurableSet_closedUnitCube (n + 1)) hf_cont
  have hf₀_eq : ∀ q ∈ closedUnitCube n, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      f₀ (pairVec n q s) = f (pairVec n q s) := fun q hq s hs ↦
    Set.piecewise_eq_of_mem _ _ _ ((pairVec_mem_closedUnitCube_iff n q s).mpr ⟨hq, hs⟩)
  let g₀ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun a ↦
    (closedUnitCube n).piecewise (fiberMin n f a) 0
  have hg₀_meas : ∀ a : ℝ, Measurable (g₀ a) := fun a ↦
    measurable_piecewise_zero (measurableSet_closedUnitCube n) (fiberMin_continuousOn n hf_cont a)
  have hg₀_eq : ∀ a : ℝ, ∀ q ∈ closedUnitCube n, g₀ a q = fiberMin n f a q := fun a q hq ↦
    Set.piecewise_eq_of_mem _ _ _ hq
  let u₀ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun a q ↦
    ∑ b ∈ Λ_fiber a, |c (pairVec n b a)| *
      (if fenchelGap (closedUnitCube n) (g₀ a) q b ≤ η then 1 else 0)
  have hu₀_meas : ∀ a : ℝ, Measurable (u₀ a) := fun a ↦ by
    refine Finset.measurable_sum (Λ_fiber a) fun b _ ↦ measurable_const.mul ?_
    have hgap_meas : Measurable (fun q ↦ fenchelGap (closedUnitCube n) (g₀ a) q b) := by
      simp only [fenchelGap_def]
      exact ((hg₀_meas a).add measurable_const).sub
        (continuous_id.inner continuous_const).measurable
    exact Measurable.ite (hgap_meas measurableSet_Iic) measurable_const measurable_const
  have hu₀_eq : ∀ a : ℝ, ∀ q ∈ closedUnitCube n, u₀ a q = u a q := fun a q hq ↦ by
    dsimp [u₀, u]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconj_eq : restrictedConj (closedUnitCube n) (g₀ a) b =
        restrictedConj (closedUnitCube n) (fiberMin n f a) b := by
      simp only [restrictedConj_def]
      congr 1; ext r; simp only [Set.mem_image]
      constructor <;> rintro ⟨q', hq', rfl⟩ <;> exact ⟨q', hq', by simp [hg₀_eq a q' hq']⟩
    simp only [fenchelGap_def, hg₀_eq a q hq, hconj_eq]
    rfl
  let G₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    (∑ a ∈ Λ_last, u₀ a z.1 *
      (if f₀ (pairVec n z.1 z.2) - g₀ a z.1 - z.2 * a ≤ η then 1 else 0)) ^ 2
  have hpair_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ pairVec n z.1 z.2) :=
    (MeasureTheory.euclideanSpaceSuccEquiv n).symm.continuous.comp
      (WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n)) ℝ)
  have hG₀_meas : Measurable G₀ := by
    refine (Finset.measurable_sum Λ_last fun a _ ↦ ?_).pow_const 2
    refine (hu₀_meas a).comp measurable_fst |>.mul ?_
    have hgap_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        f₀ (pairVec n z.1 z.2) - g₀ a z.1 - z.2 * a) :=
      ((hf₀_meas.comp hpair_cont.measurable).sub ((hg₀_meas a).comp measurable_fst)).sub
        (measurable_snd.mul measurable_const)
    exact Measurable.ite (hgap_meas measurableSet_Iic) measurable_const measurable_const
  let M : ℝ := ∑ a ∈ Λ_last, ∑ b ∈ Λ_fiber a, |c (pairVec n b a)|
  have hG₀_bound : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ, ‖G₀ z‖ ≤ M ^ 2 := fun z ↦ by
    have habs : |∑ a ∈ Λ_last, u₀ a z.1 *
        (if f₀ (pairVec n z.1 z.2) - g₀ a z.1 - z.2 * a ≤ η then 1 else 0)| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul]
      have hu_abs : |u₀ a z.1| ≤ ∑ b ∈ Λ_fiber a, |c (pairVec n b a)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [abs_mul, abs_abs]; split_ifs <;> simp
      have hite_le : |(if f₀ (pairVec n z.1 z.2) - g₀ a z.1 - z.2 * a ≤ η then (1 : ℝ) else 0)| ≤
          1 := by split_ifs <;> norm_num
      simpa using mul_le_mul hu_abs hite_le (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsq : G₀ z ≤ M ^ 2 := by
      dsimp [G₀]
      nlinarith [sq_abs (∑ a ∈ Λ_last, u₀ a z.1 *
          (if f₀ (pairVec n z.1 z.2) - g₀ a z.1 - z.2 * a ≤ η then 1 else 0)),
        abs_nonneg (∑ a ∈ Λ_last, u₀ a z.1 *
          (if f₀ (pairVec n z.1 z.2) - g₀ a z.1 - z.2 * a ≤ η then 1 else 0))]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq
  have hQ'_lt : volume (closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1) < ⊤ :=
    ((isCompact_closedUnitCube n).prod isCompact_Icc).measure_lt_top
  have hG_eq_G₀ : ∀ z ∈ closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1, G₀ z = G z := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    have hsum : (∑ a ∈ Λ_last, u₀ a q *
        (if f₀ (pairVec n q s) - g₀ a q - s * a ≤ η then 1 else 0)) =
        ∑ a ∈ Λ_last, u a q *
          (if fenchelGapReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (pairVec n q t)) s a ≤ η
            then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hu₀_eq a q hq, hf₀_eq q hq s hs, hg₀_eq a q hq, fiberMin_eq_neg_restrictedConjReal]
      have hgap_eq : f (pairVec n q s) -
            -restrictedConjReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (pairVec n q t)) a - s * a =
          fenchelGapReal (Set.Icc (-1 : ℝ) 1) (fun t ↦ f (pairVec n q t)) s a := by
        rw [fenchelGapReal_def]; ring
      rw [hgap_eq]
    dsimp [G₀, G]; rw [hsum]
  have hQ'_meas : MeasurableSet (closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (measurableSet_closedUnitCube n).prod measurableSet_Icc
  have hG_int : IntegrableOn G (closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (IntegrableOn.of_bound hQ'_lt hG₀_meas.aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall hG₀_bound)).congr_fun hG_eq_G₀ hQ'_meas
  have h_le_prod : ∫ z in closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1, F (pairVec n z.1 z.2) ≤
      ∫ z in closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1, G z :=
    setIntegral_mono_on hF_prod_int hG_int hQ'_meas fun z hz ↦ hpoint z.1 hz.1 z.2 hz.2
  have hG_fubini : ∫ z in closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1, G z =
      ∫ q in closedUnitCube n, ∫ s in Set.Icc (-1 : ℝ) 1, G (q, s) := by
    have hG_prod : IntegrableOn G (closedUnitCube n ×ˢ Set.Icc (-1 : ℝ) 1)
        (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod G hG_prod
  have h_slice_le : ∀ q ∈ closedUnitCube n,
      ∫ s in Set.Icc (-1 : ℝ) 1, G (q, s) ≤ 64 * (1 + η / δ) * ∑ a ∈ Λ_last, (u a q) ^ 2 :=
    fun q hq ↦ one_dim_fenchel_bound_real (pairVec_continuousOn_Icc n hf_cont hq)
      (pairVec_convexOn_Icc n hf_conv hq) hδ Λ_last hΛ_last hη (fun a ↦ u a q)
  have h_outer_int_lhs : IntegrableOn (fun q ↦ ∫ s in Set.Icc (-1 : ℝ) 1, G (q, s))
      (closedUnitCube n) := by
    have hG_prod : Integrable G
        ((volume.restrict (closedUnitCube n)).prod (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hG_int
    exact hG_prod.integral_prod_left
  have hu_sq_int : ∀ a ∈ Λ_last, IntegrableOn (fun q ↦ (u a q) ^ 2) (closedUnitCube n) :=
    fun a _ ↦ fenchelGap_indicator_bound_integrableOn (fiberMin_continuousOn n hf_cont a)
      (Λ_fiber a) η (fun b ↦ |c (pairVec n b a)|)
  have h_outer_le : ∫ q in closedUnitCube n, ∫ s in Set.Icc (-1 : ℝ) 1, G (q, s) ≤
      64 * (1 + η / δ) * ∑ a ∈ Λ_last, ∫ q in closedUnitCube n, (u a q) ^ 2 := by
    have h_outer_int_rhs := (integrable_finsetSum Λ_last hu_sq_int).const_mul (64 * (1 + η / δ))
    calc ∫ q in closedUnitCube n, ∫ s in Set.Icc (-1 : ℝ) 1, G (q, s)
        ≤ ∫ q in closedUnitCube n, 64 * (1 + η / δ) * ∑ a ∈ Λ_last, (u a q) ^ 2 :=
          setIntegral_mono_on h_outer_int_lhs h_outer_int_rhs
            (measurableSet_closedUnitCube n) h_slice_le
      _ = 64 * (1 + η / δ) * ∑ a ∈ Λ_last, ∫ q in closedUnitCube n, (u a q) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum Λ_last hu_sq_int]
  have h_ih_term : ∀ a ∈ Λ_last,
      ∫ q in closedUnitCube n, (u a q) ^ 2 ≤
        ((8 : ℝ) ^ n) ^ 2 * (1 + η / δ) ^ n * ∑ b ∈ Λ_fiber a, (c (pairVec n b a)) ^ 2 :=
    fun a _ ↦ by
      simpa only [sq_abs] using ih (fiberMin_continuousOn n hf_cont a)
        (fiberMin_convexOn n hf_cont hf_conv a) hδ (Λ_fiber a) (hΛ_fiber a) hη
        (fun b ↦ |c (pairVec n b a)|)
  have h_coeff_nn : 0 ≤ 64 * (1 + η / δ) := by
    have : 0 ≤ η / δ := div_nonneg hη hδ.le; linarith
  have h_final_chain :
      64 * (1 + η / δ) * ∑ a ∈ Λ_last, ∫ q in closedUnitCube n, (u a q) ^ 2 ≤
        ((8 : ℝ) ^ (n + 1)) ^ 2 * (1 + η / δ) ^ (n + 1) * ∑ x ∈ Λ, (c x) ^ 2 := by
    calc 64 * (1 + η / δ) * ∑ a ∈ Λ_last, ∫ q in closedUnitCube n, (u a q) ^ 2
        ≤ 64 * (1 + η / δ) * ∑ a ∈ Λ_last,
            (((8 : ℝ) ^ n) ^ 2 * (1 + η / δ) ^ n *
              ∑ b ∈ Λ_fiber a, (c (pairVec n b a)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_ih_term) h_coeff_nn
      _ = (64 * ((8 : ℝ) ^ n) ^ 2) * ((1 + η / δ) * (1 + η / δ) ^ n) *
            ∑ a ∈ Λ_last, ∑ b ∈ Λ_fiber a, (c (pairVec n b a)) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ = ((8 : ℝ) ^ (n + 1)) ^ 2 * (1 + η / δ) ^ (n + 1) * ∑ x ∈ Λ, (c x) ^ 2 := by
          rw [← hfiber_sum (fun x ↦ (c x) ^ 2), pow_succ', pow_succ']; ring
  exact hF_eq_prod.symm ▸ h_le_prod.trans (hG_fubini.symm ▸ h_outer_le.trans h_final_chain)

private lemma fenchel_bound_sq_succ_dim (n : ℕ) :
    ∀ {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ContinuousOn f (closedUnitCube (n + 1)) →
      ConvexOn ℝ (closedUnitCube (n + 1)) f →
      ∀ {δ : ℝ}, 0 < δ →
      ∀ (Λ : Finset (EuclideanSpace ℝ (Fin (n + 1)))),
      (∀ x ∈ Λ, isGridPoint δ x) →
      ∀ {η : ℝ}, 0 ≤ η → ∀ (c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      ∫ p in closedUnitCube (n + 1),
          (∑ x ∈ Λ, c x *
            (if fenchelGap (closedUnitCube (n + 1)) f p x ≤ η then 1 else 0)) ^ 2 ≤
        ((8 : ℝ) ^ (n + 1)) ^ 2 * (1 + η / δ) ^ (n + 1) * ∑ x ∈ Λ, (c x) ^ 2 := by
  induction n with
  | zero =>
    intro f hf_cont hf_conv δ hδ Λ hΛ η hη c
    have h1 := one_dim_fenchel_bound hf_cont hf_conv hδ Λ hΛ hη c
    norm_num at h1 ⊢
    exact h1
  | succ n ih =>
    exact fenchel_bound_sq_succ (n + 1) ih

/-- **Multidimensional Fenchel-Young bound (squared form)**: for `1 ≤ m`, a continuous convex
function `f` on `[-1, 1]^m`, and a finite subset `Λ ⊂ δℤ^m`,
`∫ p in [-1, 1]^m, (∑ x ∈ Λ, c x * 1_{F_f(p, x) ≤ η})^2 ≤ 8^{2m} (1 + η / δ)^m ∑ x ∈ Λ, c x^2`.
-/
theorem fenchel_bound_sq {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube m))
    (hf_conv : ConvexOn ℝ (closedUnitCube m) f)
    {δ : ℝ} (hδ : 0 < δ)
    (Λ : Finset (EuclideanSpace ℝ (Fin m)))
    (hΛ : ∀ x ∈ Λ, isGridPoint δ x)
    {η : ℝ} (hη : 0 ≤ η) (c : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ p in closedUnitCube m,
        (∑ x ∈ Λ, c x *
          (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2 ≤
      ((8 : ℝ) ^ m) ^ 2 * (1 + η / δ) ^ m * ∑ x ∈ Λ, (c x) ^ 2 := by
  rcases m with _ | n
  · omega
  · exact fenchel_bound_sq_succ_dim n hf_cont hf_conv hδ Λ hΛ hη c

/-- **Multidimensional Fenchel-Young bound (`L²`-norm form)**:
`‖T_f c‖_{L²([-1, 1]^m)} ≤ 8^m (1 + η / δ)^{m / 2} ‖c‖_{ℓ²(Λ)}`. -/
theorem fenchel_bound_norm {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube m))
    (hf_conv : ConvexOn ℝ (closedUnitCube m) f)
    {δ : ℝ} (hδ : 0 < δ)
    (Λ : Finset (EuclideanSpace ℝ (Fin m)))
    (hΛ : ∀ x ∈ Λ, isGridPoint δ x)
    {η : ℝ} (hη : 0 ≤ η) (c : EuclideanSpace ℝ (Fin m) → ℝ) :
    Real.sqrt (∫ p in closedUnitCube m,
        (∑ x ∈ Λ, c x *
          (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2) ≤
      (8 : ℝ) ^ m * (1 + η / δ) ^ ((m : ℝ) / 2) *
        Real.sqrt (∑ x ∈ Λ, (c x) ^ 2) := by
  have hsq := fenchel_bound_sq hm hf_cont hf_conv hδ Λ hΛ hη c
  have h1 := Real.sqrt_le_sqrt hsq
  have hbase_nn : 0 ≤ 1 + η / δ := by
    have : 0 ≤ η / δ := div_nonneg hη hδ.le
    linarith
  have hrpow : Real.sqrt ((1 + η / δ) ^ m) = (1 + η / δ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + η / δ) m, ← Real.rpow_mul hbase_nn]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), hrpow] at h1
  exact h1

/-- **Bounded-ratio multidimensional Fenchel-Young bound**: when `0 ≤ η ≤ A * δ`, the `L²`-norm
bound holds with `(1 + A)^{m / 2}` depending only on `m` and `A`. -/
theorem fenchel_bound_norm_of_le {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_cont : ContinuousOn f (closedUnitCube m))
    (hf_conv : ConvexOn ℝ (closedUnitCube m) f)
    {δ : ℝ} (hδ : 0 < δ)
    (Λ : Finset (EuclideanSpace ℝ (Fin m)))
    (hΛ : ∀ x ∈ Λ, isGridPoint δ x)
    {η A : ℝ} (hη : 0 ≤ η) (hηA : η ≤ A * δ) (c : EuclideanSpace ℝ (Fin m) → ℝ) :
    Real.sqrt (∫ p in closedUnitCube m,
        (∑ x ∈ Λ, c x *
          (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2) ≤
      (8 : ℝ) ^ m * (1 + A) ^ ((m : ℝ) / 2) *
        Real.sqrt (∑ x ∈ Λ, (c x) ^ 2) := by
  have hnorm := fenchel_bound_norm hm hf_cont hf_conv hδ Λ hΛ hη c
  have hdiv : η / δ ≤ A := (div_le_iff₀ hδ).mpr hηA
  have hbase_nn : 0 ≤ 1 + η / δ := by
    have : 0 ≤ η / δ := div_nonneg hη hδ.le
    linarith
  have hrpow_le : (1 + η / δ) ^ ((m : ℝ) / 2) ≤ (1 + A) ^ ((m : ℝ) / 2) :=
    Real.rpow_le_rpow hbase_nn (by linarith) (by positivity)
  have hmul : (8 : ℝ) ^ m * (1 + η / δ) ^ ((m : ℝ) / 2) * Real.sqrt (∑ x ∈ Λ, (c x) ^ 2) ≤
      (8 : ℝ) ^ m * (1 + A) ^ ((m : ℝ) / 2) * Real.sqrt (∑ x ∈ Λ, (c x) ^ 2) := by
    gcongr
  exact hnorm.trans hmul

end Multidimensional

/-! ### Section 5: Concrete two-dimensional non-vacuity witness -/

section Witness

/-- Concrete two-dimensional non-vacuity witness for `fenchel_bound_sq`: for
`f(p) = ‖p‖ ^ 2 / 2` on `closedUnitCube 2` with mesh `δ = 1 / 2`, gap threshold `η = 1 / 4`, and
three distinct grid points `(0, 0)`, `(1 / 2, 0)`, `(0, 1 / 2)` whose incidence regions overlap at
`(1 / 4, 1 / 4) ∈ closedUnitCube 2`, all hypotheses and the `m = 2` bound hold. -/
theorem fenchel_witness_dim_two (c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ ‖p‖ ^ 2 / 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
    let Λ : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁, x₂}
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    ContinuousOn f (closedUnitCube 2) ∧
      ConvexOn ℝ (closedUnitCube 2) f ∧
      (Λ.card = 3 ∧ ∀ x ∈ Λ, isGridPoint (1 / 2) x) ∧
      (p₀ ∈ closedUnitCube 2 ∧ ∀ x ∈ Λ, fenchelGap (closedUnitCube 2) f p₀ x ≤ 1 / 4) ∧
      ∫ p in closedUnitCube 2,
          (∑ x ∈ Λ, c x *
            (if fenchelGap (closedUnitCube 2) f p x ≤ 1 / 4 then 1 else 0)) ^ 2 ≤
        ((8 : ℝ) ^ 2) ^ 2 * (1 + (1 / 4 : ℝ) / (1 / 2)) ^ 2 * ∑ x ∈ Λ, (c x) ^ 2 := by
  intro f x₀ x₁ x₂ Λ p₀
  have hf_cont : ContinuousOn f (closedUnitCube 2) :=
    ((continuous_norm.pow 2).div_const 2).continuousOn
  have hf_conv : ConvexOn ℝ (closedUnitCube 2) f := by
    refine ⟨convex_closedUnitCube 2, fun p _ q _ u v hu hv huv ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hsub_nn : 0 ≤ u * v * ‖p - q‖ ^ 2 := by positivity
    have hnorm_sub : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, q⟫ + ‖q‖ ^ 2 := norm_sub_sq_real p q
    have hnorm_comb : ‖u • p + v • q‖ ^ 2 =
        u ^ 2 * ‖p‖ ^ 2 + 2 * (u * v) * ⟪p, q⟫ + v ^ 2 * ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hu,
        Real.norm_of_nonneg hv, real_inner_smul_left, real_inner_smul_right]
      ring
    have hu2 : u ^ 2 + u * v = u := by linear_combination u * huv
    have hv2 : v ^ 2 + u * v = v := by linear_combination v * huv
    nlinarith
  have hgrid : ∀ x ∈ Λ, isGridPoint (1 / 2) x := by
    intro x hx i
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp [x₀]⟩
    · fin_cases i <;> [exact ⟨1, by simp [x₁]⟩; exact ⟨0, by simp [x₁]⟩]
    · fin_cases i <;> [exact ⟨0, by simp [x₂]⟩; exact ⟨1, by simp [x₂]⟩]
  have hne01 : x₀ ≠ x₁ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x₀, x₁] at this
  have hne02 : x₀ ≠ x₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num [x₀, x₂] at this
  have hne12 : x₁ ≠ x₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x₁, x₂] at this
  have hcard : Λ.card = 3 := by
    dsimp [Λ]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne12
    · simp [hne01, hne02]
  have hp₀_mem : p₀ ∈ closedUnitCube 2 := fun i ↦ by fin_cases i <;> norm_num [p₀]
  have hx₀_mem : x₀ ∈ closedUnitCube 2 := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hx₁_mem : x₁ ∈ closedUnitCube 2 := fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hx₂_mem : x₂ ∈ closedUnitCube 2 := fun i ↦ by fin_cases i <;> norm_num [x₂]
  have hgap_formula : ∀ x ∈ closedUnitCube 2, ∀ p : EuclideanSpace ℝ (Fin 2),
      fenchelGap (closedUnitCube 2) f p x = ‖p - x‖ ^ 2 / 2 := by
    intro x hx p
    have hconj : restrictedConj (closedUnitCube 2) f x = ‖x‖ ^ 2 / 2 := by
      refine le_antisymm ?_ ?_
      · rw [restrictedConj_le_iff (isCompact_closedUnitCube 2) ⟨0, hx₀_mem⟩ hf_cont]
        intro q _
        have hsub : ‖q - x‖ ^ 2 = ‖q‖ ^ 2 - 2 * ⟪q, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real q x
        have hnn : 0 ≤ ‖q - x‖ ^ 2 := sq_nonneg _
        dsimp [f]; linarith
      · have hsub := sub_le_restrictedConj (isCompact_closedUnitCube 2) hf_cont hx x
        have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
        dsimp [f] at hsub; linarith
    rw [fenchelGap_def, hconj]
    have hsub : ‖p - x‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real p x
    dsimp [f]; linarith
  have hoverlap : ∀ x ∈ Λ, fenchelGap (closedUnitCube 2) f p₀ x ≤ 1 / 4 := by
    intro x hx
    simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      [rw [hgap_formula x₀ hx₀_mem p₀]; rw [hgap_formula x₁ hx₁_mem p₀];
       rw [hgap_formula x₂ hx₂_mem p₀]] <;>
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] <;>
      norm_num [p₀, x₀, x₁, x₂]
  have hbound := fenchel_bound_sq (by norm_num : 1 ≤ 2) hf_cont hf_conv
    (by norm_num : (0 : ℝ) < 1 / 2) Λ hgrid (by norm_num : (0 : ℝ) ≤ 1 / 4) c
  exact ⟨hf_cont, hf_conv, ⟨hcard, hgrid⟩, ⟨hp₀_mem, hoverlap⟩, hbound⟩

end Witness

end Papers.arxiv_2610_14037

end

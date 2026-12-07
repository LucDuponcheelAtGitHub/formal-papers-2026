module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Qixin Zhang, Shi Fu, Shengminjie Chen, Chao Qian, and
Dacheng Tao, "When Weak Submodularity Meets Matroids: How Does Standard Greedy
Behave?", arXiv:2610.26967 (v2), https://arxiv.org/abs/2610.26967v2. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_26967.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Harmonic-Mean Upper Bounds on Matroid-Constrained Weakly Submodular Greedy

Formalization of Section 3.1 and Appendix A.1–A.3 of
`Zhang_Greedy_Weak_Submodularity_arXiv.tex` (`arXiv:2610.26967v2`),
together with the universal `1 / 2` submodular endpoint and a concrete non-submodular witness:

1. **Harmonic core**: `harmonicMean`, `harmonicCore`, `harmonicSetFn`.
2. **Continuous and difference properties**: nonnegativity, coordinate-wise monotonicity on
   `Set.Ici 0`, joint concavity (`concaveOn_harmonicCore`), partial derivatives, and forward steps.
3. **Weak submodularity**: normalized monotonicity and `(lam / (1 + lam))`-weak submodularity of
   `harmonicSetFn G E a lam` for `1 ≤ a`, `0 < lam`, `Disjoint G E`.
4. **Harmonic upper bounds**: `O_γ(r^(-1/2))` upper bounds on `greedyApproxRatio γ r` via the
   partition-matroid template.
5. **Submodular endpoint & concrete witness**: universal `1 / 2` bound for `γ ≤ 1`, `2 ≤ r`, and a
   rank-`2` non-submodular witness in `greedyRatioSet (1 / 2) 2` with ratio `≤ 5 / 6`.

## Main declarations

* `harmonicMean`, `harmonicCore`, `harmonicSetFn`, `harmonicCore_zero_right`.
* `harmonicCore_nonneg`, `harmonicCore_mono_left`, `harmonicCore_mono_right`,
  `concaveOn_harmonicCore`, `hasDerivAt_harmonicCore_left`, `hasDerivAt_harmonicCore_right`,
  `harmonicCore_step_left`, `harmonicCore_step_right`.
* `harmonicSetFn_empty`, `harmonicSetFn_mono`, `isWeaklySubmodular_harmonicSetFn`.
* `harmonicUpperTerm`, `greedyApproxRatio_le_harmonic_of_le`, `greedyApproxRatio_le_harmonic_min`,
  `greedyApproxRatio_le_harmonic_rate`.
* `greedyApproxRatio_one_le_half`, `greedyApproxRatio_le_half`,
  `exists_harmonic_nonSubmodular_mem_greedyRatioSet`.

## Source correspondence

From `Zhang_Greedy_Weak_Submodularity_arXiv.tex`
(`arXiv:2610.26967v2`):

* `\label{sec:upper-bounds}`, `\label{eq:H-def}`: `harmonicMean`, `harmonicCore`, `harmonicSetFn`.
* `\label{lem:H-continuous}`, `\label{eq:H-forward-s}`:
  `harmonicCore_nonneg`, `harmonicCore_mono_left`, `harmonicCore_mono_right`,
  `concaveOn_harmonicCore`, `hasDerivAt_harmonicCore_left`, `hasDerivAt_harmonicCore_right`,
  `harmonicCore_step_left`, `harmonicCore_step_right`.
* `\label{lem:H-ratio}`: `harmonicSetFn_empty`, `harmonicSetFn_mono`,
  `isWeaklySubmodular_harmonicSetFn`.
* `\label{sec:how_the_harmonic}`, `\label{add_eq:harmonic-fixed-rate}`: `harmonicUpperTerm`,
  `greedyApproxRatio_le_harmonic_of_le`, `greedyApproxRatio_le_harmonic_min`,
  `greedyApproxRatio_le_harmonic_rate`.
* `\label{add_submodular_endpoint}`: `greedyApproxRatio_one_le_half`, `greedyApproxRatio_le_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26967

/-! ### A. Harmonic Mean and Harmonic Core -/

section HarmonicCoreDefs

/-- Harmonic mean `2 * x * s / (x + s)` of two real quantities `x` and `s`. -/
noncomputable def harmonicMean (x s : ℝ) : ℝ := 2 * x * s / (x + s)

/-- Definitional equality for `harmonicMean`. -/
theorem harmonicMean_def (x s : ℝ) : harmonicMean x s = 2 * x * s / (x + s) := rfl

/-- `harmonicMean` vanishes when its left argument is `0`. -/
@[simp, grind =]
theorem harmonicMean_zero_left (s : ℝ) : harmonicMean 0 s = 0 := by simp [harmonicMean_def]

/-- `harmonicMean` vanishes when its right argument is `0`. -/
@[simp, grind =]
theorem harmonicMean_zero_right (x : ℝ) : harmonicMean x 0 = 0 := by simp [harmonicMean_def]

/-- Harmonic count core `H(q, s) = (1 / 2) * harmonicMean (a * (q + lam)) s`. -/
noncomputable def harmonicCore (a lam q s : ℝ) : ℝ := (1 / 2) * harmonicMean (a * (q + lam)) s

/-- Definitional equality for `harmonicCore`. -/
theorem harmonicCore_def (a lam q s : ℝ) :
    harmonicCore a lam q s = (1 / 2) * harmonicMean (a * (q + lam)) s := rfl

/-- Simplified quotient formula `a * (q + lam) * s / (a * (q + lam) + s)` for `harmonicCore`. -/
theorem harmonicCore_eq_div (a lam q s : ℝ) :
    harmonicCore a lam q s = a * (q + lam) * s / (a * (q + lam) + s) := by
  rw [harmonicCore_def, harmonicMean_def]; ring

/-- `harmonicCore` vanishes whenever `s = 0`. -/
@[simp, grind =]
theorem harmonicCore_zero_right (a lam q : ℝ) : harmonicCore a lam q 0 = 0 := by
  simp [harmonicCore_def]

/-- Set function `S ↦ harmonicCore a lam |S ∩ G| |S ∩ E|` induced by subsets `G` and `E`. -/
noncomputable def harmonicSetFn {U : Type*} [DecidableEq U] (G E : Finset U) (a lam : ℝ)
    (S : Finset U) : ℝ :=
  harmonicCore a lam (S ∩ G).card (S ∩ E).card

/-- Definitional equality for `harmonicSetFn`. -/
theorem harmonicSetFn_def {U : Type*} [DecidableEq U] (G E : Finset U) (a lam : ℝ) :
    harmonicSetFn G E a lam = fun S ↦ harmonicCore a lam (S ∩ G).card (S ∩ E).card := rfl

/-- Pointwise evaluation of `harmonicSetFn`. -/
@[simp, grind =]
theorem harmonicSetFn_apply {U : Type*} [DecidableEq U] (G E : Finset U) (a lam : ℝ)
    (S : Finset U) :
    harmonicSetFn G E a lam S = harmonicCore a lam (S ∩ G).card (S ∩ E).card := rfl

end HarmonicCoreDefs

/-! ### B. Continuous and Forward-Difference Properties of the Harmonic Core -/

section HarmonicCoreContinuous

/-- `harmonicCore a lam q s` is nonnegative on the nonnegative orthant when `0 < a` and
`0 < lam`. -/
theorem harmonicCore_nonneg {a lam q s : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hs : 0 ≤ s) : 0 ≤ harmonicCore a lam q s := by
  rw [harmonicCore_eq_div]; positivity

/-- `harmonicCore a lam · s` is monotone on `Set.Ici 0` when `0 < a`, `0 < lam`, and `0 ≤ s`. -/
theorem harmonicCore_mono_left {a lam s : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hs : 0 ≤ s) :
    MonotoneOn (fun q ↦ harmonicCore a lam q s) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hq
  have hq₁' : 0 ≤ q₁ := hq₁; have hq₂' : 0 ≤ q₂ := hq₂
  dsimp only; rw [harmonicCore_eq_div, harmonicCore_eq_div, ← sub_nonneg]
  have hd₁ : 0 < a * (q₁ + lam) + s := by positivity
  have hd₂ : 0 < a * (q₂ + lam) + s := by positivity
  rw [show a * (q₂ + lam) * s / (a * (q₂ + lam) + s) - a * (q₁ + lam) * s / (a * (q₁ + lam) + s) =
      a * s ^ 2 * (q₂ - q₁) / ((a * (q₁ + lam) + s) * (a * (q₂ + lam) + s)) by field_simp; ring]
  have hqdiff : 0 ≤ q₂ - q₁ := sub_nonneg.mpr hq; positivity

/-- `harmonicCore a lam q ·` is monotone on `Set.Ici 0` when `0 < a`, `0 < lam`, and `0 ≤ q`. -/
theorem harmonicCore_mono_right {a lam q : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hq : 0 ≤ q) :
    MonotoneOn (fun s ↦ harmonicCore a lam q s) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  have hs₁' : 0 ≤ s₁ := hs₁; have hs₂' : 0 ≤ s₂ := hs₂
  dsimp only; rw [harmonicCore_eq_div, harmonicCore_eq_div, ← sub_nonneg]
  have hd₁ : 0 < a * (q + lam) + s₁ := by positivity
  have hd₂ : 0 < a * (q + lam) + s₂ := by positivity
  rw [show a * (q + lam) * s₂ / (a * (q + lam) + s₂) - a * (q + lam) * s₁ / (a * (q + lam) + s₁) =
      (a * (q + lam)) ^ 2 * (s₂ - s₁) / ((a * (q + lam) + s₁) * (a * (q + lam) + s₂)) by
    field_simp; ring]
  have hsdiff : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs; positivity

/-- Joint coordinate-wise monotonicity of `harmonicCore a lam` on the nonnegative orthant. -/
theorem harmonicCore_le_harmonicCore {a lam q₁ q₂ s₁ s₂ : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    harmonicCore a lam q₁ s₁ ≤ harmonicCore a lam q₂ s₂ :=
  (harmonicCore_mono_left ha hlam hs₁ hq₁ (hq₁.trans hq) hq).trans
    (harmonicCore_mono_right ha hlam (hq₁.trans hq) hs₁ (hs₁.trans hs) hs)

/-- `harmonicCore a lam` is jointly concave on `Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)` whenever
`0 < a` and `0 < lam`. -/
theorem concaveOn_harmonicCore {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ harmonicCore a lam p.1 p.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun p hp q hq θ₁ θ₂ hθ₁ hθ₂ hθsum ↦ ?_⟩
  have hp1' : 0 ≤ p.1 := hp.1; have hp2' : 0 ≤ p.2 := hp.2
  have hq1' : 0 ≤ q.1 := hq.1; have hq2' : 0 ≤ q.2 := hq.2
  have hθ2 : θ₂ = 1 - θ₁ := by linarith
  subst hθ2
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    harmonicCore_eq_div]
  let x₁ := a * (p.1 + lam); let x₂ := a * (q.1 + lam)
  let d₁ := x₁ + p.2; let d₂ := x₂ + q.2
  let xb := a * (θ₁ * p.1 + (1 - θ₁) * q.1 + lam); let sb := θ₁ * p.2 + (1 - θ₁) * q.2
  let db := xb + sb
  have hxb : xb = θ₁ * x₁ + (1 - θ₁) * x₂ := by dsimp [xb, x₁, x₂]; ring
  have hd₁ : 0 < d₁ := by dsimp [d₁, x₁]; positivity
  have hd₂ : 0 < d₂ := by dsimp [d₂, x₂]; positivity
  have hdb : 0 < db := by dsimp [db, xb, sb]; positivity
  have hgap :
      xb * sb / db - (θ₁ * (x₁ * p.2 / d₁) + (1 - θ₁) * (x₂ * q.2 / d₂)) =
        θ₁ * (1 - θ₁) * (x₁ * q.2 - x₂ * p.2) ^ 2 / (d₁ * d₂ * db) := by
    field_simp; dsimp [d₁, d₂, db, sb]; rw [hxb]; ring
  have hgap_nonneg : 0 ≤ θ₁ * (1 - θ₁) * (x₁ * q.2 - x₂ * p.2) ^ 2 / (d₁ * d₂ * db) := by
    positivity
  rw [← hgap] at hgap_nonneg
  change θ₁ * (x₁ * p.2 / d₁) + (1 - θ₁) * (x₂ * q.2 / d₂) ≤ xb * sb / db; linarith

/-- Partial derivative of `harmonicCore a lam · s` at `q ≥ 0`. -/
theorem hasDerivAt_harmonicCore_left {a lam q s : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hs : 0 ≤ s) :
    HasDerivAt (fun q' ↦ harmonicCore a lam q' s) (a * s ^ 2 / (a * (q + lam) + s) ^ 2) q := by
  have heq : (fun q' ↦ harmonicCore a lam q' s) =
      fun q' ↦ a * (q' + lam) * s / (a * (q' + lam) + s) :=
    funext fun q' ↦ harmonicCore_eq_div a lam q' s
  rw [heq]
  have hnum := (((hasDerivAt_id' q).add_const lam).const_mul a).mul_const s
  have hden := (((hasDerivAt_id' q).add_const lam).const_mul a).add_const s
  exact (hnum.div hden (by positivity : a * (q + lam) + s ≠ 0)).congr_deriv (by ring)

/-- Partial derivative of `harmonicCore a lam q ·` at `s ≥ 0`. -/
theorem hasDerivAt_harmonicCore_right {a lam q s : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hs : 0 ≤ s) :
    HasDerivAt (fun s' ↦ harmonicCore a lam q s')
      ((a * (q + lam)) ^ 2 / (a * (q + lam) + s) ^ 2) s := by
  have heq : (fun s' ↦ harmonicCore a lam q s') =
      fun s' ↦ a * (q + lam) * s' / (a * (q + lam) + s') :=
    funext fun s' ↦ harmonicCore_eq_div a lam q s'
  rw [heq]
  have hnum := (hasDerivAt_id' s).const_mul (a * (q + lam))
  have hden := (hasDerivAt_id' s).const_add (a * (q + lam))
  exact (hnum.div hden (by positivity : a * (q + lam) + s ≠ 0)).congr_deriv (by ring)

/-- Forward difference of `harmonicCore a lam` in the first coordinate `q`. -/
theorem harmonicCore_step_left {a lam q s : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hs : 0 ≤ s) :
    harmonicCore a lam (q + 1) s - harmonicCore a lam q s =
      ((a * (q + lam) + s) / (a * (q + lam) + s + a)) *
        (a * s ^ 2 / (a * (q + lam) + s) ^ 2) := by
  rw [harmonicCore_eq_div, harmonicCore_eq_div]
  have hd0 : 0 < a * (q + lam) + s := by positivity
  have hd1 : 0 < a * (q + 1 + lam) + s := by positivity
  have hda : 0 < a * (q + lam) + s + a := by positivity
  field_simp; ring

/-- Forward difference of `harmonicCore a lam` in the second coordinate `s`. -/
theorem harmonicCore_step_right {a lam q s : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hs : 0 ≤ s) :
    harmonicCore a lam q (s + 1) - harmonicCore a lam q s =
      ((a * (q + lam) + s) / (a * (q + lam) + s + 1)) *
        ((a * (q + lam)) ^ 2 / (a * (q + lam) + s) ^ 2) := by
  rw [harmonicCore_eq_div, harmonicCore_eq_div]
  have hd0 : 0 < a * (q + lam) + s := by positivity
  have hd1 : 0 < a * (q + lam) + (s + 1) := by positivity
  have hda : 0 < a * (q + lam) + s + 1 := by positivity
  field_simp; ring

end HarmonicCoreContinuous

/-! ### C. Monotonicity and Weak Submodularity of `harmonicSetFn` -/

section HarmonicSetFnWeakSubmodularity

/-- `harmonicSetFn` vanishes on the empty set. -/
theorem harmonicSetFn_empty {U : Type*} [DecidableEq U] (G E : Finset U) (a lam : ℝ) :
    harmonicSetFn G E a lam ∅ = 0 := by simp [harmonicSetFn_apply]

/-- `harmonicSetFn G E a lam` is monotone whenever `0 < a` and `0 < lam`. -/
theorem harmonicSetFn_mono {U : Type*} [DecidableEq U] (G E : Finset U) {a lam : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) : Monotone (harmonicSetFn G E a lam) := by
  intro A C hAC
  simp only [harmonicSetFn_apply]
  exact harmonicCore_le_harmonicCore ha hlam (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hAC)))
    (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hAC)))

private lemma card_inter_eq_add_sdiff {U : Type*} [DecidableEq U] {A C : Finset U}
    (hAC : A ⊆ C) (B : Finset U) :
    (C ∩ B).card = (A ∩ B).card + ((C \ A) ∩ B).card := by
  have hsplit : C ∩ B = (A ∩ B) ∪ ((C \ A) ∩ B) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxC, hxB⟩; by_cases hxA : x ∈ A
      exacts [Or.inl ⟨hxA, hxB⟩, Or.inr ⟨⟨hxC, hxA⟩, hxB⟩]
    · rintro (⟨hxA, hxB⟩ | ⟨⟨hxC, _⟩, hxB⟩); exacts [⟨hAC hxA, hxB⟩, ⟨hxC, hxB⟩]
  have hdisj : Disjoint (A ∩ B) ((C \ A) ∩ B) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2
      (Finset.mem_inter.mp hx1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

private lemma harmonicCore_sub_le_linear {a lam q s u v : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    harmonicCore a lam (q + u) (s + v) - harmonicCore a lam q s ≤
      u * (a * s ^ 2 / (a * (q + lam) + s) ^ 2) +
        v * ((a * (q + lam)) ^ 2 / (a * (q + lam) + s) ^ 2) := by
  rw [harmonicCore_eq_div, harmonicCore_eq_div]
  have hd0 : 0 < a * (q + lam) + s := by positivity
  have hduv : 0 < a * (q + u + lam) + (s + v) := by positivity
  have hnonneg :
      0 ≤ (a * u * s - v * (a * (q + lam))) ^ 2 /
        ((a * (q + lam) + s) ^ 2 * (a * (q + u + lam) + (s + v))) := by positivity
  rw [← show (u * (a * s ^ 2 / (a * (q + lam) + s) ^ 2) +
        v * ((a * (q + lam)) ^ 2 / (a * (q + lam) + s) ^ 2)) -
      (a * (q + u + lam) * (s + v) / (a * (q + u + lam) + (s + v)) -
        a * (q + lam) * s / (a * (q + lam) + s)) =
      (a * u * s - v * (a * (q + lam))) ^ 2 /
        ((a * (q + lam) + s) ^ 2 * (a * (q + u + lam) + (s + v))) by field_simp; ring] at hnonneg
  linarith

/-- For `1 ≤ a`, `0 < lam`, and disjoint finite subsets `G` and `E`, `harmonicSetFn G E a lam` is
`(lam / (1 + lam))`-weakly submodular. -/
theorem isWeaklySubmodular_harmonicSetFn {U : Type*} [DecidableEq U] {G E : Finset U}
    {a lam : ℝ} (ha : 1 ≤ a) (hlam : 0 < lam) (hdisj : Disjoint G E) :
    IsWeaklySubmodular (harmonicSetFn G E a lam) (lam / (1 + lam)) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  intro A C hAC
  let q := (A ∩ G).card; let s := (A ∩ E).card
  let u := ((C \ A) ∩ G).card; let v := ((C \ A) ∩ E).card
  have hmr_G : ∀ e ∈ (C \ A) ∩ G, marginalReturn (harmonicSetFn G E a lam) e A =
      harmonicCore a lam ((q : ℝ) + 1) s - harmonicCore a lam q s := by
    intro e he; simp only [Finset.mem_inter, Finset.mem_sdiff] at he
    rw [marginalReturn_def, harmonicSetFn_apply, harmonicSetFn_apply,
      Finset.insert_inter_of_mem he.2,
      Finset.insert_inter_of_notMem (Finset.disjoint_left.mp hdisj he.2),
      Finset.card_insert_of_notMem (by simp [he.1.2]), Nat.cast_add, Nat.cast_one]
  have hmr_E : ∀ e ∈ (C \ A) ∩ E, marginalReturn (harmonicSetFn G E a lam) e A =
      harmonicCore a lam q ((s : ℝ) + 1) - harmonicCore a lam q s := by
    intro e he; simp only [Finset.mem_inter, Finset.mem_sdiff] at he
    rw [marginalReturn_def, harmonicSetFn_apply, harmonicSetFn_apply,
      Finset.insert_inter_of_notMem (Finset.disjoint_right.mp hdisj he.2),
      Finset.insert_inter_of_mem he.2,
      Finset.card_insert_of_notMem (by simp [he.1.2]), Nat.cast_add, Nat.cast_one]
  have hsum_ge :
      (u : ℝ) * (harmonicCore a lam ((q : ℝ) + 1) s - harmonicCore a lam q s) +
          (v : ℝ) * (harmonicCore a lam q ((s : ℝ) + 1) - harmonicCore a lam q s) ≤
        ∑ e ∈ C \ A, marginalReturn (harmonicSetFn G E a lam) e A := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hmr_G,
      ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hmr_E,
      ← Finset.sum_union (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      fun e _ _ ↦ (harmonicSetFn_mono G E ha_pos hlam).marginalReturn_nonneg e A
  let D : ℝ := a * ((q : ℝ) + lam) + (s : ℝ)
  have hD_ge_alam : a * lam ≤ D := by
    dsimp [D]; nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) s]
  have hD_pos : 0 < D := lt_of_lt_of_le hlam ((le_mul_of_one_le_left hlam.le ha).trans hD_ge_alam)
  have h1lam_pos : 0 < 1 + lam := by positivity
  have hstep_q : (lam / (1 + lam)) * (a * (s : ℝ) ^ 2 / D ^ 2) ≤
      harmonicCore a lam ((q : ℝ) + 1) s - harmonicCore a lam q s := by
    have hratio : lam / (1 + lam) ≤ D / (D + a) := by
      rw [div_le_div_iff₀ h1lam_pos (by positivity : 0 < D + a)]; nlinarith
    rw [harmonicCore_step_left ha_pos hlam (Nat.cast_nonneg q) (Nat.cast_nonneg s)]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  have hstep_s : (lam / (1 + lam)) * ((a * ((q : ℝ) + lam)) ^ 2 / D ^ 2) ≤
      harmonicCore a lam q ((s : ℝ) + 1) - harmonicCore a lam q s := by
    have hratio : lam / (1 + lam) ≤ D / (D + 1) := by
      rw [div_le_div_iff₀ h1lam_pos (by positivity : 0 < D + 1)]; nlinarith
    rw [harmonicCore_step_right ha_pos hlam (Nat.cast_nonneg q) (Nat.cast_nonneg s)]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  have htang := harmonicCore_sub_le_linear ha_pos hlam (Nat.cast_nonneg q) (Nat.cast_nonneg s)
    (Nat.cast_nonneg u) (Nat.cast_nonneg v)
  have hdiff_eq : harmonicSetFn G E a lam C - harmonicSetFn G E a lam A =
      harmonicCore a lam ((q : ℝ) + u) ((s : ℝ) + v) - harmonicCore a lam q s := by
    simp only [harmonicSetFn_apply, card_inter_eq_add_sdiff hAC G, card_inter_eq_add_sdiff hAC E,
      Nat.cast_add]; rfl
  calc
    (lam / (1 + lam)) * (harmonicSetFn G E a lam C - harmonicSetFn G E a lam A)
        = (lam / (1 + lam)) *
            (harmonicCore a lam ((q : ℝ) + u) ((s : ℝ) + v) - harmonicCore a lam q s) := by
          rw [hdiff_eq]
    _ ≤ (lam / (1 + lam)) * ((u : ℝ) * (a * (s : ℝ) ^ 2 / D ^ 2) +
          (v : ℝ) * ((a * ((q : ℝ) + lam)) ^ 2 / D ^ 2)) :=
        mul_le_mul_of_nonneg_left htang (by positivity)
    _ = (u : ℝ) * ((lam / (1 + lam)) * (a * (s : ℝ) ^ 2 / D ^ 2)) +
          (v : ℝ) * ((lam / (1 + lam)) * ((a * ((q : ℝ) + lam)) ^ 2 / D ^ 2)) := by ring
    _ ≤ (u : ℝ) * (harmonicCore a lam ((q : ℝ) + 1) s - harmonicCore a lam q s) +
          (v : ℝ) * (harmonicCore a lam q ((s : ℝ) + 1) - harmonicCore a lam q s) :=
        add_le_add (mul_le_mul_of_nonneg_left hstep_q (Nat.cast_nonneg u))
          (mul_le_mul_of_nonneg_left hstep_s (Nat.cast_nonneg v))
    _ ≤ ∑ e ∈ C \ A, marginalReturn (harmonicSetFn G E a lam) e A := hsum_ge

end HarmonicSetFnWeakSubmodularity

/-! ### D. Harmonic-Core Upper Bounds on `greedyApproxRatio` -/

section HarmonicUpperBound

/-- Upper-bound term `((2k + λ) / (k + λ)) * (k / (r - k) + λ / (k + λ))` with `λ = γ / (1 - γ)`
arising from the harmonic-core partition-matroid construction. -/
noncomputable def harmonicUpperTerm (γ : ℝ) (r k : ℕ) : ℝ :=
  let lam := γ / (1 - γ)
  ((2 * (k : ℝ) + lam) / ((k : ℝ) + lam)) *
    ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam))

/-- Definitional equality for `harmonicUpperTerm`. -/
theorem harmonicUpperTerm_def (γ : ℝ) (r k : ℕ) :
    harmonicUpperTerm γ r k =
      ((2 * (k : ℝ) + γ / (1 - γ)) / ((k : ℝ) + γ / (1 - γ))) *
        ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + (γ / (1 - γ)) / ((k : ℝ) + γ / (1 - γ))) := rfl

/-- For `0 < γ < 1` and any integer `k` with `1 ≤ k ≤ r / 2`, the harmonic-core partition-matroid
instance upper-bounds `greedyApproxRatio γ r` by `harmonicUpperTerm γ r k`. -/
theorem greedyApproxRatio_le_harmonic_of_le {γ : ℝ} {r k : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ r / 2) :
    greedyApproxRatio γ r ≤ harmonicUpperTerm γ r k := by
  let N : ℕ := r - k
  have hkN : k ≤ N := by omega
  have hkN_add : k + N = r := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (hk1.trans hkN)
  let a : ℝ := (N : ℝ) / (k : ℝ)
  have ha : 1 ≤ a := (one_le_div hk_pos).mpr (Nat.cast_le.mpr hkN)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  let lam : ℝ := γ / (1 - γ)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlam : 0 < lam := div_pos hγ0 h1γ_pos
  have hgam_eq : lam / (1 + lam) = γ := by dsimp [lam]; field_simp; ring
  let H : ℕ → ℕ → ℝ := fun q s ↦ harmonicCore a lam q s
  have h01 : H 0 1 < 1 := by
    dsimp [H]; rw [harmonicCore_eq_div]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_one]
    rw [div_lt_one (by positivity : 0 < a * lam + 1)]; linarith
  have hH_eq :
      templateObj k N 1 H =
        fun S ↦ harmonicSetFn (goodSet k N) (auxSet k N) a lam S +
          1 * ((S ∩ badSet k N).card : ℝ) := by
    ext S; simp only [templateObj_apply, harmonicSetFn_apply, H]; ring
  have hmono : Monotone (templateObj k N 1 H) := by
    rw [hH_eq]; intro A C hAC
    exact add_le_add (harmonicSetFn_mono (goodSet k N) (auxSet k N) ha_pos hlam hAC)
      (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hAC))) zero_le_one)
  have hws : IsWeaklySubmodular (templateObj k N 1 H) γ := by
    rw [hH_eq]
    have hws_H : IsWeaklySubmodular (harmonicSetFn (goodSet k N) (auxSet k N) a lam) γ := by
      rw [← hgam_eq]; exact isWeaklySubmodular_harmonicSetFn ha hlam (disjoint_goodSet_auxSet k N)
    exact hws_H.add_nonneg_card_inter zero_le_one hγ1.le (badSet k N)
  have hHpos : 0 < H k N := by dsimp [H]; rw [harmonicCore_eq_div]; positivity
  have hbound := greedyApproxRatio_le_of_templateObj zero_lt_one (by simp [H]) (by simp [H])
    h01 hmono hws hHpos
  rw [hkN_add] at hbound
  have hratio_eq : (1 * (k : ℝ) + H 0 N) / H k N = harmonicUpperTerm γ r k := by
    dsimp [H]; rw [harmonicCore_eq_div, harmonicCore_eq_div, harmonicUpperTerm_def]
    rw [show (r : ℝ) - (k : ℝ) = (N : ℝ) by dsimp [N]; rw [Nat.cast_sub (by omega)]]; dsimp [a, lam]
    have h1 : 0 < (N : ℝ) / (k : ℝ) * (0 + γ / (1 - γ)) + (N : ℝ) := by positivity
    have h2 : 0 < (N : ℝ) / (k : ℝ) * ((k : ℝ) + γ / (1 - γ)) + (N : ℝ) := by positivity
    have h3 : 0 < (k : ℝ) + γ / (1 - γ) := by positivity
    field_simp; ring
  rwa [hratio_eq] at hbound

/-- **Harmonic-Mean Upper Bound**: for `0 < γ < 1` and `2 ≤ r`, `greedyApproxRatio γ r` is bounded
above by the minimum of `harmonicUpperTerm γ r k` over `1 ≤ k ≤ r / 2`. -/
theorem greedyApproxRatio_le_harmonic_min {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤
      (Finset.Icc 1 (r / 2)).inf'
        (Finset.nonempty_Icc.mpr ((Nat.le_div_iff_mul_le zero_lt_two).mpr hr))
        (harmonicUpperTerm γ r) := by
  refine Finset.le_inf' _ _ fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
  exact greedyApproxRatio_le_harmonic_of_le hγ0 hγ1 hk1 hk2

/-- **Harmonic-Mean `O_γ(r^(-1/2))` Rate**: for every `0 < γ < 1` and `2 ≤ r`,
`greedyApproxRatio γ r ≤ (1 / Real.sqrt r) * max (8 * Real.sqrt (γ / (1 - γ)))
(2 * Real.sqrt ((1 - γ) / γ))`. -/
theorem greedyApproxRatio_le_harmonic_rate {γ : ℝ} {r : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤
      (1 / Real.sqrt r) *
        max (8 * Real.sqrt (γ / (1 - γ))) (2 * Real.sqrt ((1 - γ) / γ)) := by
  let lam : ℝ := γ / (1 - γ)
  have hlam : 0 < lam := div_pos hγ0 (sub_pos.mpr hγ1)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsqlam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hinv_lam : (1 - γ) / γ = lam⁻¹ := by dsimp [lam]; field_simp
  rw [hinv_lam, Real.sqrt_inv]
  by_cases h1 : lam * (r : ℝ) < 4
  · have hprod_pos : 0 < lam * (r : ℝ) := mul_pos hlam hr_pos
    have hsqrt_lt : Real.sqrt (lam * (r : ℝ)) < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt hprod_pos.le (by linarith)
    have hge_one : 1 ≤ (1 / Real.sqrt r) * (2 * (Real.sqrt lam)⁻¹) := by
      rw [show (1 / Real.sqrt r) * (2 * (Real.sqrt lam)⁻¹) = 2 / Real.sqrt (lam * (r : ℝ)) by
        rw [Real.sqrt_mul hlam.le r]; field_simp]
      exact (one_le_div (Real.sqrt_pos.mpr hprod_pos)).mpr hsqrt_lt.le
    exact (greedyApproxRatio_le_one γ r).trans
      (hge_one.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  · by_cases h2 : (r : ℝ) < 4 * lam
    · have hsqrt_lt : Real.sqrt r < 2 * Real.sqrt lam := by
        have h4 := Real.sqrt_lt_sqrt hr_pos.le h2
        rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          at h4
      have h1' : 1 ≤ (1 / Real.sqrt r) * (2 * Real.sqrt lam) := by
        rw [one_div, inv_mul_eq_div]; exact (one_le_div hsqr_pos).mpr hsqrt_lt.le
      have hge_one : 1 ≤ (1 / Real.sqrt r) * (8 * Real.sqrt lam) :=
        h1'.trans (mul_le_mul_of_nonneg_left (by linarith [hsqlam_pos]) (by positivity))
      exact (greedyApproxRatio_le_one γ r).trans
        (hge_one.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    · push Not at h1 h2
      let k : ℕ := Nat.floor (Real.sqrt (lam * (r : ℝ)))
      have hsq_ge2 : 2 ≤ Real.sqrt (lam * (r : ℝ)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
      have hk2_nat : 2 ≤ k := Nat.le_floor hsq_ge2
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (lam * (r : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
      have hsqrt_lt_k1 : Real.sqrt (lam * (r : ℝ)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_ge2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2_nat
      have hhalf_sqrt_le_k : Real.sqrt (lam * (r : ℝ)) / 2 ≤ (k : ℝ) := by linarith
      have hsqrt_le_half_r : Real.sqrt (lam * (r : ℝ)) ≤ (r : ℝ) / 2 := by
        have hlamr : lam * (r : ℝ) ≤ ((r : ℝ) / 2) ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt hlamr).trans_eq (Real.sqrt_sq (by positivity))
      have h2k_le_r : 2 * k ≤ r := by
        exact_mod_cast (by linarith [hk_le_sqrt, hsqrt_le_half_r] : (2 * k : ℝ) ≤ (r : ℝ))
      have hk2 : k ≤ r / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
      have hupper := greedyApproxRatio_le_harmonic_of_le hγ0 hγ1 hk1 hk2
      have hr_sub_ge : (r : ℝ) / 2 ≤ (r : ℝ) - (k : ℝ) := by linarith [hk_le_sqrt, hsqrt_le_half_r]
      have hfac1 : (2 * (k : ℝ) + lam) / ((k : ℝ) + lam) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hterm1 : (k : ℝ) / ((r : ℝ) - (k : ℝ)) ≤ 2 * Real.sqrt lam / Real.sqrt r := by
        have h1' := div_le_div_of_nonneg_left hk_pos.le (by positivity) hr_sub_ge
        have h2' := div_le_div_of_nonneg_right hk_le_sqrt (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
        have h3' : Real.sqrt (lam * (r : ℝ)) / ((r : ℝ) / 2) = 2 * Real.sqrt lam / Real.sqrt r := by
          rw [Real.sqrt_mul hlam.le r]; field_simp; rw [Real.sq_sqrt hr_pos.le]
        exact h1'.trans (h2'.trans_eq h3')
      have hterm2 : lam / ((k : ℝ) + lam) ≤ 2 * Real.sqrt lam / Real.sqrt r := by
        have h1' := div_le_div_of_nonneg_left hlam.le hk_pos (by linarith : (k : ℝ) ≤ (k : ℝ) + lam)
        have hsq_pos : 0 < Real.sqrt (lam * (r : ℝ)) := lt_of_lt_of_le (by norm_num) hsq_ge2
        have h2' := div_le_div_of_nonneg_left hlam.le (by positivity) hhalf_sqrt_le_k
        have h3' : lam / (Real.sqrt (lam * (r : ℝ)) / 2) = 2 * Real.sqrt lam / Real.sqrt r := by
          rw [Real.sqrt_mul hlam.le r]; field_simp; rw [Real.sq_sqrt hlam.le]
        exact h1'.trans (h2'.trans_eq h3')
      have hsum_le : (k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam) ≤
          4 * Real.sqrt lam / Real.sqrt r := (add_le_add hterm1 hterm2).trans_eq (by ring)
      have hsum_nonneg : 0 ≤ (k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam) := by
        have : 0 < (r : ℝ) - (k : ℝ) := by linarith
        positivity
      have hterm_le : harmonicUpperTerm γ r k ≤ (1 / Real.sqrt r) * (8 * Real.sqrt lam) := by
        rw [harmonicUpperTerm_def]
        calc ((2 * (k : ℝ) + lam) / ((k : ℝ) + lam)) *
              ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam))
            ≤ 2 * ((k : ℝ) / ((r : ℝ) - (k : ℝ)) + lam / ((k : ℝ) + lam)) :=
              mul_le_mul_of_nonneg_right hfac1 hsum_nonneg
          _ ≤ 2 * (4 * Real.sqrt lam / Real.sqrt r) :=
              mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ = (1 / Real.sqrt r) * (8 * Real.sqrt lam) := by ring
      exact hupper.trans
        (hterm_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))

end HarmonicUpperBound

/-! ### E. Submodular Endpoint (`γ ≤ 1`) -/

section SubmodularEndpoint

/-- Submodular endpoint: for every `r ≥ 2`, `greedyApproxRatio 1 r ≤ 1 / 2`. -/
theorem greedyApproxRatio_one_le_half {r : ℕ} (hr : 2 ≤ r) :
    greedyApproxRatio 1 r ≤ 1 / 2 := by
  classical
  let N : ℕ := r - 1
  have hN1 : 1 ≤ N := by omega
  have h1N : 1 + N = r := by omega
  let M := badGoodPartitionMatroid 1 N; let C := badSet 1 N ∪ auxSet 1 N
  let f : Finset (UpperGround 1 N) → ℝ := fun S ↦
    (if Sum.inl (0 : Fin 1) ∈ S then 1 else 0) + (if (S ∩ C).Nonempty then 1 else 0)
  have hf_sub : TauCeti.IsSubmodular f := by
    refine TauCeti.IsSubmodular.add ?_ ?_
    · rw [TauCeti.isSubmodular_def]; intro A B
      by_cases hA : Sum.inl (0 : Fin 1) ∈ A <;> by_cases hB : Sum.inl (0 : Fin 1) ∈ B <;>
        simp [hA, hB]
    · rw [TauCeti.isSubmodular_def]; intro A B
      have hu : ((A ⊔ B) ∩ C).Nonempty ↔ (A ∩ C).Nonempty ∨ (B ∩ C).Nonempty := by
        rw [Finset.union_inter_distrib_right, Finset.union_nonempty]
      have hi : (A ∩ (B ∩ C)).Nonempty → (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty := by
        rintro ⟨x, hx⟩; rw [Finset.mem_inter, Finset.mem_inter] at hx
        exact ⟨⟨x, Finset.mem_inter.mpr ⟨hx.1, hx.2.2⟩⟩, ⟨x, Finset.mem_inter.mpr ⟨hx.2.1, hx.2.2⟩⟩⟩
      by_cases hA : (A ∩ C).Nonempty <;> by_cases hB : (B ∩ C).Nonempty
      · have h1 : (if ((A ⊔ B) ∩ C).Nonempty then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h2 : (if ((A ⊓ B) ∩ C).Nonempty then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        simp only [hA, hB, ↓reduceIte]; linarith
      · simp [hA, hB, hu.mpr (Or.inl hA), show ¬ (A ∩ (B ∩ C)).Nonempty from fun h ↦ hB (hi h).2]
      · simp [hA, hB, hu.mpr (Or.inr hB), show ¬ (A ∩ (B ∩ C)).Nonempty from fun h ↦ hA (hi h).1]
      · have hu' : ¬ ((A ⊔ B) ∩ C).Nonempty := by rw [hu]; rintro (h | h) <;> contradiction
        simp [hA, hB, hu', show ¬ (A ∩ (B ∩ C)).Nonempty from fun h ↦ hA (hi h).1]
  have hf_ws : IsWeaklySubmodular f 1 := isWeaklySubmodular_one_of_isSubmodular hf_sub
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := by
    intro A B hAB; refine add_le_add ?_ ?_
    · split_ifs with hA hB; exacts [le_rfl, absurd (hAB hA) hB, by norm_num, le_rfl]
    · split_ifs with hA hB
      · exact le_rfl
      · exact absurd (hA.mono (Finset.inter_subset_inter_right hAB)) hB
      · norm_num
      · exact le_rfl
  let Bstar : Finset (UpperGround 1 N) := goodSet 1 N ∪ auxSet 1 N
  have hf_Bstar : f Bstar = 2 := by
    have h2 : (Bstar ∩ C).Nonempty :=
      ⟨Sum.inr (Sum.inr ⟨0, hN1⟩), Finset.mem_inter.mpr ⟨by simp [Bstar], by simp [C]⟩⟩
    simp [f, show Sum.inl (0 : Fin 1) ∈ Bstar by simp [Bstar], h2]; norm_num
  have hopt_eq : matroidOpt M f = 2 := by
    refine le_antisymm ?_ (hf_Bstar ▸ le_matroidOpt_of_indep
      (badGoodPartitionMatroid_indep_goodSet_union_auxSet 1 N))
    obtain ⟨T, _, hT⟩ := exists_indep_eq_matroidOpt M f
    rw [← hT]; dsimp [f]; split_ifs <;> norm_num
  have hopt_pos : 0 < matroidOpt M f := by rw [hopt_eq]; norm_num
  let b₀ : UpperGround 1 N := Sum.inr (Sum.inl 0)
  let elem : ℕ → UpperGround 1 N := fun t ↦
    if t = 0 then b₀ else if h : t - 1 < N then Sum.inr (Sum.inr ⟨t - 1, h⟩) else b₀
  let S : ℕ → Finset (UpperGround 1 N) := fun t ↦ (Finset.range t).image elem
  have hS_no_good : ∀ t, Sum.inl (0 : Fin 1) ∉ S t := fun t hx ↦ by
    simp only [S, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, _, hi⟩; dsimp [elem, b₀] at hi; split_ifs at hi
  have hf_val_one : ∀ T : Finset (UpperGround 1 N),
      Sum.inl (0 : Fin 1) ∉ T → b₀ ∈ T → f T = 1 := fun T hg hb ↦ by
    simp [f, hg, show (T ∩ C).Nonempty from ⟨b₀, Finset.mem_inter.mpr ⟨hb, by simp [C, b₀]⟩⟩]
  have hS_greedy : IsForwardGreedySeq M f r S := by
    refine ⟨by simp [S], fun t ht1 htr ↦ ?_⟩
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have hb₀_ind : M.Indep (insert b₀ (S 0) : Set (UpperGround 1 N)) := by
        rw [badGoodPartitionMatroid_indep_iff]; intro i ⟨hg, _⟩; simp [S, b₀] at hg
      refine ⟨b₀, by simp [S], hb₀_ind, fun e _ _ ↦ ?_, by simp [S, elem]⟩
      have hS0 : S 0 = ∅ := by simp [S]
      rw [marginalReturn_def, marginalReturn_def, hS0, hf0, sub_zero, sub_zero,
        show insert e (∅ : Finset _) = {e} from rfl,
        show insert b₀ (∅ : Finset _) = {b₀} from rfl,
        hf_val_one {b₀} (by simp [b₀]) (by simp)]
      rcases e with i | (i | j)
      · have h2 : ¬ (({Sum.inl i} : Finset (UpperGround 1 N)) ∩ C).Nonempty := by
          rintro ⟨x, hx⟩; simp [C] at hx
        rw [Fin.eq_zero i] at h2 ⊢; simp [f, h2]
      · rw [hf_val_one {Sum.inr (Sum.inl i)} (by simp) (by simp [b₀, Fin.eq_zero i])]
      · have hC : (({Sum.inr (Sum.inr j)} : Finset (UpperGround 1 N)) ∩ C).Nonempty :=
          ⟨Sum.inr (Sum.inr j), Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, by simp [C]⟩⟩
        simp [f, hC]
    · obtain ⟨m, hm_eq⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
      subst hm_eq; have hmN : m < N := by omega
      rw [show m + 2 - 1 = m + 1 by omega]
      let s : UpperGround 1 N := elem (m + 1)
      have hs_not : s ∉ S (m + 1) := by
        intro hmem; simp only [S, Finset.mem_image, Finset.mem_range] at hmem
        rcases hmem with ⟨i, hi, heq⟩
        rw [show s = Sum.inr (Sum.inr ⟨m, hmN⟩) by simp [s, elem, hmN]] at heq
        by_cases hi0 : i = 0
        · subst hi0; simp [elem, b₀] at heq
        · have hi_sub : i - 1 < N := by omega
          simp only [elem, hi0, ↓reduceDIte, hi_sub] at heq
          have hidx := Fin.mk.inj (Sum.inr_injective (Sum.inr_injective heq)); omega
      have hS_next : S (m + 2) = insert s (S (m + 1)) := by simp [S, Finset.range_add_one, s]
      have hs_ind : M.Indep (insert s (S (m + 1)) : Set (UpperGround 1 N)) := by
        rw [← Finset.coe_insert, ← hS_next, badGoodPartitionMatroid_indep_iff]
        intro i ⟨hg, _⟩; exact hS_no_good (m + 2) (by rwa [Fin.eq_zero i] at hg)
      have hb₀_mem : b₀ ∈ S (m + 1) := by
        simp only [S, Finset.mem_image, Finset.mem_range]; exact ⟨0, Nat.succ_pos m, by simp [elem]⟩
      have hSt_f : f (S (m + 1)) = 1 := hf_val_one (S (m + 1)) (hS_no_good (m + 1)) hb₀_mem
      have hmr_s : marginalReturn f s (S (m + 1)) = 0 := by
        rw [marginalReturn_def, ← hS_next, hSt_f,
          hf_val_one (S (m + 2)) (hS_no_good (m + 2))
            (hS_next ▸ Finset.mem_insert_of_mem hb₀_mem), sub_self]
      refine ⟨s, hs_not, hs_ind, fun e _ he_ind ↦ ?_, hS_next⟩
      rw [hmr_s, marginalReturn_def, hSt_f]
      have he_ne_good : e ≠ Sum.inl (0 : Fin 1) := by
        intro heq; subst heq; rw [badGoodPartitionMatroid_indep_iff] at he_ind
        exact he_ind 0 ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hb₀_mem)⟩
      have hng : Sum.inl (0 : Fin 1) ∉ insert e (S (m + 1)) := by
        rw [Finset.mem_insert]; rintro (rfl | hm)
        exacts [he_ne_good rfl, hS_no_good (m + 1) hm]
      rw [hf_val_one (insert e (S (m + 1))) hng (Finset.mem_insert_of_mem hb₀_mem), sub_self]
  have hf_Sr : f (S r) = 1 :=
    hf_val_one (S r) (hS_no_good r) (by
      simp only [S, Finset.mem_image, Finset.mem_range]; exact ⟨0, by omega, by simp [elem]⟩)
  have hrM : M.rank = r := by rw [badGoodPartitionMatroid_rank, h1N]
  have hmem : f (S r) / matroidOpt M f ∈ greedyRatioSet 1 r :=
    ⟨UpperGround 1 N, inferInstance, inferInstance, M, f, S,
      badGoodPartitionMatroid_ground 1 N, hrM, hf0, hf_mono, hf_ws, hopt_pos, hS_greedy, rfl⟩
  have hle := greedyApproxRatio_le_of_mem hmem
  rwa [hf_Sr, hopt_eq] at hle

/-- Universal `1 / 2` upper bound: for every `γ ≤ 1` and `r ≥ 2`,
`greedyApproxRatio γ r ≤ 1 / 2`. -/
theorem greedyApproxRatio_le_half {γ : ℝ} {r : ℕ} (hγ : γ ≤ 1) (hr : 2 ≤ r) :
    greedyApproxRatio γ r ≤ 1 / 2 :=
  (greedyApproxRatio_mono hγ le_rfl (by omega : 1 ≤ r)).trans (greedyApproxRatio_one_le_half hr)

end SubmodularEndpoint

/-! ### F. Concrete Non-Submodular Witness in `greedyRatioSet (1 / 2) 2` -/

section HarmonicWitness

open scoped Function

/-- Concrete non-submodular harmonic-core instance in `greedyRatioSet (1 / 2) 2` achieving
approximation ratio `≤ 5 / 6`. -/
theorem exists_harmonic_nonSubmodular_mem_greedyRatioSet :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (M : Matroid U)
      (f : Finset U → ℝ) (S : ℕ → Finset U),
        M.E = Set.univ ∧ M.rank = 2 ∧ f ∅ = 0 ∧ Monotone f ∧
        IsWeaklySubmodular f (1 / 2) ∧ ¬ TauCeti.IsSubmodular f ∧
        0 < matroidOpt M f ∧ IsForwardGreedySeq M f 2 S ∧
        f (S 2) / matroidOpt M f ∈ greedyRatioSet (1 / 2) 2 ∧
        f (S 2) / matroidOpt M f ≤ 5 / 6 := by
  let blocks : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {2}
  have hdisj_blocks : Pairwise (Disjoint on blocks) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [blocks, Set.disjoint_left]
  let M : Matroid (Fin 3) := Matroid.partitionMatroid Set.univ blocks (fun _ ↦ 1) hdisj_blocks
  have hE : M.E = Set.univ := rfl
  have hM_indep_iff : ∀ I : Set (Fin 3), M.Indep I ↔ ¬ ((0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ I) := by
    intro I
    have hcov : Set.univ ⊆ ⋃ i : Fin 2, blocks i := fun x _ ↦ by
      fin_cases x <;> [exact Set.mem_iUnion.mpr ⟨0, by simp [blocks]⟩;
        exact Set.mem_iUnion.mpr ⟨0, by simp [blocks]⟩;
        exact Set.mem_iUnion.mpr ⟨1, by simp [blocks]⟩]
    dsimp only [M]
    rw [Matroid.partitionMatroid_indep_iff_of_subset hcov, and_iff_right (Set.subset_univ I)]
    constructor
    · intro hcap ⟨h0, h1⟩
      have hle := hcap 0; simp only [blocks, Nat.cast_one, Set.encard_le_one_iff] at hle
      exact absurd (hle 0 1 ⟨h0, Set.mem_insert _ _⟩ ⟨h1, Set.mem_insert_of_mem _ rfl⟩) (by simp)
    · intro hpair i; fin_cases i
      · simp only [blocks, Nat.cast_one, Set.encard_le_one_iff]
        intro x y ⟨hxI, hxB⟩ ⟨hyI, hyB⟩
        rcases hxB with rfl | rfl <;> rcases hyB with rfl | rfl <;> tauto
      · simp only [blocks, Fin.isValue, Nat.cast_one]
        exact (Set.encard_le_encard Set.inter_subset_right).trans (by simp)
  have hrM : M.rank = 2 := by
    refine le_antisymm ?_ ?_
    · simpa [M] using Matroid.partitionMatroid_rank_le Set.univ blocks (fun _ ↦ 1) hdisj_blocks
    · have h12 : M.Indep (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by rw [hM_indep_iff]; simp
      have hrk := h12.rk_eq_ncard
      rw [Set.ncard_coe_finset, show ({1, 2} : Finset (Fin 3)).card = 2 by decide] at hrk
      exact hrk ▸ Matroid.rk_le_rank _ _
  let f : Finset (Fin 3) → ℝ := fun T ↦
    harmonicSetFn ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) 1 1 T +
      (5 / 9 : ℝ) * ((T ∩ ({0} : Finset (Fin 3))).card : ℝ)
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_mono : Monotone f := fun A B hAB ↦
    add_le_add (harmonicSetFn_mono {2} {1} zero_lt_one zero_lt_one hAB)
      (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hAB))) (by norm_num))
  have hf_ws : IsWeaklySubmodular f (1 / 2) := by
    have hws_H : IsWeaklySubmodular (harmonicSetFn ({2} : Finset (Fin 3)) {1} 1 1) (1 / 2) := by
      have h := isWeaklySubmodular_harmonicSetFn (le_rfl : (1 : ℝ) ≤ 1) zero_lt_one
        (by decide : Disjoint ({2} : Finset (Fin 3)) {1})
      norm_num at h; exact h
    exact hws_H.add_nonneg_card_inter (by norm_num) (by norm_num) {0}
  have hf12_val : f {1, 2} = 2 / 3 := by simp [f, harmonicCore_eq_div]; norm_num
  have hf1_val : f {1} = 1 / 2 := by simp [f, harmonicCore_eq_div]; norm_num
  have hf2_val : f {2} = 0 := by simp [f, harmonicCore_eq_div]
  have hf0_val : f {0} = 5 / 9 := by simp [f, harmonicCore_eq_div]
  have hf_not_sub : ¬ TauCeti.IsSubmodular f := fun hsub ↦ by
    have h := hsub.apply ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
    rw [show ({1} : Finset (Fin 3)) ⊔ {2} = {1, 2} from rfl,
      show ({1} : Finset (Fin 3)) ⊓ {2} = ∅ by decide, hf12_val, hf0, hf1_val, hf2_val] at h
    norm_num at h
  have hopt_eq : matroidOpt M f = 2 / 3 := by
    refine le_antisymm ?_ (hf12_val ▸ le_matroidOpt_of_indep (by rw [hM_indep_iff]; simp))
    obtain ⟨T, hTind, hTeq⟩ := exists_indep_eq_matroidOpt M f
    rw [← hTeq]; rw [hM_indep_iff] at hTind
    have hc : ∀ a : Fin 3, ((T ∩ ({a} : Finset (Fin 3))).card : ℝ) ≤ 1 := fun a ↦ by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (Finset.card_singleton a)
    by_cases h0 : (0 : Fin 3) ∈ T
    · have hi1 : T ∩ {1} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_singleton_right.mpr fun h1m ↦ hTind ⟨h0, h1m⟩)
      simp only [f, harmonicSetFn_apply, hi1, Finset.card_empty, Nat.cast_zero,
        harmonicCore_zero_right, zero_add]
      linarith [hc 0]
    · have hi0 : T ∩ {0} = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr h0)
      simp only [f, harmonicSetFn_apply, hi0, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      exact (harmonicCore_le_harmonicCore zero_lt_one zero_lt_one (Nat.cast_nonneg _) (hc 2)
        (Nat.cast_nonneg _) (hc 1)).trans_eq (by simp [harmonicCore_eq_div]; norm_num)
  have hopt_pos : 0 < matroidOpt M f := by rw [hopt_eq]; norm_num
  let S : ℕ → Finset (Fin 3) := fun t ↦ if t = 0 then ∅ else if t = 1 then {0} else {0, 2}
  have hS_greedy : IsForwardGreedySeq M f 2 S := by
    refine ⟨by simp [S], fun t ht1 htr ↦ ?_⟩
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · refine ⟨0, by simp [S], by rw [hM_indep_iff]; simp [S], fun e _ _ ↦ ?_, by simp [S]⟩
      have hS0 : S 0 = ∅ := by simp [S]
      rw [marginalReturn_def, marginalReturn_def, hS0, hf0, sub_zero, sub_zero,
        show insert e (∅ : Finset (Fin 3)) = {e} from rfl,
        show insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} from rfl, hf0_val]
      fin_cases e
      · exact hf0_val.le
      · change f {1} ≤ 5 / 9; rw [hf1_val]; norm_num
      · change f {2} ≤ 5 / 9; rw [hf2_val]; norm_num
    · refine ⟨2, by simp [S], by rw [hM_indep_iff]; simp [S], fun e he_not he_ind ↦ ?_, ?_⟩
      · have hS1 : S 1 = {0} := by simp [S]
        rw [hS1] at he_not he_ind ⊢; rw [hM_indep_iff] at he_ind
        fin_cases e
        · exact absurd (Finset.mem_singleton_self 0) he_not
        · exact absurd (by simp) he_ind
        · exact le_rfl
      · change ({0, 2} : Finset (Fin 3)) = insert 2 {0}; ext x; simp [or_comm]
  have hf_S2 : f (S 2) = 5 / 9 := by
    rw [show S 2 = {0, 2} by simp [S]]; simp [f, harmonicCore_eq_div]
  have hratio_eq : f (S 2) / matroidOpt M f = 5 / 6 := by rw [hf_S2, hopt_eq]; norm_num
  refine ⟨Fin 3, inferInstance, inferInstance, M, f, S, hE, hrM, hf0, hf_mono, hf_ws,
    hf_not_sub, hopt_pos, hS_greedy, ?_, ?_⟩
  · exact greedyApproxRatio_univ_lift hE hrM hf0 hf_mono hf_ws hopt_pos hS_greedy
  · rw [hratio_eq]

end HarmonicWitness

end Papers.arxiv_2610_26967

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. S. Behmanush, M. Küçükaslan, "A
   generalization of the Lebesgue density theorem via modulus density", arXiv:2604.13626v1,
   https://arxiv.org/abs/2604.13626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13626.DensityOperators
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Modulus-Approximately Continuous Functions

This module formalizes Section 3 (Definitions 7–8, Theorems 17–18, and Propositions 6–7) of
H. S. Behmanush and M. Küçükaslan, *A generalization of the Lebesgue density theorem via modulus
density* (`arXiv:2604.13626v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_13626.IsModulusApproxContinuousAt`,
  `Papers.arxiv_2604_13626.IsModulusApproxContinuous`: pointwise and global
  $\gamma$-approximate continuity on $\mathbb{R}$, specialization to classical approximate
  continuity when $\gamma = \mathrm{id}$, and continuity implies $\gamma$-approximate continuity.
* `Papers.arxiv_2604_13626.modulusApproxContSubmodule`: the real vector subspace
  $\mathcal{AC}_\gamma \subseteq (\mathbb{R} \to \mathbb{R})$ of $\gamma$-approximately
  continuous functions.
* `Papers.arxiv_2604_13626.IsModulusApproxContinuousOn`,
  `Papers.arxiv_2604_13626.IsBoundedModulusApproxContinuousOn`,
  `Papers.arxiv_2604_13626.boundedModulusApproxContSubmodule`,
  `Papers.arxiv_2604_13626.isClosed_boundedModulusApproxContSubmodule`,
  `Papers.arxiv_2604_13626.instCompleteSpaceBoundedModulusApproxContSubmodule`: the Banach space
  $(\mathcal{BAC}_\gamma(X), \|\cdot\|_\infty)$ realized as a closed submodule of
  `lp (fun _ : X ↦ ℝ) ⊤`.
* `Papers.arxiv_2604_13626.unboundedApproxContFun`,
  `Papers.arxiv_2604_13626.exists_unbounded_modulusApproxContinuousOn_Icc_of_conditionA`:
  construction of an unbounded $\gamma$-approximately continuous function on $[0, 1]$ whenever
  $\gamma$ satisfies Condition (A), showing that $\mathcal{AC}_\gamma([0, 1])$ is not normed by
  $\|\cdot\|_\infty$.
* `Papers.arxiv_2604_13626.isModulusApproxContinuousAt_comp`,
  `Papers.arxiv_2604_13626.isModulusApproxContinuous_comp`: stability under post-composition
  with continuous functions.

## Source correspondence

* `main.tex` (`arXiv:2604.13626v1`, Section 3):
  * Definition 7 (lines 1135–1143): `IsModulusApproxContinuousAt`, `IsModulusApproxContinuous`,
    `isModulusApproxContinuousAt_idModulus_iff`, `isModulusApproxContinuousAt_of_continuousAt`.
  * Theorem 17 (lines 1144–1189): `modulusApproxContSubmodule` and algebraic closure lemmas.
  * Definition 8 (lines 1191–1210): `IsModulusApproxContinuousOn`,
    `IsBoundedModulusApproxContinuousOn`.
  * Theorem 18 (lines 1211–1237): `boundedModulusApproxContSubmodule`,
    `isClosed_boundedModulusApproxContSubmodule`,
    `instCompleteSpaceBoundedModulusApproxContSubmodule`.
  * Proposition 6 (lines 1240–1292): `unboundedApproxContFun`,
    `exists_unbounded_modulusApproxContinuousOn_Icc_of_conditionA`.
  * Proposition 7 (lines 1293–1332): `isModulusApproxContinuousAt_comp`,
    `isModulusApproxContinuous_comp`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_13626

/-! ### Pointwise and global $\gamma$-approximate continuity on $\mathbb{R}$ -/

/-- A function `f : ℝ → ℝ` is **`γ`-approximately continuous at `x₀ : ℝ`** if there exists a
Lebesgue-measurable set `A : Set ℝ` such that `x₀` is a `γ`-density point of `A` and
`f(x) → f(x₀)` as `x → x₀` along `A`. -/
@[expose] def IsModulusApproxContinuousAt (γ : ModulusFunction) (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ A : Set ℝ, NullMeasurableSet A volume ∧ x₀ ∈ modulusDensityPoints γ A ∧
    Tendsto f (𝓝[A] x₀) (𝓝 (f x₀))

/-- Definitional unfolding of `IsModulusApproxContinuousAt`. -/
@[simp] theorem isModulusApproxContinuousAt_iff {γ : ModulusFunction} {f : ℝ → ℝ} {x₀ : ℝ} :
    IsModulusApproxContinuousAt γ f x₀ ↔
      ∃ A : Set ℝ, NullMeasurableSet A volume ∧ x₀ ∈ modulusDensityPoints γ A ∧
        Tendsto f (𝓝[A] x₀) (𝓝 (f x₀)) :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **`γ`-approximately continuous** if it is `γ`-approximately
continuous at every point `x₀ : ℝ`. -/
@[expose] def IsModulusApproxContinuous (γ : ModulusFunction) (f : ℝ → ℝ) : Prop :=
  ∀ x₀ : ℝ, IsModulusApproxContinuousAt γ f x₀

/-- Definitional unfolding of `IsModulusApproxContinuous`. -/
@[simp] theorem isModulusApproxContinuous_iff {γ : ModulusFunction} {f : ℝ → ℝ} :
    IsModulusApproxContinuous γ f ↔ ∀ x₀ : ℝ, IsModulusApproxContinuousAt γ f x₀ :=
  Iff.rfl

/-- For `γ = idModulus`, `γ`-approximate continuity at `x₀` reduces to classical approximate
continuity (`x₀ ∈ TauCeti.essentialInterior volume A`). -/
theorem isModulusApproxContinuousAt_idModulus_iff {f : ℝ → ℝ} {x₀ : ℝ} :
    IsModulusApproxContinuousAt idModulus f x₀ ↔
      ∃ A : Set ℝ, NullMeasurableSet A volume ∧ x₀ ∈ TauCeti.essentialInterior volume A ∧
        Tendsto f (𝓝[A] x₀) (𝓝 (f x₀)) := by
  constructor
  · rintro ⟨A, hA, hx₀, hlim⟩
    rw [modulusDensityPoints_idModulus_eq_essentialInterior hA] at hx₀
    exact ⟨A, hA, hx₀, hlim⟩
  · rintro ⟨A, hA, hx₀, hlim⟩
    rw [← modulusDensityPoints_idModulus_eq_essentialInterior hA] at hx₀
    exact ⟨A, hA, hx₀, hlim⟩

/-- For `γ = idModulus`, global `γ`-approximate continuity reduces to classical approximate
continuity at every point. -/
theorem isModulusApproxContinuous_idModulus_iff {f : ℝ → ℝ} :
    IsModulusApproxContinuous idModulus f ↔
      ∀ x₀ : ℝ, ∃ A : Set ℝ, NullMeasurableSet A volume ∧
        x₀ ∈ TauCeti.essentialInterior volume A ∧ Tendsto f (𝓝[A] x₀) (𝓝 (f x₀)) :=
  forall_congr' fun _ ↦ isModulusApproxContinuousAt_idModulus_iff

/-- Under Condition (A), `γ`-approximate continuity coincides with classical approximate
continuity. -/
theorem isModulusApproxContinuousAt_iff_idModulus_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {f : ℝ → ℝ} {x₀ : ℝ} :
    IsModulusApproxContinuousAt γ f x₀ ↔ IsModulusApproxContinuousAt idModulus f x₀ := by
  rw [isModulusApproxContinuousAt_iff, isModulusApproxContinuousAt_idModulus_iff]
  constructor
  · rintro ⟨A, hA, hx₀, hlim⟩
    rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA] at hx₀
    exact ⟨A, hA, hx₀, hlim⟩
  · rintro ⟨A, hA, hx₀, hlim⟩
    rw [← modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA] at hx₀
    exact ⟨A, hA, hx₀, hlim⟩

/-- Every function continuous at `x₀` is `γ`-approximately continuous at `x₀`
(taking `A = univ`). -/
theorem isModulusApproxContinuousAt_of_continuousAt {γ : ModulusFunction} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) : IsModulusApproxContinuousAt γ f x₀ := by
  refine ⟨univ, MeasurableSet.univ.nullMeasurableSet, ?_, ?_⟩
  · simp [modulusDensityPoints_univ]
  · simpa [nhdsWithin_univ] using hf.tendsto

/-- Every continuous function `f : ℝ → ℝ` is `γ`-approximately continuous. -/
theorem isModulusApproxContinuous_of_continuous {γ : ModulusFunction} {f : ℝ → ℝ}
    (hf : Continuous f) : IsModulusApproxContinuous γ f :=
  fun _ ↦ isModulusApproxContinuousAt_of_continuousAt (hf.continuousAt)

/-! ### Vector space structure of $\mathcal{AC}_\gamma$ -/

/-- The zero function `0 : ℝ → ℝ` is `γ`-approximately continuous at every point. -/
theorem isModulusApproxContinuousAt_zero (γ : ModulusFunction) (x₀ : ℝ) :
    IsModulusApproxContinuousAt γ 0 x₀ :=
  isModulusApproxContinuousAt_of_continuousAt continuous_zero.continuousAt

/-- The zero function `0 : ℝ → ℝ` is `γ`-approximately continuous. -/
theorem isModulusApproxContinuous_zero (γ : ModulusFunction) :
    IsModulusApproxContinuous γ 0 :=
  fun x₀ ↦ isModulusApproxContinuousAt_zero γ x₀

/-- The sum of two functions `γ`-approximately continuous at `x₀` is `γ`-approximately continuous
at `x₀` (intersecting the two density-witnessing sets). -/
theorem IsModulusApproxContinuousAt.add {γ : ModulusFunction} {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsModulusApproxContinuousAt γ f x₀) (hg : IsModulusApproxContinuousAt γ g x₀) :
    IsModulusApproxContinuousAt γ (f + g) x₀ := by
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf
  obtain ⟨B, hB_meas, hx₀B, hg_lim⟩ := hg
  refine ⟨A ∩ B, hA_meas.inter hB_meas, ?_, ?_⟩
  · rw [modulusDensityPoints_inter]
    exact ⟨hx₀A, hx₀B⟩
  · have hf' : Tendsto f (𝓝[A ∩ B] x₀) (𝓝 (f x₀)) :=
      hf_lim.mono_left (nhdsWithin_mono x₀ inter_subset_left)
    have hg' : Tendsto g (𝓝[A ∩ B] x₀) (𝓝 (g x₀)) :=
      hg_lim.mono_left (nhdsWithin_mono x₀ inter_subset_right)
    exact hf'.add hg'

/-- The sum of two `γ`-approximately continuous functions is `γ`-approximately continuous. -/
theorem IsModulusApproxContinuous.add {γ : ModulusFunction} {f g : ℝ → ℝ}
    (hf : IsModulusApproxContinuous γ f) (hg : IsModulusApproxContinuous γ g) :
    IsModulusApproxContinuous γ (f + g) :=
  fun x₀ ↦ (hf x₀).add (hg x₀)

/-- A scalar multiple of a function `γ`-approximately continuous at `x₀` is `γ`-approximately
continuous at `x₀`. -/
theorem IsModulusApproxContinuousAt.smul {γ : ModulusFunction} (c : ℝ) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsModulusApproxContinuousAt γ f x₀) :
    IsModulusApproxContinuousAt γ (c • f) x₀ := by
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf
  exact ⟨A, hA_meas, hx₀A, hf_lim.const_smul c⟩

/-- A scalar multiple of a `γ`-approximately continuous function is `γ`-approximately
continuous. -/
theorem IsModulusApproxContinuous.smul {γ : ModulusFunction} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsModulusApproxContinuous γ f) :
    IsModulusApproxContinuous γ (c • f) :=
  fun x₀ ↦ (hf x₀).smul c

/-- Negation preserves `γ`-approximate continuity at `x₀`. -/
theorem IsModulusApproxContinuousAt.neg {γ : ModulusFunction} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsModulusApproxContinuousAt γ f x₀) :
    IsModulusApproxContinuousAt γ (-f) x₀ := by
  simpa using hf.smul (-1 : ℝ)

/-- Negation preserves global `γ`-approximate continuity. -/
theorem IsModulusApproxContinuous.neg {γ : ModulusFunction} {f : ℝ → ℝ}
    (hf : IsModulusApproxContinuous γ f) :
    IsModulusApproxContinuous γ (-f) :=
  fun x₀ ↦ (hf x₀).neg

/-- Difference preserves `γ`-approximate continuity at `x₀`. -/
theorem IsModulusApproxContinuousAt.sub {γ : ModulusFunction} {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : IsModulusApproxContinuousAt γ f x₀) (hg : IsModulusApproxContinuousAt γ g x₀) :
    IsModulusApproxContinuousAt γ (f - g) x₀ := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Difference preserves global `γ`-approximate continuity. -/
theorem IsModulusApproxContinuous.sub {γ : ModulusFunction} {f g : ℝ → ℝ}
    (hf : IsModulusApproxContinuous γ f) (hg : IsModulusApproxContinuous γ g) :
    IsModulusApproxContinuous γ (f - g) :=
  fun x₀ ↦ (hf x₀).sub (hg x₀)

/-- The real vector subspace $\mathcal{AC}_\gamma \subseteq (\mathbb{R} \to \mathbb{R})$ of
all `γ`-approximately continuous functions. -/
@[expose] def modulusApproxContSubmodule (γ : ModulusFunction) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | IsModulusApproxContinuous γ f}
  zero_mem' := isModulusApproxContinuous_zero γ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership characterization for `modulusApproxContSubmodule`. -/
@[simp] theorem mem_modulusApproxContSubmodule {γ : ModulusFunction} {f : ℝ → ℝ} :
    f ∈ modulusApproxContSubmodule γ ↔ IsModulusApproxContinuous γ f :=
  Iff.rfl

/-! ### Bounded $\gamma$-approximate continuity and the Banach space $\mathcal{BAC}_\gamma(X)$ -/

/-- A function `f : X → ℝ` on a subset `X : Set ℝ` is **`γ`-approximately continuous on `X`** if
for every `x₀ : X` there exists a Lebesgue-measurable set `A : Set ℝ` such that
`(x₀ : ℝ) ∈ modulusDensityPoints γ A` and `f(x) → f(x₀)` as `x → x₀` along `Subtype.val ⁻¹' A`. -/
@[expose] def IsModulusApproxContinuousOn (γ : ModulusFunction) (X : Set ℝ) (f : X → ℝ) : Prop :=
  ∀ x₀ : X, ∃ A : Set ℝ, NullMeasurableSet A volume ∧ (x₀ : ℝ) ∈ modulusDensityPoints γ A ∧
    Tendsto f (𝓝[Subtype.val ⁻¹' A] x₀) (𝓝 (f x₀))

/-- Definitional unfolding of `IsModulusApproxContinuousOn`. -/
@[simp] theorem isModulusApproxContinuousOn_iff {γ : ModulusFunction} {X : Set ℝ} {f : X → ℝ} :
    IsModulusApproxContinuousOn γ X f ↔
      ∀ x₀ : X, ∃ A : Set ℝ, NullMeasurableSet A volume ∧ (x₀ : ℝ) ∈ modulusDensityPoints γ A ∧
        Tendsto f (𝓝[Subtype.val ⁻¹' A] x₀) (𝓝 (f x₀)) :=
  Iff.rfl

/-- Explicit `ε`-`δ` characterization of `IsModulusApproxContinuousOn`. -/
theorem isModulusApproxContinuousOn_iff_metric {γ : ModulusFunction} {X : Set ℝ} {f : X → ℝ} :
    IsModulusApproxContinuousOn γ X f ↔
      ∀ x₀ : X, ∃ A : Set ℝ, NullMeasurableSet A volume ∧ (x₀ : ℝ) ∈ modulusDensityPoints γ A ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x : X, (x : ℝ) ∈ A → dist (x : ℝ) (x₀ : ℝ) < δ → dist (f x) (f x₀) < ε := by
  refine forall_congr' fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  rfl

/-- Restriction of a `γ`-approximately continuous function `f : ℝ → ℝ` to `X : Set ℝ` is
`γ`-approximately continuous on `X`. -/
theorem IsModulusApproxContinuous.domRestrict {γ : ModulusFunction} {f : ℝ → ℝ}
    (hf : IsModulusApproxContinuous γ f) (X : Set ℝ) :
    IsModulusApproxContinuousOn γ X (X.domRestrict f) := by
  intro x₀
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf (x₀ : ℝ)
  refine ⟨A, hA_meas, hx₀A, ?_⟩
  have hval : Tendsto (Subtype.val : X → ℝ) (𝓝[Subtype.val ⁻¹' A] x₀) (𝓝[A] (x₀ : ℝ)) :=
    continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ A)
  exact hf_lim.comp hval

/-- Any function `f : X → ℝ` continuous on `X` is `γ`-approximately continuous on `X`. -/
theorem isModulusApproxContinuousOn_of_continuous {γ : ModulusFunction} {X : Set ℝ} {f : X → ℝ}
    (hf : Continuous f) : IsModulusApproxContinuousOn γ X f := by
  intro x₀
  refine ⟨univ, MeasurableSet.univ.nullMeasurableSet, ?_, ?_⟩
  · simp [modulusDensityPoints_univ]
  · simpa [preimage_univ, nhdsWithin_univ] using hf.continuousAt.tendsto

/-- No subset `A ⊆ [0, 1]` can have `0` as a two-sided `γ`-density point in `ℝ`, since
`(-h, 0) ⊆ Aᶜ` forces `|(-h, h) ∩ Aᶜ| ≥ h` for all `h > 0`. -/
theorem not_zero_mem_modulusDensityPoints_of_subset_Icc {γ : ModulusFunction} {A : Set ℝ}
    (hA : A ⊆ Icc (0 : ℝ) 1) : (0 : ℝ) ∉ modulusDensityPoints γ A := by
  intro h0
  have hleb : (0 : ℝ) ∈ TauCeti.essentialInterior volume A := by
    by_cases hA_meas : NullMeasurableSet A volume
    · exact modulusDensityPoints_subset_lebesgueDensityPoints γ hA_meas h0
    · exfalso
      rw [mem_modulusDensityPoints] at h0
      have hsub : ∀ h : ℝ, 0 < h → Ioo (-h) 0 ⊆ Ioo (0 - h) (0 + h) ∩ Aᶜ := by
        intro h hh y hy
        refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, fun hyA ↦ ?_⟩
        have hy0 := (hA hyA).1
        linarith [hy.2]
      have hge_half : ∀ h : ℝ, 0 < h →
          1 / 2 ≤ γ (volume.real (Ioo (0 - h) (0 + h) ∩ Aᶜ)) / γ (2 * h) := by
        intro h hh
        have hvol_ge : h ≤ volume.real (Ioo (0 - h) (0 + h) ∩ Aᶜ) := by
          have hle : volume (Ioo (-h) 0) ≤ volume (Ioo (0 - h) (0 + h) ∩ Aᶜ) :=
            measure_mono (hsub h hh)
          have hreal := ENNReal.toReal_mono (volume_Ioo_inter_ne_top 0 h Aᶜ) hle
          rw [Real.volume_Ioo, sub_neg_eq_add, zero_add, ENNReal.toReal_ofReal hh.le] at hreal
          simpa only [measureReal_def, zero_sub, zero_add] using hreal
        have h2h : γ (2 * h) ≤ 2 * γ h := γ.two_mul_le hh.le
        have hnum : γ h ≤ γ (volume.real (Ioo (0 - h) (0 + h) ∩ Aᶜ)) :=
          γ.mono hh.le hvol_ge
        have hgh : 0 < γ h := γ.pos_of_pos hh
        have hg2h : 0 < γ (2 * h) := γ.pos_of_pos (by linarith)
        rw [div_le_div_iff₀ (by norm_num) hg2h]
        nlinarith
      have hev_half : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          1 / 2 ≤ γ (volume.real (Ioo (0 - h) (0 + h) ∩ Aᶜ)) / γ (2 * h) := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact hge_half h hh
      have hlim_ge : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto h0 hev_half
      linarith
  rw [TauCeti.mem_essentialInterior, TauCeti.hasDensityAt_iff] at hleb
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      volume (A ∩ Metric.closedBall (0 : ℝ) h) / volume (Metric.closedBall (0 : ℝ) h) ≤
        ENNReal.ofReal (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hsub : A ∩ Metric.closedBall (0 : ℝ) h ⊆ Icc (0 : ℝ) h := by
      rintro y ⟨hyA, hyB⟩
      rw [Real.closedBall_eq_Icc] at hyB
      exact ⟨(hA hyA).1, by linarith [hyB.2]⟩
    have hnum : volume (A ∩ Metric.closedBall (0 : ℝ) h) ≤ ENNReal.ofReal h :=
      (measure_mono hsub).trans (by rw [Real.volume_Icc, sub_zero])
    rw [Real.volume_closedBall]
    have hden_pos : 0 < ENNReal.ofReal (2 * h) := ENNReal.ofReal_pos.2 (by linarith)
    rw [ENNReal.div_le_iff hden_pos.ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by norm_num)]
    refine hnum.trans (ENNReal.ofReal_le_ofReal ?_)
    linarith
  have hlim_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) :=
    le_of_tendsto hleb hev
  have hreal_le : (1 : ℝ) ≤ 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_le
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using this
  linarith

/-- No subset of `[0, 1]` can witness `γ`-approximate continuity at `0` under the literal
subset-witness formulation of Definition 8 (`main.tex:1196–1199`). -/
theorem not_exists_subset_Icc_modulusDensityPoints_zero (γ : ModulusFunction) :
    ¬ ∃ A : Set ℝ, A ⊆ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ modulusDensityPoints γ A :=
  fun ⟨_, hA, h0⟩ ↦ not_zero_mem_modulusDensityPoints_of_subset_Icc hA h0

/-- The zero function `0 : X → ℝ` is `γ`-approximately continuous on `X`. -/
theorem isModulusApproxContinuousOn_zero (γ : ModulusFunction) (X : Set ℝ) :
    IsModulusApproxContinuousOn γ X 0 :=
  isModulusApproxContinuousOn_of_continuous continuous_zero

/-- The sum of two functions `γ`-approximately continuous on `X` is `γ`-approximately
continuous on `X`. -/
theorem IsModulusApproxContinuousOn.add {γ : ModulusFunction} {X : Set ℝ} {f g : X → ℝ}
    (hf : IsModulusApproxContinuousOn γ X f) (hg : IsModulusApproxContinuousOn γ X g) :
    IsModulusApproxContinuousOn γ X (f + g) := by
  intro x₀
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf x₀
  obtain ⟨B, hB_meas, hx₀B, hg_lim⟩ := hg x₀
  refine ⟨A ∩ B, hA_meas.inter hB_meas, ?_, ?_⟩
  · rw [modulusDensityPoints_inter]
    exact ⟨hx₀A, hx₀B⟩
  · have hsubA : (Subtype.val ⁻¹' (A ∩ B) : Set X) ⊆ Subtype.val ⁻¹' A :=
      preimage_mono inter_subset_left
    have hsubB : (Subtype.val ⁻¹' (A ∩ B) : Set X) ⊆ Subtype.val ⁻¹' B :=
      preimage_mono inter_subset_right
    exact (hf_lim.mono_left (nhdsWithin_mono x₀ hsubA)).add
      (hg_lim.mono_left (nhdsWithin_mono x₀ hsubB))

/-- Scalar multiplication preserves `γ`-approximate continuity on `X`. -/
theorem IsModulusApproxContinuousOn.smul {γ : ModulusFunction} {X : Set ℝ} (c : ℝ) {f : X → ℝ}
    (hf : IsModulusApproxContinuousOn γ X f) :
    IsModulusApproxContinuousOn γ X (c • f) := by
  intro x₀
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf x₀
  exact ⟨A, hA_meas, hx₀A, hf_lim.const_smul c⟩

/-- Diagonalization of a countable family of measurable sets sharing a `γ`-density point `x₀`:
if `x₀ ∈ modulusDensityPoints γ (A n)` for every `n : ℕ`, there is a single measurable set `E`
with `x₀ ∈ modulusDensityPoints γ E` such that `E` is locally contained in `A n` near `x₀` for
every `n : ℕ`. -/
theorem exists_modulusDensityPoints_eventually_subset {γ : ModulusFunction} {x₀ : ℝ}
    {A : ℕ → Set ℝ} (hA_meas : ∀ n : ℕ, NullMeasurableSet (A n) volume)
    (hx₀ : ∀ n : ℕ, x₀ ∈ modulusDensityPoints γ (A n)) :
    ∃ E : Set ℝ, NullMeasurableSet E volume ∧ x₀ ∈ modulusDensityPoints γ E ∧
      ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ Ioo (x₀ - r) (x₀ + r) ∩ E ⊆ A n := by
  let B : ℕ → Set ℝ := fun n ↦ ⋂ k ∈ Finset.range (n + 1), A k
  have hB_sub_A : ∀ n : ℕ, B n ⊆ A n := fun n ↦
    iInter₂_subset n (Finset.mem_range.2 (Nat.lt_succ_self n))
  have hB_anti : Antitone B := by
    intro m n hmn
    refine iInter₂_mono' fun k hk ↦ ⟨k, Finset.mem_range.2 ?_, Subset.rfl⟩
    have := Finset.mem_range.1 hk
    omega
  have hB_meas : ∀ n : ℕ, NullMeasurableSet (B n) volume := fun n ↦
    NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range (n + 1))) fun k _ ↦ hA_meas k
  have hB_dens : ∀ n : ℕ, x₀ ∈ modulusDensityPoints γ (B n) := by
    intro n
    induction n with
    | zero =>
      have hB0 : B 0 = A 0 := by
        ext y
        simp [B]
      rw [hB0]
      exact hx₀ 0
    | succ n ih =>
      have hBsucc : B (n + 1) = B n ∩ A (n + 1) := by
        ext y
        simp only [B, Finset.mem_range, mem_iInter, mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun k hk ↦ h k (by omega), h (n + 1) (by omega)⟩
        · rintro ⟨h1, h2⟩ k hk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
          · exact h1 k hlt
          · exact h2
      rw [hBsucc, modulusDensityPoints_inter]
      exact ⟨ih, hx₀ (n + 1)⟩
  have hδ_ex : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, 0 < α → α < δ →
        γ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ (B n)ᶜ)) / γ (2 * α) <
          1 / ((n : ℝ) + 1) := by
    intro n
    have ht := Metric.tendsto_nhdsWithin_nhds.1 (hB_dens n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨δ, hδ, hbound⟩ := ht
    refine ⟨δ, hδ, fun α hα0 hαδ ↦ ?_⟩
    have h := hbound (mem_Ioi.2 hα0)
      (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hα0] using hαδ)
    have hnonneg : 0 ≤ γ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ (B n)ᶜ)) / γ (2 * α) :=
      div_nonneg (γ.nonneg measureReal_nonneg) (γ.nonneg (by linarith))
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using h
  choose δ hδ_pos hδ_bound using hδ_ex
  have hshrink_ex : ∀ (n : ℕ) (u : ℝ), 0 < u → ∃ η : ℝ, 0 < η ∧
      ∀ s : ℝ, 0 < s → s ≤ η → γ (2 * s) ≤ (1 / ((n : ℝ) + 2)) * γ (2 * u) := by
    intro n u hu
    have htarget : 0 < (1 / ((n : ℝ) + 2)) * γ (2 * u) :=
      mul_pos (by positivity) (γ.pos_of_pos (by linarith))
    obtain ⟨η₀, hη₀, hη₀_bound⟩ := Metric.tendsto_nhdsWithin_nhds.1
      γ.tendsto_nhdsWithin_zero ((1 / ((n : ℝ) + 2)) * γ (2 * u)) htarget
    refine ⟨η₀ / 4, by linarith, fun s hs0 hsη ↦ ?_⟩
    have h2s_pos : 0 < 2 * s := by linarith
    have h2s_lt : 2 * s < η₀ := by linarith
    have h := hη₀_bound (mem_Ioi.2 h2s_pos)
      (by simpa only [Real.dist_eq, sub_zero, abs_of_pos h2s_pos] using h2s_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (γ.nonneg h2s_pos.le)] at h
    exact h.le
  let step : ∀ (n : ℕ) (rn : ℝ), ℝ := fun n rn ↦
    if hrn : 0 < rn then
      min (min (rn / 2) (δ (n + 1) / 2)) (Classical.choose (hshrink_ex n rn hrn))
    else 1
  let r : ℕ → ℝ := Nat.rec (min 1 (δ 0 / 2)) step
  have hr_pos : ∀ n : ℕ, 0 < r n := by
    intro n
    induction n with
    | zero => exact lt_min zero_lt_one (half_pos (hδ_pos 0))
    | succ n ih =>
      change 0 < step n (r n)
      dsimp only [step]
      rw [dite_eq_left ih]
      exact lt_min (lt_min (half_pos ih) (half_pos (hδ_pos (n + 1))))
        (Classical.choose_spec (hshrink_ex n (r n) ih)).1
  have hr_step_eq : ∀ n : ℕ, r (n + 1) =
      min (min (r n / 2) (δ (n + 1) / 2)) (Classical.choose (hshrink_ex n (r n) (hr_pos n))) := by
    intro n
    change step n (r n) = _
    dsimp only [step]
    rw [dite_eq_left (hr_pos n)]
  have hr_half : ∀ n : ℕ, r (n + 1) ≤ r n / 2 := fun n ↦
    (hr_step_eq n).le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_delta : ∀ n : ℕ, r n ≤ δ n / 2 := by
    intro n
    cases n with
    | zero => exact min_le_right _ _
    | succ n => exact (hr_step_eq n).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_shrink : ∀ n : ℕ, γ (2 * r (n + 1)) ≤ (1 / ((n : ℝ) + 2)) * γ (2 * r n) := by
    intro n
    have hle_η : r (n + 1) ≤ Classical.choose (hshrink_ex n (r n) (hr_pos n)) :=
      (hr_step_eq n).le.trans (min_le_right _ _)
    exact (Classical.choose_spec (hshrink_ex n (r n) (hr_pos n))).2 (r (n + 1))
      (hr_pos (n + 1)) hle_η
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ by linarith [hr_half n, hr_pos n]
  have hr_pow : ∀ n : ℕ, r n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact (min_le_left _ _).trans_eq (pow_zero _).symm
    | succ n ih =>
      calc
        r (n + 1) ≤ r n / 2 := hr_half n
        _ ≤ ((1 / 2 : ℝ) ^ n) / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun n ↦ (hr_pos n).le) (Eventually.of_forall hr_pow)
  let shell : ℕ → Set ℝ := fun n ↦
    Ioo (x₀ - r n) (x₀ + r n) \ Ioo (x₀ - r (n + 1)) (x₀ + r (n + 1))
  let E : Set ℝ := (Ioo (x₀ - r 0) (x₀ + r 0))ᶜ ∪ ⋃ n : ℕ, shell n ∩ B n
  have hE_meas : NullMeasurableSet E volume := by
    refine measurableSet_Ioo.compl.nullMeasurableSet.union (NullMeasurableSet.iUnion fun n ↦ ?_)
    exact (measurableSet_Ioo.diff measurableSet_Ioo).nullMeasurableSet.inter (hB_meas n)
  have hE_local : ∀ N : ℕ, Ioo (x₀ - r N) (x₀ + r N) ∩ E ⊆ A N := by
    rintro N y ⟨hyN, hyE⟩
    have hy0 : y ∈ Ioo (x₀ - r 0) (x₀ + r 0) :=
      Ioo_subset_Ioo (by linarith [hr_anti (Nat.zero_le N)])
        (by linarith [hr_anti (Nat.zero_le N)]) hyN
    rcases hyE with hyNot0 | hyUnion
    · exact False.elim (hyNot0 hy0)
    · obtain ⟨n, hyn, hyBn⟩ := mem_iUnion.1 hyUnion
      have hNn : N ≤ n := by
        by_contra hlt
        push Not at hlt
        have hr_le : r N ≤ r (n + 1) := hr_anti hlt
        have hy_in : y ∈ Ioo (x₀ - r (n + 1)) (x₀ + r (n + 1)) :=
          Ioo_subset_Ioo (by linarith) (by linarith) hyN
        exact hyn.2 hy_in
      exact hB_sub_A N (hB_anti hNn hyBn)
  refine ⟨E, hE_meas, ?_, fun n ↦ ⟨r n, hr_pos n, hE_local n⟩⟩
  rw [mem_modulusDensityPoints, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  refine ⟨r N, hr_pos N, fun α hα0 hdist ↦ ?_⟩
  have hα_pos : 0 < α := mem_Ioi.1 hα0
  have hα_lt_N : α < r N := by
    simpa [Real.dist_eq, abs_of_pos hα_pos] using hdist
  classical
  have hex_lt : ∃ m : ℕ, r (m + 1) < α := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hr_tendsto α hα_pos
    refine ⟨M, ?_⟩
    have := hM (M + 1) (Nat.le_succ M)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos (M + 1))] at this
  let n : ℕ := Nat.find hex_lt
  have hn_lt : r (n + 1) < α := Nat.find_spec hex_lt
  have hN_le_n : N ≤ n := by
    refine le_of_not_gt fun hlt ↦ ?_
    have : r N ≤ r (n + 1) := hr_anti hlt
    linarith
  have hα_le_n : α ≤ r n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0]
      exact hα_lt_N.le.trans (hr_anti (Nat.zero_le N))
    · refine le_of_not_gt fun hgt ↦ ?_
      have hgt' : r (n - 1 + 1) < α := by
        have : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
        rwa [this]
      exact Nat.find_min hex_lt (Nat.sub_lt hnpos zero_lt_one) hgt'
  let S₁ : Set ℝ := Ioo (x₀ - α) (x₀ + α) ∩ (B n)ᶜ
  let S₂ : Set ℝ := Ioo (x₀ - r (n + 1)) (x₀ + r (n + 1)) ∩ (B (n + 1))ᶜ
  let S₃ : Set ℝ := Ioo (x₀ - r (n + 2)) (x₀ + r (n + 2))
  have hcomp_sub : Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    rintro y ⟨hyα, hyNotE⟩
    by_cases hy3 : y ∈ S₃
    · exact Or.inr hy3
    · refine Or.inl ?_
      by_cases hy2 : y ∈ Ioo (x₀ - r (n + 1)) (x₀ + r (n + 1))
      · refine Or.inr ⟨hy2, fun hyBn1 ↦ hyNotE ?_⟩
        exact Or.inr (mem_iUnion.2 ⟨n + 1, ⟨hy2, hy3⟩, hyBn1⟩)
      · refine Or.inl ⟨hyα, fun hyBn ↦ hyNotE ?_⟩
        have hy_rn : y ∈ Ioo (x₀ - r n) (x₀ + r n) :=
          Ioo_subset_Ioo (by linarith) (by linarith) hyα
        exact Or.inr (mem_iUnion.2 ⟨n, ⟨hy_rn, hy2⟩, hyBn⟩)
  have hvol_le : volume.real (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ) ≤
      volume.real S₁ + volume.real S₂ + 2 * r (n + 2) := by
    have hS₃_vol : volume S₃ = ENNReal.ofReal (2 * r (n + 2)) := by
      dsimp only [S₃]
      rw [Real.volume_Ioo]
      ring_nf
    have hmeas : volume (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ) ≤
        volume S₁ + volume S₂ + volume S₃ := by
      calc
        volume (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ) ≤ volume ((S₁ ∪ S₂) ∪ S₃) := measure_mono hcomp_sub
        _ ≤ volume (S₁ ∪ S₂) + volume S₃ := measure_union_le _ _
        _ ≤ volume S₁ + volume S₂ + volume S₃ := add_le_add_left (measure_union_le _ _) _
    have hfin12 : volume S₁ + volume S₂ ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨volume_Ioo_inter_ne_top x₀ α (B n)ᶜ,
        volume_Ioo_inter_ne_top x₀ (r (n + 1)) (B (n + 1))ᶜ⟩
    have hfin123 : volume S₁ + volume S₂ + volume S₃ ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hfin12, by rw [hS₃_vol]; exact ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono hfin123 hmeas
    rw [ENNReal.toReal_add hfin12 (by rw [hS₃_vol]; exact ENNReal.ofReal_ne_top),
      ENNReal.toReal_add (volume_Ioo_inter_ne_top x₀ α (B n)ᶜ)
        (volume_Ioo_inter_ne_top x₀ (r (n + 1)) (B (n + 1))ᶜ),
      hS₃_vol, ENNReal.toReal_ofReal (by linarith [hr_pos (n + 2)])] at hreal
    simp only [measureReal_def]
    linarith
  have hγ_sub : γ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ)) ≤
      γ (volume.real S₁) + γ (volume.real S₂) + γ (2 * r (n + 2)) := by
    calc
      γ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ))
        ≤ γ (volume.real S₁ + volume.real S₂ + 2 * r (n + 2)) :=
            γ.mono measureReal_nonneg hvol_le
      _ ≤ γ (volume.real S₁ + volume.real S₂) + γ (2 * r (n + 2)) :=
            γ.subadditive (add_nonneg measureReal_nonneg measureReal_nonneg)
              (by linarith [hr_pos (n + 2)])
      _ ≤ γ (volume.real S₁) + γ (volume.real S₂) + γ (2 * r (n + 2)) :=
            add_le_add_left (γ.subadditive measureReal_nonneg measureReal_nonneg) _
  have hg_2rn1 : 0 < γ (2 * r (n + 1)) := γ.pos_of_pos (by linarith [hr_pos (n + 1)])
  have hg_2α : 0 < γ (2 * α) := γ.pos_of_pos (by linarith)
  have hg_mono : γ (2 * r (n + 1)) ≤ γ (2 * α) :=
    γ.mono (by linarith [hr_pos (n + 1)]) (by linarith)
  have hterm1 : γ (volume.real S₁) / γ (2 * α) < 1 / ((n : ℝ) + 1) :=
    hδ_bound n α hα_pos (hα_le_n.trans_lt ((hr_delta n).trans_lt (half_lt_self (hδ_pos n))))
  have hterm2 : γ (volume.real S₂) / γ (2 * α) < 1 / ((n : ℝ) + 2) := by
    have h2 : γ (volume.real S₂) / γ (2 * r (n + 1)) < 1 / ((n + 1 : ℕ) + 1 : ℝ) :=
      hδ_bound (n + 1) (r (n + 1)) (hr_pos (n + 1))
        ((hr_delta (n + 1)).trans_lt (half_lt_self (hδ_pos (n + 1))))
    have hcast : ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h2
    exact (div_le_div_of_nonneg_left (γ.nonneg measureReal_nonneg) hg_2rn1 hg_mono).trans_lt h2
  have hterm3 : γ (2 * r (n + 2)) / γ (2 * α) ≤ 1 / ((n : ℝ) + 2) := by
    have hshrink' : γ (2 * r (n + 2)) ≤ (1 / ((n : ℝ) + 2)) * γ (2 * r (n + 1)) := by
      refine (hr_shrink (n + 1)).trans (mul_le_mul_of_nonneg_right ?_ hg_2rn1.le)
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    calc
      γ (2 * r (n + 2)) / γ (2 * α)
        ≤ γ (2 * r (n + 2)) / γ (2 * r (n + 1)) :=
            div_le_div_of_nonneg_left (γ.nonneg (by linarith [hr_pos (n + 2)])) hg_2rn1 hg_mono
      _ ≤ ((1 / ((n : ℝ) + 2)) * γ (2 * r (n + 1))) / γ (2 * r (n + 1)) :=
            div_le_div_of_nonneg_right hshrink' hg_2rn1.le
      _ = 1 / ((n : ℝ) + 2) := mul_div_cancel_right₀ _ hg_2rn1.ne'
  have hN_le_real1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN_le_n 1
  have hN_le_real2 : (N : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
  have h1N_lt : 1 / ((N : ℝ) + 1) < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).1 hN
    linarith
  have hnonneg : 0 ≤ γ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ)) / γ (2 * α) :=
    div_nonneg (γ.nonneg measureReal_nonneg) hg_2α.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    γ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ Eᶜ)) / γ (2 * α)
      ≤ (γ (volume.real S₁) + γ (volume.real S₂) + γ (2 * r (n + 2))) / γ (2 * α) :=
          div_le_div_of_nonneg_right hγ_sub hg_2α.le
    _ = γ (volume.real S₁) / γ (2 * α) + γ (volume.real S₂) / γ (2 * α) +
          γ (2 * r (n + 2)) / γ (2 * α) := by ring
    _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by linarith
    _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
          gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- A function `f : X → ℝ` is **bounded `γ`-approximately continuous on `X`** if it is
`γ`-approximately continuous on `X` and uniformly bounded on `X`. -/
@[expose] def IsBoundedModulusApproxContinuousOn
    (γ : ModulusFunction) (X : Set ℝ) (f : X → ℝ) : Prop :=
  IsModulusApproxContinuousOn γ X f ∧ ∃ M : ℝ, 0 < M ∧ ∀ x : X, |f x| ≤ M

/-- Equivalence between `IsBoundedModulusApproxContinuousOn γ X f` and
`IsModulusApproxContinuousOn γ X f ∧ Memℓp f ⊤`. -/
theorem isBoundedModulusApproxContinuousOn_iff_memℓp {γ : ModulusFunction} {X : Set ℝ}
    {f : X → ℝ} :
    IsBoundedModulusApproxContinuousOn γ X f ↔
      IsModulusApproxContinuousOn γ X f ∧ Memℓp f ⊤ := by
  refine and_congr_right fun _ ↦ ?_
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M, by rintro _ ⟨x, rfl⟩; simpa [Real.norm_eq_abs] using hM x⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
    have hx : |f x| ≤ M := by
      simpa [Real.norm_eq_abs] using hM ⟨x, rfl⟩
    exact hx.trans (le_max_left _ _)

/-- The subspace $\mathcal{BAC}_\gamma(X)$ of bounded `γ`-approximately continuous functions on `X`,
embedded in Mathlib's sup-norm Banach space `lp (fun _ : X ↦ ℝ) ⊤`. -/
@[expose] def boundedModulusApproxContSubmodule (γ : ModulusFunction) (X : Set ℝ) :
    Submodule ℝ (lp (fun _ : X ↦ ℝ) ⊤) where
  carrier := {g : lp (fun _ : X ↦ ℝ) ⊤ | IsModulusApproxContinuousOn γ X g}
  zero_mem' := by
    change IsModulusApproxContinuousOn γ X ⇑(0 : lp (fun _ : X ↦ ℝ) ⊤)
    rw [lp.coeFn_zero]
    exact isModulusApproxContinuousOn_zero γ X
  add_mem' {f g} hf hg := by
    change IsModulusApproxContinuousOn γ X ⇑(f + g)
    rw [lp.coeFn_add]
    exact hf.add hg
  smul_mem' c {f} hf := by
    change IsModulusApproxContinuousOn γ X ⇑(c • f)
    rw [lp.coeFn_smul]
    exact hf.smul c

/-- Membership characterization for `boundedModulusApproxContSubmodule`. -/
@[simp] theorem mem_boundedModulusApproxContSubmodule {γ : ModulusFunction} {X : Set ℝ}
    {g : lp (fun _ : X ↦ ℝ) ⊤} :
    g ∈ boundedModulusApproxContSubmodule γ X ↔ IsModulusApproxContinuousOn γ X g :=
  Iff.rfl

/-- Elements of `boundedModulusApproxContSubmodule γ X` are precisely the bounded
`γ`-approximately continuous functions on `X`. -/
theorem mem_boundedModulusApproxContSubmodule_iff {γ : ModulusFunction} {X : Set ℝ}
    {g : lp (fun _ : X ↦ ℝ) ⊤} :
    g ∈ boundedModulusApproxContSubmodule γ X ↔ IsBoundedModulusApproxContinuousOn γ X g := by
  rw [mem_boundedModulusApproxContSubmodule, isBoundedModulusApproxContinuousOn_iff_memℓp]
  exact ⟨fun h ↦ ⟨h, lp.memℓp g⟩, fun h ↦ h.1⟩

/-- Package a bounded `γ`-approximately continuous function `f : X → ℝ` as an element of
`boundedModulusApproxContSubmodule γ X`. -/
noncomputable def toBoundedModulusApproxCont {γ : ModulusFunction} {X : Set ℝ} {f : X → ℝ}
    (hf : IsBoundedModulusApproxContinuousOn γ X f) :
    boundedModulusApproxContSubmodule γ X :=
  ⟨⟨f, (isBoundedModulusApproxContinuousOn_iff_memℓp.1 hf).2⟩, hf.1⟩

/-- $\mathcal{BAC}_\gamma(X)$ is closed in the sup-norm Banach space `lp (fun _ : X ↦ ℝ) ⊤`. -/
theorem isClosed_boundedModulusApproxContSubmodule (γ : ModulusFunction) (X : Set ℝ) :
    IsClosed (boundedModulusApproxContSubmodule γ X : Set (lp (fun _ : X ↦ ℝ) ⊤)) := by
  rw [← closure_eq_iff_isClosed]
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ subset_closure hg⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hg
  rw [SetLike.mem_coe, mem_boundedModulusApproxContSubmodule,
    isModulusApproxContinuousOn_iff_metric]
  intro x₀
  have hwitness : ∀ n : ℕ, ∃ A : Set ℝ, NullMeasurableSet A volume ∧
      (x₀ : ℝ) ∈ modulusDensityPoints γ A ∧
      Tendsto (u n) (𝓝[Subtype.val ⁻¹' A] x₀) (𝓝 (u n x₀)) :=
    fun n ↦ (hu n) x₀
  choose A hA_meas hx₀A hu_lim using hwitness
  obtain ⟨E, hE_meas, hx₀E, hE_local⟩ :=
    exists_modulusDensityPoints_eventually_subset hA_meas hx₀A
  refine ⟨E, hE_meas, hx₀E, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  have hN_norm : ‖u N - g‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN N le_rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := hE_local N
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (hu_lim N) (ε / 3) (by positivity)
  refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun x hxE hdist ↦ ?_⟩
  have hdist_r : dist (x : ℝ) (x₀ : ℝ) < r := hdist.trans_le (min_le_left _ _)
  have hdist_δ₁ : dist x x₀ < δ₁ := by
    change dist (x : ℝ) (x₀ : ℝ) < δ₁
    exact hdist.trans_le (min_le_right _ _)
  have hxAN : (x : ℝ) ∈ A N := by
    refine hr_sub ⟨⟨?_, ?_⟩, hxE⟩
    · linarith [(abs_lt.1 (by simpa [Real.dist_eq] using hdist_r)).1]
    · linarith [(abs_lt.1 (by simpa [Real.dist_eq] using hdist_r)).2]
  have h1 : |g x - u N x| < ε / 3 := by
    have hle : ‖(u N - g) x‖ ≤ ‖u N - g‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (u N - g) x
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hle
    exact hle.trans_lt hN_norm
  have h2 : |u N x - u N x₀| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₁_bound hxAN hdist_δ₁
  have h3 : |u N x₀ - g x₀| < ε / 3 := by
    have hle : ‖(u N - g) x₀‖ ≤ ‖u N - g‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (u N - g) x₀
    rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] at hle
    exact hle.trans_lt hN_norm
  rw [Real.dist_eq]
  calc
    |g x - g x₀| = |(g x - u N x) + (u N x - u N x₀) + (u N x₀ - g x₀)| := by ring_nf
    _ ≤ |(g x - u N x) + (u N x - u N x₀)| + |u N x₀ - g x₀| := abs_add_le _ _
    _ ≤ |g x - u N x| + |u N x - u N x₀| + |u N x₀ - g x₀| :=
        add_le_add_left (abs_add_le _ _) _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

/-- $(\mathcal{BAC}_\gamma(X), \|\cdot\|_\infty)$ is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceBoundedModulusApproxContSubmodule (γ : ModulusFunction) (X : Set ℝ) :
    CompleteSpace (boundedModulusApproxContSubmodule γ X) :=
  (isClosed_boundedModulusApproxContSubmodule γ X).completeSpace_coe

/-! ### Unbounded $\gamma$-approximately continuous function on $[0, 1]$ under Condition (A) -/

/-- Left endpoints `a_n = 2^{-(n + 1)}` of the disjoint bump intervals in `[0, 1]`. -/
noncomputable def bumpLeft (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

/-- Lengths `ℓ_n = 2^{-(2n + 2)}` of the disjoint bump intervals in `[0, 1]`. -/
noncomputable def bumpLen (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * n + 2)

/-- Open bump intervals `I_n = (a_n, a_n + ℓ_n)` accumulating at `0`. -/
noncomputable def bumpInterval (n : ℕ) : Set ℝ := Ioo (bumpLeft n) (bumpLeft n + bumpLen n)

/-- Midpoints `c_n = a_n + ℓ_n / 2` where the `n`-th triangular bump attains height `n + 1`. -/
noncomputable def bumpCenter (n : ℕ) : ℝ := bumpLeft n + bumpLen n / 2

/-- Continuous triangular bump `φ_n : ℝ → ℝ` supported on `I_n = (a_n, a_n + ℓ_n)` with peak
`φ_n(c_n) = n + 1`. -/
noncomputable def triangularBump (n : ℕ) (x : ℝ) : ℝ :=
  max 0 ((2 * ((n : ℝ) + 1) / bumpLen n) *
    min (x - bumpLeft n) (bumpLeft n + bumpLen n - x))

private lemma bumpLeft_pos (n : ℕ) : 0 < bumpLeft n := by
  dsimp only [bumpLeft]
  exact pow_pos (by norm_num) _

private lemma bumpLen_pos (n : ℕ) : 0 < bumpLen n := by
  simp only [bumpLen]
  positivity

private lemma bumpLeft_add_bumpLen_lt_prev (n : ℕ) :
    bumpLeft (n + 1) + bumpLen (n + 1) < bumpLeft n := by
  simp only [bumpLeft, bumpLen]
  have h1 : (1 / 2 : ℝ) ^ (2 * (n + 1) + 2) < (1 / 2 : ℝ) ^ (n + 2) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    ring
  linarith

private lemma bumpInterval_subset_Ioo (n : ℕ) : bumpInterval n ⊆ Ioo 0 1 := by
  intro x hx
  refine ⟨(bumpLeft_pos n).trans hx.1, hx.2.trans_le ?_⟩
  simp only [bumpLeft, bumpLen]
  have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 2 : ℝ) ^ (2 * n + 2) ≤ 1 / 4 := by
    calc
      (1 / 2 : ℝ) ^ (2 * n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  linarith

private lemma bumpCenter_mem_bumpInterval (n : ℕ) : bumpCenter n ∈ bumpInterval n := by
  dsimp only [bumpInterval, bumpCenter]
  exact ⟨by linarith [bumpLen_pos n], by linarith [bumpLen_pos n]⟩

private lemma bumpCenter_mem_Icc (n : ℕ) : bumpCenter n ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (bumpInterval_subset_Ioo n (bumpCenter_mem_bumpInterval n))

private lemma bumpInterval_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (bumpInterval i) (bumpInterval j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  rw [disjoint_left]
  intro x hxi hxj
  have hj_le : bumpLeft j + bumpLen j ≤ bumpLeft (i + 1) + bumpLen (i + 1) := by
    simp only [bumpLeft, bumpLen]
    exact add_le_add (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  linarith [hxi.1, hxj.2, bumpLeft_add_bumpLen_lt_prev i]

private lemma continuous_triangularBump (n : ℕ) : Continuous (triangularBump n) := by
  change Continuous fun x : ℝ ↦ max 0 ((2 * ((n : ℝ) + 1) / bumpLen n) *
    min (x - bumpLeft n) (bumpLeft n + bumpLen n - x))
  refine continuous_const.max (continuous_const.mul ?_)
  exact (continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)

private lemma triangularBump_eq_zero_of_notMem {n : ℕ} {x : ℝ} (hx : x ∉ bumpInterval n) :
    triangularBump n x = 0 := by
  simp only [bumpInterval, mem_Ioo, not_and_or, not_lt] at hx
  have hmin : min (x - bumpLeft n) (bumpLeft n + bumpLen n - x) ≤ 0 := by
    rcases hx with hle | hge
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hcoeff : 0 ≤ 2 * ((n : ℝ) + 1) / bumpLen n := by
    have := bumpLen_pos n
    positivity
  exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hcoeff hmin)

private lemma triangularBump_center (n : ℕ) :
    triangularBump n (bumpCenter n) = (n : ℝ) + 1 := by
  have h1 : bumpCenter n - bumpLeft n = bumpLen n / 2 := by
    simp only [bumpCenter]
    ring
  have h2 : bumpLeft n + bumpLen n - bumpCenter n = bumpLen n / 2 := by
    simp only [bumpCenter]
    ring
  simp only [triangularBump, h1, h2, min_self]
  have hlen : bumpLen n ≠ 0 := (bumpLen_pos n).ne'
  have hval : 2 * ((n : ℝ) + 1) / bumpLen n * (bumpLen n / 2) = (n : ℝ) + 1 := by
    field_simp [hlen]
  rw [hval]
  exact max_eq_right (by positivity)

/-- Series of disjoint triangular bumps `f(x) = ∑' n, φ_n(x)` on `ℝ`. -/
noncomputable def unboundedApproxContFun (x : ℝ) : ℝ :=
  ∑' n : ℕ, triangularBump n x

/-- At the center `c_n` of the `n`-th interval, `unboundedApproxContFun c_n = n + 1`. -/
theorem unboundedApproxContFun_bumpCenter (n : ℕ) :
    unboundedApproxContFun (bumpCenter n) = (n : ℝ) + 1 := by
  have hcenter : bumpCenter n ∈ bumpInterval n := bumpCenter_mem_bumpInterval n
  rw [unboundedApproxContFun, tsum_eq_single n]
  · exact triangularBump_center n
  · intro m hm
    refine triangularBump_eq_zero_of_notMem fun hmem ↦ ?_
    exact disjoint_left.1 (bumpInterval_pairwise_disjoint hm) hmem hcenter

/-- Outside `⋃ n, bumpInterval n`, `unboundedApproxContFun` vanishes identically. -/
theorem unboundedApproxContFun_eq_zero_of_notMem {x : ℝ}
    (hx : x ∉ ⋃ n : ℕ, bumpInterval n) : unboundedApproxContFun x = 0 := by
  have h0 : ∀ n : ℕ, triangularBump n x = 0 := fun n ↦
    triangularBump_eq_zero_of_notMem fun hmem ↦ hx (mem_iUnion.2 ⟨n, hmem⟩)
  simp only [unboundedApproxContFun, h0, tsum_zero]

/-- `unboundedApproxContFun` is continuous at every point `x₀ > 0`. -/
theorem continuousAt_unboundedApproxContFun_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt unboundedApproxContFun x₀ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hx₀) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcont_sum : Continuous (fun y : ℝ ↦ ∑ n ∈ Finset.range N, triangularBump n y) := by
    clear hN
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuous_zero
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_triangularBump m)
  have heq_on : EqOn unboundedApproxContFun
      (fun y : ℝ ↦ ∑ n ∈ Finset.range N, triangularBump n y) (Ioi (x₀ / 2)) := by
    intro y hy
    have hy_gt : x₀ / 2 < y := mem_Ioi.1 hy
    rw [unboundedApproxContFun, tsum_eq_sum]
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    refine triangularBump_eq_zero_of_notMem fun hmem ↦ ?_
    have hupper : bumpLeft n + bumpLen n ≤ (1 / 2 : ℝ) ^ N := by
      simp only [bumpLeft, bumpLen]
      have hle1 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hle2 : (1 / 2 : ℝ) ^ (2 * n + 2) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hsum : (1 / 2 : ℝ) ^ (N + 1) + (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N := by
        rw [pow_succ]
        ring
      linarith
    linarith [hmem.2]
  exact hcont_sum.continuousAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds (half_lt_self hx₀)) heq_on)

private lemma zero_mem_modulusDensityPoints_bumpCompl {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) :
    (0 : ℝ) ∈ modulusDensityPoints γ (Iio 0 ∪ (Icc 0 1 \ ⋃ n : ℕ, bumpInterval n)) := by
  let A₀ : Set ℝ := Iio 0 ∪ (Icc 0 1 \ ⋃ n : ℕ, bumpInterval n)
  have hA₀_meas : MeasurableSet A₀ :=
    measurableSet_Iio.union
      (measurableSet_Icc.diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo))
  rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA₀_meas.nullMeasurableSet,
    ← modulusDensityPoints_idModulus_eq_essentialInterior hA₀_meas.nullMeasurableSet,
    mem_modulusDensityPoints]
  have hlin : Tendsto (fun h : ℝ ↦ (2 / 3 : ℝ) * h) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ (2 / 3 : ℝ) * h) (𝓝 (0 : ℝ)) (𝓝 ((2 / 3 : ℝ) * 0)) :=
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul tendsto_id
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
    (Eventually.of_forall fun h ↦ ?_) ?_
  · by_cases hh : 0 ≤ h
    · exact div_nonneg measureReal_nonneg (idModulus.nonneg (by linarith))
    · have hemp : Ioo (0 - h) (0 + h) = ∅ := Ioo_eq_empty (by linarith)
      simp only [idModulus_apply, hemp, empty_inter, measureReal_empty, zero_div, le_rfl]
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h ⟨hh0, hh1⟩
  have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < h := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hh0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    rw [pow_succ]
    linarith
  classical
  let k : ℕ := Nat.find hex_k
  have hk_low : (1 / 2 : ℝ) ^ (k + 1) < h := Nat.find_spec hex_k
  have hk_high : h ≤ (1 / 2 : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]
      linarith
    · by_contra hgt
      push Not at hgt
      have hpred : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      have hgt' : (1 / 2 : ℝ) ^ (k - 1 + 1) < h := by rwa [hpred]
      exact Nat.find_min hex_k (Nat.sub_lt hkpos zero_lt_one) hgt'
  have hsub : Ioo (0 - h) (0 + h) ∩ A₀ᶜ ⊆ ⋃ m : ℕ, bumpInterval (k + m) := by
    rintro y ⟨hyh, hyNotA⟩
    have hy_nonneg : 0 ≤ y := by
      by_contra hlt
      push Not at hlt
      exact hyNotA (Or.inl (mem_Iio.2 hlt))
    have hy_Icc : y ∈ Icc (0 : ℝ) 1 := ⟨hy_nonneg, by linarith [hyh.2, hh1]⟩
    have hy_union : y ∈ ⋃ n : ℕ, bumpInterval n := by
      by_contra hnotU
      exact hyNotA (Or.inr ⟨hy_Icc, hnotU⟩)
    obtain ⟨n, hyn⟩ := mem_iUnion.1 hy_union
    have hkn : k ≤ n := by
      by_contra hlt
      push Not at hlt
      have hpow_ge : (1 / 2 : ℝ) ^ k ≤ bumpLeft n := by
        simp only [bumpLeft]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hyh.2, hyn.1]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact mem_iUnion.2 ⟨m, hyn⟩
  have hvol_union : volume (⋃ m : ℕ, bumpInterval (k + m)) =
      ENNReal.ofReal ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
    rw [measure_iUnion (fun i j hij ↦ bumpInterval_pairwise_disjoint (by omega))
      (fun _ ↦ measurableSet_Ioo)]
    have hvol_each : (fun m : ℕ ↦ volume (bumpInterval (k + m))) =
        fun m : ℕ ↦ ENNReal.ofReal (bumpLen (k + m)) := by
      ext m
      rw [bumpInterval, Real.volume_Ioo]
      ring_nf
    rw [hvol_each]
    have hterm : ∀ m : ℕ, bumpLen (k + m) = ((1 / 4 : ℝ) ^ (k + 1)) * ((1 / 4 : ℝ) ^ m) := by
      intro m
      simp only [bumpLen]
      have hexp : 2 * (k + m) + 2 = 2 * (k + 1) + 2 * m := by omega
      rw [hexp, pow_add, pow_mul, pow_mul]
      norm_num
    have hsumm : Summable (fun m : ℕ ↦ bumpLen (k + m)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).congr
        fun m ↦ (hterm m).symm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (bumpLen_pos _).le) hsumm]
    congr 1
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hmeas_le : volume.real (Ioo (0 - h) (0 + h) ∩ A₀ᶜ) ≤ (4 / 3 : ℝ) * h ^ 2 := by
    have hle : volume (Ioo (0 - h) (0 + h) ∩ A₀ᶜ) ≤
        ENNReal.ofReal ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) :=
      (measure_mono hsub).trans_eq hvol_union
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hsq : (1 / 4 : ℝ) ^ (k + 1) ≤ h ^ 2 := by
      have hpow_sq : (1 / 4 : ℝ) ^ (k + 1) = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hpow_sq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
    simp only [measureReal_def]
    linarith
  simp only [idModulus_apply]
  have h2h : 0 < 2 * h := by linarith
  rw [div_le_iff₀ h2h]
  nlinarith

/-- Whenever `γ` satisfies Condition (A), the restriction of `unboundedApproxContFun` to `[0, 1]`
is `γ`-approximately continuous on `[0, 1]`. -/
theorem isModulusApproxContinuousOn_unboundedApproxContFun {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) :
    IsModulusApproxContinuousOn γ (Icc (0 : ℝ) 1)
      ((Icc (0 : ℝ) 1).domRestrict unboundedApproxContFun) := by
  intro x₀
  rcases eq_or_lt_of_le x₀.2.1 with hx₀0 | hx₀_pos
  · let A₀ : Set ℝ := Iio 0 ∪ (Icc 0 1 \ ⋃ n : ℕ, bumpInterval n)
    have hA₀_meas : NullMeasurableSet A₀ volume :=
      (measurableSet_Iio.union
        (measurableSet_Icc.diff (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo))).nullMeasurableSet
    have hx₀_eq : (x₀ : ℝ) = 0 := hx₀0.symm
    refine ⟨A₀, hA₀_meas, ?_, ?_⟩
    · rw [hx₀_eq]
      exact zero_mem_modulusDensityPoints_bumpCompl hγ
    · have hzero_on : EqOn ((Icc (0 : ℝ) 1).domRestrict unboundedApproxContFun) 0
          (Subtype.val ⁻¹' A₀) := by
        intro y hy
        have hy_not_io : (y : ℝ) ∉ Iio 0 := not_lt.2 y.2.1
        have hy_not_U : (y : ℝ) ∉ ⋃ n : ℕ, bumpInterval n := by
          rcases hy with hy1 | hy2
          · exact False.elim (hy_not_io hy1)
          · exact hy2.2
        simp only [domRestrict_apply, Pi.zero_apply]
        exact unboundedApproxContFun_eq_zero_of_notMem hy_not_U
      have hx₀_val : ((Icc (0 : ℝ) 1).domRestrict unboundedApproxContFun) x₀ = 0 := by
        refine hzero_on ?_
        rw [mem_preimage, hx₀_eq]
        exact Or.inr ⟨⟨le_rfl, zero_le_one⟩, fun hU ↦ by
          obtain ⟨n, hn⟩ := mem_iUnion.1 hU
          linarith [(bumpInterval_subset_Ioo n hn).1]⟩
      rw [hx₀_val]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm (eventuallyEq_nhdsWithin_of_eqOn hzero_on))
  · refine ⟨univ, MeasurableSet.univ.nullMeasurableSet, ?_, ?_⟩
    · simp [modulusDensityPoints_univ]
    · rw [preimage_univ, nhdsWithin_univ]
      exact ((continuousAt_unboundedApproxContFun_of_pos hx₀_pos).comp
        continuous_subtype_val.continuousAt).tendsto

/-- `unboundedApproxContFun` is unbounded on `[0, 1]`. -/
theorem not_bddAbove_range_abs_unboundedApproxContFun :
    ¬ BddAbove (Set.range fun x : Icc (0 : ℝ) 1 ↦ |unboundedApproxContFun x|) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  let x : Icc (0 : ℝ) 1 := ⟨bumpCenter n, bumpCenter_mem_Icc n⟩
  have hx : |unboundedApproxContFun x| ≤ M := hM ⟨x, rfl⟩
  have hval : unboundedApproxContFun x = (n : ℝ) + 1 := unboundedApproxContFun_bumpCenter n
  rw [hval, abs_of_pos (by positivity)] at hx
  linarith

/-- If `γ` satisfies Condition (A), there exists a `γ`-approximately continuous function on `[0, 1]`
whose values are unbounded, so `‖·‖_∞` is not finite on $\mathcal{AC}_\gamma([0, 1])$. -/
theorem exists_unbounded_modulusApproxContinuousOn_Icc_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) :
    ∃ f : Icc (0 : ℝ) 1 → ℝ, IsModulusApproxContinuousOn γ (Icc (0 : ℝ) 1) f ∧
      ¬ BddAbove (Set.range fun x : Icc (0 : ℝ) 1 ↦ |f x|) :=
  ⟨(Icc (0 : ℝ) 1).domRestrict unboundedApproxContFun,
    isModulusApproxContinuousOn_unboundedApproxContFun hγ,
    not_bddAbove_range_abs_unboundedApproxContFun⟩

/-! ### Composition with continuous functions -/

/-- If `f : ℝ → ℝ` is `γ`-approximately continuous at `x₀` and `φ : ℝ → ℝ` is continuous at
`f(x₀)`, then `φ ∘ f` is `γ`-approximately continuous at `x₀`. -/
theorem isModulusApproxContinuousAt_comp {γ : ModulusFunction} {f φ : ℝ → ℝ} {x₀ : ℝ}
    (hφ : ContinuousAt φ (f x₀)) (hf : IsModulusApproxContinuousAt γ f x₀) :
    IsModulusApproxContinuousAt γ (φ ∘ f) x₀ := by
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf
  exact ⟨A, hA_meas, hx₀A, hφ.tendsto.comp hf_lim⟩

/-- If `f : ℝ → ℝ` is `γ`-approximately continuous and `φ : ℝ → ℝ` is continuous, then `φ ∘ f` is
`γ`-approximately continuous. -/
theorem isModulusApproxContinuous_comp {γ : ModulusFunction} {f φ : ℝ → ℝ}
    (hφ : Continuous φ) (hf : IsModulusApproxContinuous γ f) :
    IsModulusApproxContinuous γ (φ ∘ f) :=
  fun x₀ ↦ isModulusApproxContinuousAt_comp (hφ.continuousAt) (hf x₀)

/-- If `f : X → ℝ` is `γ`-approximately continuous on `X` and `φ : ℝ → ℝ` is continuous, then
`φ ∘ f` is `γ`-approximately continuous on `X`. -/
theorem isModulusApproxContinuousOn_comp {γ : ModulusFunction} {X : Set ℝ} {f : X → ℝ}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hf : IsModulusApproxContinuousOn γ X f) :
    IsModulusApproxContinuousOn γ X (φ ∘ f) := by
  intro x₀
  obtain ⟨A, hA_meas, hx₀A, hf_lim⟩ := hf x₀
  exact ⟨A, hA_meas, hx₀A, hφ.continuousAt.tendsto.comp hf_lim⟩

end Papers.arxiv_2604_13626

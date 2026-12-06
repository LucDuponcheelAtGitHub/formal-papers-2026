module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BastianiCalculus
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Bastiani $C^\infty$ Calculus on Real Topological Vector Spaces

This module bridges real curve derivatives (`HasTVSDerivAt`) and paper-facing Bastiani directional
$C^k$/$C^\infty$ predicates (`HasIterBastianiDerivOn`, `IsBastianiSmoothOn`, `IsBastianiSmooth`)
directly to `PaperLib.Analysis.Calculus.BastianiCalculus` (`BastianiDiff.*`), supporting the
Fréchet manifold and regular Fréchet Lie group definitions in Chapter 6 (Section 6.3) of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.10926».HasTVSDerivAt`,
  `Papers.«arxiv-2602.10926».hasTVSDerivAt_iff_hasDirectionalDerivAt`,
  `Papers.«arxiv-2602.10926».hasTVSDerivAt_iff_hasDerivAt`: one-variable curve derivative in a real
  TVS and its equivalence with `BastianiDiff.HasDirectionalDerivAt` and Mathlib's `HasDerivAt`.
- `Papers.«arxiv-2602.10926».HasIterBastianiDerivOn`,
  `Papers.«arxiv-2602.10926».IsBastianiSmoothOn`,
  `Papers.«arxiv-2602.10926».IsBastianiSmooth`: paper-facing abbreviations for
  `BastianiDiff.ContDiffOnNat`, `BastianiDiff.ContDiffOn ⊤`, and `BastianiDiff.ContDiff ⊤`.
- `Papers.«arxiv-2602.10926».isBastianiSmooth_pi_iff`,
  `Papers.«arxiv-2602.10926».isBastianiSmooth_submodule_iff`,
  `Papers.«arxiv-2602.10926».isBastianiSmooth_mvPolynomial_eval`,
  `Papers.«arxiv-2602.10926».IsBastianiSmoothOn.comp`,
  `Papers.«arxiv-2602.10926».IsBastianiSmooth.comp`: coordinatewise, closed-subspace, polynomial,
  and chain-rule closure properties derived from `BastianiDiff.*`.

## Source correspondence

Chapter 6, Section 6.3 (Definition 92), lines 3265–3377 of
`arXiv:2602.10926v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open Filter Set Topology

universe u v w

/-! ### 1. Curve Derivatives in Real Topological Vector Spaces -/

section TVSDeriv

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A curve `γ : ℝ → F` into a real topological vector space `F` has derivative `y : F` at `t₀ : ℝ`
if `h⁻¹ • (γ (t₀ + h) - γ t₀) → y` as `h → 0` with `h ≠ 0`. -/
@[nolint defsWithUnderscore]
def HasTVSDerivAt (γ : ℝ → F) (y : F) (t₀ : ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t₀ + h) - γ t₀)) (𝓝[≠] (0 : ℝ)) (𝓝 y)

/-- Definitional expansion of `HasTVSDerivAt`. -/
theorem hasTVSDerivAt_def (γ : ℝ → F) (y : F) (t₀ : ℝ) :
    HasTVSDerivAt γ y t₀ =
      Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t₀ + h) - γ t₀)) (𝓝[≠] (0 : ℝ)) (𝓝 y) :=
  propext Iff.rfl

@[simp, grind =]
theorem hasTVSDerivAt_iff {γ : ℝ → F} {y : F} {t₀ : ℝ} :
    HasTVSDerivAt γ y t₀ ↔
      Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t₀ + h) - γ t₀)) (𝓝[≠] (0 : ℝ)) (𝓝 y) := Iff.rfl

/-- On any real normed space `E`, `HasTVSDerivAt` coincides with Mathlib's `HasDerivAt`. -/
theorem hasTVSDerivAt_iff_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {y : E} {t₀ : ℝ} : HasTVSDerivAt γ y t₀ ↔ HasDerivAt γ y t₀ :=
  hasDerivAt_iff_tendsto_slope_zero.symm

/-- Uniqueness of `HasTVSDerivAt` in a Hausdorff topological vector space. -/
theorem HasTVSDerivAt.unique [T2Space F] {γ : ℝ → F} {y₁ y₂ : F} {t₀ : ℝ}
    (h₁ : HasTVSDerivAt γ y₁ t₀) (h₂ : HasTVSDerivAt γ y₂ t₀) : y₁ = y₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Eventual congruence of `HasTVSDerivAt` when two curves agree near `t₀`. -/
theorem HasTVSDerivAt.congr_of_eventuallyEq {γ₁ γ₂ : ℝ → F} {y : F} {t₀ : ℝ}
    (h : HasTVSDerivAt γ₁ y t₀) (heq : γ₂ =ᶠ[𝓝 t₀] γ₁) : HasTVSDerivAt γ₂ y t₀ := by
  have hc : ContinuousAt (fun h : ℝ ↦ t₀ + h) (0 : ℝ) :=
    (continuous_const.add continuous_id).continuousAt
  have hshift : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[≠] (0 : ℝ)) (𝓝 t₀) := by
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine Filter.Tendsto.congr' ?_ h
  filter_upwards [hshift.eventually heq] with s hs
  simp only [hs, heq.eq_of_nhds]

/-- Every curve with a `HasTVSDerivAt` at `t₀` is continuous at `t₀`. -/
theorem HasTVSDerivAt.continuousAt [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {γ : ℝ → F} {y : F} {t₀ : ℝ} (h : HasTVSDerivAt γ y t₀) : ContinuousAt γ t₀ := by
  let w : ℝ → F := fun s ↦ if s = 0 then y else s⁻¹ • (γ (t₀ + s) - γ t₀)
  have hw0 : Tendsto w (𝓝 0) (𝓝 y) := by
    rw [tendsto_nhds]
    intro U hU hyU
    obtain ⟨V, hV_open, h0V, hVU⟩ := mem_nhdsWithin.mp (h (hU.mem_nhds hyU))
    refine mem_nhds_iff.mpr ⟨V, fun s hsV ↦ ?_, hV_open, h0V⟩
    by_cases hs0 : s = 0
    · simp [w, hs0, hyU]
    · have hsU : s⁻¹ • (γ (t₀ + s) - γ t₀) ∈ U := hVU ⟨hsV, hs0⟩
      simpa [w, hs0] using hsU
  have hγ_eq : ∀ t : ℝ, γ t = γ t₀ + (t - t₀) • w (t - t₀) := fun t ↦ by
    by_cases ht : t = t₀
    · subst ht; simp [w]
    · have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
      simp only [w, hne, ↓reduceIte, add_sub_cancel, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hc : ContinuousAt (fun t : ℝ ↦ t - t₀) t₀ :=
    (continuous_id.sub continuous_const).continuousAt
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by simpa only [sub_self] using hc.tendsto
  have hsum := tendsto_const_nhds (x := γ t₀).add (hsub.smul (hw0.comp hsub))
  simp only [zero_smul, add_zero] at hsum
  exact hsum.congr fun t ↦ (hγ_eq t).symm

/-- Constant curves have zero TVS derivative everywhere. -/
theorem hasTVSDerivAt_const (c : F) (t₀ : ℝ) : HasTVSDerivAt (fun _ : ℝ ↦ c) 0 t₀ := by
  simp [HasTVSDerivAt, tendsto_const_nhds]

/-- A linear ray `t ↦ t • u` has TVS derivative `u` at every `t₀ : ℝ`. -/
theorem hasTVSDerivAt_smul_const (u : F) (t₀ : ℝ) : HasTVSDerivAt (fun t : ℝ ↦ t • u) u t₀ := by
  rw [hasTVSDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
  rw [add_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Sum of two TVS-differentiable curves. -/
theorem HasTVSDerivAt.add [ContinuousAdd F] {γ₁ γ₂ : ℝ → F} {y₁ y₂ : F} {t₀ : ℝ}
    (h₁ : HasTVSDerivAt γ₁ y₁ t₀) (h₂ : HasTVSDerivAt γ₂ y₂ t₀) :
    HasTVSDerivAt (fun t ↦ γ₁ t + γ₂ t) (y₁ + y₂) t₀ := by
  rw [hasTVSDerivAt_iff]
  simpa only [add_sub_add_comm, smul_add] using Filter.Tendsto.add h₁ h₂

/-- Negation of a TVS-differentiable curve. -/
theorem HasTVSDerivAt.neg [ContinuousNeg F] {γ : ℝ → F} {y : F} {t₀ : ℝ}
    (h : HasTVSDerivAt γ y t₀) : HasTVSDerivAt (fun t ↦ -γ t) (-y) t₀ := by
  rw [hasTVSDerivAt_iff]
  have heq : (fun s : ℝ ↦ s⁻¹ • (-γ (t₀ + s) - -γ t₀)) =
      fun s : ℝ ↦ -(s⁻¹ • (γ (t₀ + s) - γ t₀)) := by
    ext s; rw [← smul_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  rw [heq]; exact Filter.Tendsto.neg h

/-- Difference of two TVS-differentiable curves. -/
theorem HasTVSDerivAt.sub [IsTopologicalAddGroup F] {γ₁ γ₂ : ℝ → F} {y₁ y₂ : F} {t₀ : ℝ}
    (h₁ : HasTVSDerivAt γ₁ y₁ t₀) (h₂ : HasTVSDerivAt γ₂ y₂ t₀) :
    HasTVSDerivAt (fun t ↦ γ₁ t - γ₂ t) (y₁ - y₂) t₀ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a TVS-differentiable curve. -/
theorem HasTVSDerivAt.const_smul [ContinuousConstSMul ℝ F] (c : ℝ) {γ : ℝ → F} {y : F} {t₀ : ℝ}
    (h : HasTVSDerivAt γ y t₀) : HasTVSDerivAt (fun t ↦ c • γ t) (c • y) t₀ := by
  rw [hasTVSDerivAt_iff]
  have heq : (fun s : ℝ ↦ s⁻¹ • (c • γ (t₀ + s) - c • γ t₀)) =
      fun s : ℝ ↦ c • (s⁻¹ • (γ (t₀ + s) - γ t₀)) := by ext s; rw [← smul_sub, smul_comm]
  rw [heq]; exact Filter.Tendsto.const_smul h c

/-- Post-composition of a TVS-differentiable curve with a continuous linear map. -/
theorem HasTVSDerivAt.continuousLinearMap_comp {F₂ : Type*}
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    {γ : ℝ → F} {y : F} {t₀ : ℝ} (h : HasTVSDerivAt γ y t₀) (L : F →L[ℝ] F₂) :
    HasTVSDerivAt (fun t ↦ L (γ t)) (L y) t₀ := by
  rw [hasTVSDerivAt_iff]
  have heq : (fun s : ℝ ↦ s⁻¹ • (L (γ (t₀ + s)) - L (γ t₀))) =
      fun s : ℝ ↦ L (s⁻¹ • (γ (t₀ + s) - γ t₀)) := by ext s; rw [← map_sub, map_smul]
  rw [heq]; exact L.continuous.continuousAt.tendsto.comp h

/-- Pre-composition of `γ` with an affine parameter shift `t ↦ a + r * t`. -/
theorem HasTVSDerivAt.comp_affine [ContinuousConstSMul ℝ F] {γ : ℝ → F} {y : F} (a r t₀ : ℝ)
    (h : HasTVSDerivAt γ y (a + r * t₀)) :
    HasTVSDerivAt (fun t ↦ γ (a + r * t)) (r • y) t₀ := by
  by_cases hr : r = 0
  · subst hr; simpa only [zero_mul, add_zero, zero_smul] using hasTVSDerivAt_const (γ a) t₀
  · rw [hasTVSDerivAt_iff]
    have hc : ContinuousAt (fun s : ℝ ↦ r * s) (0 : ℝ) :=
      (continuous_const.mul continuous_id).continuousAt
    have hmap : Tendsto (fun s : ℝ ↦ r * s) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using
        (hc.tendsto.mono_left nhdsWithin_le_nhds),
        eventually_mem_nhdsWithin.mono fun s hs ↦ mul_ne_zero hr hs⟩
    refine (Filter.Tendsto.const_smul (h.comp hmap) r).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    dsimp only [Function.comp_apply]
    have hadd : a + r * (t₀ + s) = (a + r * t₀) + r * s := by ring
    have hmul : r * (r * s)⁻¹ = s⁻¹ := by field_simp [hr, hs]
    rw [hadd, smul_smul, hmul]

/-- Bridge between `HasTVSDerivAt γ y t₀` and `BastianiDiff.HasDirectionalDerivAt` for the curve
`γ : ℝ → F` with derivative operator `ContinuousLinearMap.toSpanSingleton ℝ y : ℝ →L[ℝ] F`. -/
theorem hasTVSDerivAt_iff_hasDirectionalDerivAt [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {γ : ℝ → F} {y : F} {t₀ : ℝ} :
    HasTVSDerivAt γ y t₀ ↔
      BastianiDiff.HasDirectionalDerivAt (fun t : ℝ ↦ γ t)
        (ContinuousLinearMap.toSpanSingleton ℝ y) t₀ := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]
  constructor
  · intro h v
    have h0 : HasTVSDerivAt γ y (t₀ + v * 0) := by simpa only [mul_zero, add_zero] using h
    have haff := hasTVSDerivAt_iff.mp (h0.comp_affine t₀ v 0)
    simp only [ContinuousLinearMap.toSpanSingleton_apply]
    simpa only [zero_add, mul_zero, add_zero, smul_eq_mul, mul_comm] using haff
  · intro h
    rw [hasTVSDerivAt_iff]
    simpa only [smul_eq_mul, mul_one, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      h 1

/-- Coordinatewise characterization of `HasTVSDerivAt` into a product `∀ i : ι, G i`. -/
theorem hasTVSDerivAt_pi_iff {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)] [∀ i, TopologicalSpace (G i)]
    {γ : ℝ → ∀ i, G i} {y : ∀ i, G i} {t₀ : ℝ} :
    HasTVSDerivAt γ y t₀ ↔ ∀ i : ι, HasTVSDerivAt (fun t ↦ γ t i) (y i) t₀ := by
  simp only [hasTVSDerivAt_iff, tendsto_pi_nhds, Pi.smul_apply, Pi.sub_apply]

/-- Characterization of `HasTVSDerivAt` for a curve into a pair `F × F₂`. -/
theorem hasTVSDerivAt_prodMk_iff {F₂ : Type*}
    [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    {γ₁ : ℝ → F} {γ₂ : ℝ → F₂} {y₁ : F} {y₂ : F₂} {t₀ : ℝ} :
    HasTVSDerivAt (fun t ↦ (γ₁ t, γ₂ t)) (y₁, y₂) t₀ ↔
      HasTVSDerivAt γ₁ y₁ t₀ ∧ HasTVSDerivAt γ₂ y₂ t₀ := by
  simp only [hasTVSDerivAt_iff, Prod.tendsto_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub]

/-- Characterization of `HasTVSDerivAt` into a submodule `S : Submodule ℝ F`. -/
theorem hasTVSDerivAt_submodule_iff {S : Submodule ℝ F} {γ : ℝ → S} {y : S} {t₀ : ℝ} :
    HasTVSDerivAt γ y t₀ ↔ HasTVSDerivAt (fun t ↦ (γ t : F)) (y : F) t₀ := by
  simp only [hasTVSDerivAt_iff, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]; rfl

end TVSDeriv

/-! ### 2. Bastiani Directional $C^k$ and $C^\infty$ Calculus via `BastianiDiff` -/

section BastianiCalculus

variable {E : Type u} {F : Type v}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

/-- Iterated Bastiani directional differentiability of order `k : ℕ` on a subset `U : Set E`
between real topological vector spaces `E` and `F`, delegating to `BastianiDiff.ContDiffOnNat`. -/
@[nolint defsWithUnderscore]
abbrev HasIterBastianiDerivOn (k : ℕ) (f : E → F) (U : Set E) : Prop :=
  BastianiDiff.ContDiffOnNat k f U

/-- A map `f : E → F` is Bastiani-smooth ($C^\infty$) on `U : Set E` if it is
`BastianiDiff.ContDiffOn ⊤ f U`. -/
@[nolint defsWithUnderscore]
abbrev IsBastianiSmoothOn (f : E → F) (U : Set E) : Prop :=
  BastianiDiff.ContDiffOn ⊤ f U

/-- A map `f : E → F` is globally Bastiani-smooth ($C^\infty$) if it is
`BastianiDiff.ContDiff ⊤ f`. -/
@[nolint defsWithUnderscore]
abbrev IsBastianiSmooth (f : E → F) : Prop :=
  BastianiDiff.ContDiff ⊤ f

theorem hasIterBastianiDerivOn_zero_iff {f : E → F} {U : Set E} :
    HasIterBastianiDerivOn 0 f U ↔ ContinuousOn f U :=
  BastianiDiff.contDiffOnNat_zero

theorem hasIterBastianiDerivOn_succ_iff {k : ℕ} {f : E → F} {U : Set E} :
    HasIterBastianiDerivOn (k + 1) f U ↔
      ContinuousOn f U ∧ ∃ df : E → E →L[ℝ] F,
        (∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt f (df x) x) ∧
        HasIterBastianiDerivOn k (fun p : E × E ↦ df p.1 p.2) (U ×ˢ (Set.univ : Set E)) :=
  BastianiDiff.contDiffOnNat_succ

/-- Definitional expansion of `IsBastianiSmoothOn`. -/
theorem isBastianiSmoothOn_def (f : E → F) (U : Set E) :
    IsBastianiSmoothOn f U = ∀ k : ℕ, HasIterBastianiDerivOn k f U :=
  propext BastianiDiff.contDiffOn_top_iff

theorem isBastianiSmoothOn_iff {f : E → F} {U : Set E} :
    IsBastianiSmoothOn f U ↔ ∀ k : ℕ, HasIterBastianiDerivOn k f U :=
  BastianiDiff.contDiffOn_top_iff

/-- Definitional expansion of `IsBastianiSmooth`. -/
theorem isBastianiSmooth_def (f : E → F) : IsBastianiSmooth f = IsBastianiSmoothOn f Set.univ :=
  BastianiDiff.contDiff_def ⊤ f

theorem isBastianiSmooth_iff {f : E → F} :
    IsBastianiSmooth f ↔ ∀ k : ℕ, HasIterBastianiDerivOn k f Set.univ :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.trans BastianiDiff.contDiffOn_top_iff

/-- Every `HasIterBastianiDerivOn k f U` implies `ContinuousOn f U`. -/
theorem HasIterBastianiDerivOn.continuousOn {k : ℕ} {f : E → F} {U : Set E}
    (hf : HasIterBastianiDerivOn k f U) : ContinuousOn f U :=
  (BastianiDiff.contDiffOn_nat_iff.mpr hf).continuousOn

/-- Every Bastiani-smooth map on `U` is continuous on `U`. -/
theorem IsBastianiSmoothOn.continuousOn {f : E → F} {U : Set E} (hf : IsBastianiSmoothOn f U) :
    ContinuousOn f U :=
  BastianiDiff.ContDiffOn.continuousOn hf

/-- Every globally Bastiani-smooth map is continuous. -/
theorem IsBastianiSmooth.continuous {f : E → F} (hf : IsBastianiSmooth f) : Continuous f :=
  BastianiDiff.ContDiff.continuous hf

/-- Monotonicity of `HasIterBastianiDerivOn` with respect to subset inclusion. -/
theorem HasIterBastianiDerivOn.mono {k : ℕ} {f : E → F} {U V : Set E}
    (hf : HasIterBastianiDerivOn k f V) (hUV : U ⊆ V) : HasIterBastianiDerivOn k f U :=
  BastianiDiff.contDiffOn_nat_iff.mp ((BastianiDiff.contDiffOn_nat_iff.mpr hf).mono hUV)

/-- Restricting a Bastiani-smooth map to a subset preserves Bastiani smoothness. -/
theorem IsBastianiSmoothOn.mono {f : E → F} {U V : Set E} (hf : IsBastianiSmoothOn f V)
    (hUV : U ⊆ V) : IsBastianiSmoothOn f U :=
  BastianiDiff.ContDiffOn.mono hf hUV

/-- Every globally Bastiani-smooth map is Bastiani-smooth on any subset `U`. -/
theorem IsBastianiSmooth.isBastianiSmoothOn {f : E → F} (hf : IsBastianiSmooth f) (U : Set E) :
    IsBastianiSmoothOn f U :=
  BastianiDiff.ContDiff.contDiffOn hf

/-- Lowering the differentiability order from `k + 1` to `k`. -/
theorem HasIterBastianiDerivOn.of_succ {k : ℕ} {f : E → F} {U : Set E}
    (hf : HasIterBastianiDerivOn (k + 1) f U) : HasIterBastianiDerivOn k f U :=
  BastianiDiff.contDiffOn_nat_iff.mp
    ((BastianiDiff.contDiffOn_nat_iff.mpr hf).of_le (Nat.cast_le.mpr (Nat.le_succ k)))

/-- Congruence of `HasIterBastianiDerivOn` for two maps agreeing on an open set `U`. -/
theorem HasIterBastianiDerivOn.congr_of_isOpen [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsTopologicalAddGroup F] {k : ℕ} {f₁ f₂ : E → F} {U : Set E}
    (hU : IsOpen U) (hEq : Set.EqOn f₁ f₂ U)
    (hf₁ : HasIterBastianiDerivOn k f₁ U) : HasIterBastianiDerivOn k f₂ U :=
  BastianiDiff.contDiffOn_nat_iff.mp
    ((BastianiDiff.contDiffOn_nat_iff.mpr hf₁).congr hU fun _ hx ↦ (hEq hx).symm)

/-- Congruence of `IsBastianiSmoothOn` for two maps agreeing on an open set `U`. -/
theorem IsBastianiSmoothOn.congr_of_isOpen [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [IsTopologicalAddGroup F] {f₁ f₂ : E → F} {U : Set E}
    (hU : IsOpen U) (hEq : Set.EqOn f₁ f₂ U)
    (hf₁ : IsBastianiSmoothOn f₁ U) : IsBastianiSmoothOn f₂ U :=
  BastianiDiff.ContDiffOn.congr hU hf₁ fun _ hx ↦ (hEq hx).symm

/-- Every continuous linear map `L : E →L[ℝ] F` has iterated Bastiani derivatives of all orders. -/
theorem hasIterBastianiDerivOn_continuousLinearMap [IsTopologicalAddGroup F]
    (k : ℕ) (L : E →L[ℝ] F) (U : Set E) :
    HasIterBastianiDerivOn k L U :=
  BastianiDiff.contDiffOn_nat_iff.mp (BastianiDiff.ContDiffOn.clm L)

/-- Every continuous linear map `L : E →L[ℝ] F` is Bastiani-smooth on any `U`. -/
theorem isBastianiSmoothOn_continuousLinearMap [IsTopologicalAddGroup F]
    (L : E →L[ℝ] F) (U : Set E) :
    IsBastianiSmoothOn L U :=
  BastianiDiff.ContDiffOn.clm L

/-- Every continuous linear map `L : E →L[ℝ] F` is globally Bastiani-smooth. -/
theorem isBastianiSmooth_continuousLinearMap [IsTopologicalAddGroup F] (L : E →L[ℝ] F) :
    IsBastianiSmooth L :=
  BastianiDiff.ContDiff.clm L

/-- The identity map on any real topological vector space is Bastiani-smooth. -/
theorem isBastianiSmooth_id [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] :
    IsBastianiSmooth (id : E → E) :=
  BastianiDiff.ContDiff.id

/-- Constant maps have iterated Bastiani derivatives of all orders. -/
theorem hasIterBastianiDerivOn_const [IsTopologicalAddGroup F] (k : ℕ) (c : F) (U : Set E) :
    HasIterBastianiDerivOn k (fun _ : E ↦ c) U :=
  BastianiDiff.contDiffOn_nat_iff.mp (BastianiDiff.ContDiffOn.const c)

/-- Constant maps are globally Bastiani-smooth. -/
theorem isBastianiSmooth_const [IsTopologicalAddGroup F] (c : F) :
    IsBastianiSmooth (fun _ : E ↦ c) :=
  BastianiDiff.ContDiff.const c

/-- Pre-composition with a continuous linear map preserves `HasIterBastianiDerivOn`. -/
theorem HasIterBastianiDerivOn.comp_continuousLinearMap {E₂ : Type w}
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] {k : ℕ} {f : E₂ → F} {V : Set E₂}
    (hf : HasIterBastianiDerivOn k f V) (L : E →L[ℝ] E₂) {U : Set E} (hmaps : Set.MapsTo L U V) :
    HasIterBastianiDerivOn k (fun x ↦ f (L x)) U :=
  BastianiDiff.contDiffOn_nat_iff.mp ((BastianiDiff.contDiffOn_nat_iff.mpr hf).comp_clm L hmaps)

/-- Pre-composition with a continuous linear map preserves `IsBastianiSmoothOn`. -/
theorem IsBastianiSmoothOn.comp_continuousLinearMap {E₂ : Type w}
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] {f : E₂ → F} {V : Set E₂}
    (hf : IsBastianiSmoothOn f V) (L : E →L[ℝ] E₂) {U : Set E} (hmaps : Set.MapsTo L U V) :
    IsBastianiSmoothOn (fun x ↦ f (L x)) U :=
  BastianiDiff.ContDiffOn.comp_clm L hf hmaps

/-- Pre-composition with a continuous linear map preserves `IsBastianiSmooth`. -/
theorem IsBastianiSmooth.comp_continuousLinearMap {E₂ : Type w}
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂] {f : E₂ → F}
    (hf : IsBastianiSmooth f) (L : E →L[ℝ] E₂) :
    IsBastianiSmooth (fun x ↦ f (L x)) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf).comp_clm L (Set.mapsTo_univ L Set.univ))

/-- Post-composition with a continuous linear map preserves `HasIterBastianiDerivOn`. -/
theorem HasIterBastianiDerivOn.continuousLinearMap_comp [IsTopologicalAddGroup F]
    {F₂ : Type w} [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂]
    {k : ℕ} {f : E → F} {U : Set E}
    (hf : HasIterBastianiDerivOn k f U) (M : F →L[ℝ] F₂) :
    HasIterBastianiDerivOn k (fun x ↦ M (f x)) U :=
  BastianiDiff.contDiffOn_nat_iff.mp ((BastianiDiff.contDiffOn_nat_iff.mpr hf).clm_comp M)

/-- Sum of two `HasIterBastianiDerivOn` maps. -/
theorem HasIterBastianiDerivOn.add [IsTopologicalAddGroup F] {k : ℕ} {f g : E → F} {U : Set E}
    (hf : HasIterBastianiDerivOn k f U) (hg : HasIterBastianiDerivOn k g U) :
    HasIterBastianiDerivOn k (fun x ↦ f x + g x) U :=
  BastianiDiff.contDiffOn_nat_iff.mp
    ((BastianiDiff.contDiffOn_nat_iff.mpr hf).add (BastianiDiff.contDiffOn_nat_iff.mpr hg))

/-- Negation of a `HasIterBastianiDerivOn` map. -/
theorem HasIterBastianiDerivOn.neg [IsTopologicalAddGroup F] {k : ℕ} {f : E → F} {U : Set E}
    (hf : HasIterBastianiDerivOn k f U) : HasIterBastianiDerivOn k (fun x ↦ -f x) U :=
  BastianiDiff.contDiffOn_nat_iff.mp (BastianiDiff.contDiffOn_nat_iff.mpr hf).neg

/-- Difference of two `HasIterBastianiDerivOn` maps. -/
theorem HasIterBastianiDerivOn.sub [IsTopologicalAddGroup F] {k : ℕ} {f g : E → F} {U : Set E}
    (hf : HasIterBastianiDerivOn k f U) (hg : HasIterBastianiDerivOn k g U) :
    HasIterBastianiDerivOn k (fun x ↦ f x - g x) U :=
  BastianiDiff.contDiffOn_nat_iff.mp
    ((BastianiDiff.contDiffOn_nat_iff.mpr hf).sub (BastianiDiff.contDiffOn_nat_iff.mpr hg))

/-- Scalar multiple of a `HasIterBastianiDerivOn` map. -/
theorem HasIterBastianiDerivOn.const_smul [IsTopologicalAddGroup F] (c : ℝ) {k : ℕ}
    {f : E → F} {U : Set E} (hf : HasIterBastianiDerivOn k f U) :
    HasIterBastianiDerivOn k (fun x ↦ c • f x) U :=
  BastianiDiff.contDiffOn_nat_iff.mp ((BastianiDiff.contDiffOn_nat_iff.mpr hf).const_smul c)

/-- Sum of two Bastiani-smooth maps on `U`. -/
theorem IsBastianiSmoothOn.add [IsTopologicalAddGroup F] {f g : E → F} {U : Set E}
    (hf : IsBastianiSmoothOn f U) (hg : IsBastianiSmoothOn g U) :
    IsBastianiSmoothOn (fun x ↦ f x + g x) U :=
  BastianiDiff.ContDiffOn.add hf hg

/-- Negation of a Bastiani-smooth map on `U`. -/
theorem IsBastianiSmoothOn.neg [IsTopologicalAddGroup F] {f : E → F} {U : Set E}
    (hf : IsBastianiSmoothOn f U) : IsBastianiSmoothOn (fun x ↦ -f x) U :=
  BastianiDiff.ContDiffOn.neg hf

/-- Difference of two Bastiani-smooth maps on `U`. -/
theorem IsBastianiSmoothOn.sub [IsTopologicalAddGroup F] {f g : E → F} {U : Set E}
    (hf : IsBastianiSmoothOn f U) (hg : IsBastianiSmoothOn g U) :
    IsBastianiSmoothOn (fun x ↦ f x - g x) U :=
  BastianiDiff.ContDiffOn.sub hf hg

/-- Scalar multiple of a Bastiani-smooth map on `U`. -/
theorem IsBastianiSmoothOn.const_smul [IsTopologicalAddGroup F] (c : ℝ) {f : E → F} {U : Set E}
    (hf : IsBastianiSmoothOn f U) : IsBastianiSmoothOn (fun x ↦ c • f x) U :=
  BastianiDiff.ContDiffOn.const_smul c hf

/-- Sum of two globally Bastiani-smooth maps. -/
theorem IsBastianiSmooth.add [IsTopologicalAddGroup F] {f g : E → F}
    (hf : IsBastianiSmooth f) (hg : IsBastianiSmooth g) :
    IsBastianiSmooth (fun x ↦ f x + g x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    (BastianiDiff.ContDiffOn.add (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf)
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hg))

/-- Negation of a globally Bastiani-smooth map. -/
theorem IsBastianiSmooth.neg [IsTopologicalAddGroup F] {f : E → F} (hf : IsBastianiSmooth f) :
    IsBastianiSmooth (fun x ↦ -f x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    (BastianiDiff.ContDiffOn.neg (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf))

/-- Difference of two globally Bastiani-smooth maps. -/
theorem IsBastianiSmooth.sub [IsTopologicalAddGroup F] {f g : E → F}
    (hf : IsBastianiSmooth f) (hg : IsBastianiSmooth g) :
    IsBastianiSmooth (fun x ↦ f x - g x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    (BastianiDiff.ContDiffOn.sub (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf)
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hg))

/-- Scalar multiple of a globally Bastiani-smooth map. -/
theorem IsBastianiSmooth.const_smul [IsTopologicalAddGroup F] (c : ℝ) {f : E → F}
    (hf : IsBastianiSmooth f) : IsBastianiSmooth (fun x ↦ c • f x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    (BastianiDiff.ContDiffOn.const_smul c (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf))

/-- Finite sum of globally Bastiani-smooth maps. -/
theorem isBastianiSmooth_sum [IsTopologicalAddGroup F] {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, IsBastianiSmooth (f i)) : IsBastianiSmooth (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBastianiSmooth_const (0 : F)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise product of two real-valued `HasIterBastianiDerivOn` functions. -/
theorem HasIterBastianiDerivOn.mul {k : ℕ} {f g : E → ℝ} {U : Set E}
    (hf : HasIterBastianiDerivOn k f U) (hg : HasIterBastianiDerivOn k g U) :
    HasIterBastianiDerivOn k (fun x ↦ f x * g x) U :=
  BastianiDiff.contDiffOn_nat_iff.mp
    ((BastianiDiff.contDiffOn_nat_iff.mpr hf).smul (BastianiDiff.contDiffOn_nat_iff.mpr hg))

/-- Pointwise product of two real-valued Bastiani-smooth functions on `U`. -/
theorem IsBastianiSmoothOn.mul {f g : E → ℝ} {U : Set E}
    (hf : IsBastianiSmoothOn f U) (hg : IsBastianiSmoothOn g U) :
    IsBastianiSmoothOn (fun x ↦ f x * g x) U :=
  BastianiDiff.ContDiffOn.smul hf hg

/-- Pointwise product of two real-valued Bastiani-smooth functions is Bastiani-smooth. -/
theorem IsBastianiSmooth.mul {f g : E → ℝ} (hf : IsBastianiSmooth f) (hg : IsBastianiSmooth g) :
    IsBastianiSmooth (fun x ↦ f x * g x) :=
  BastianiDiff.ContDiff.smul hf hg

/-- Natural-number power of a real-valued Bastiani-smooth function is Bastiani-smooth. -/
theorem IsBastianiSmooth.pow {f : E → ℝ} (hf : IsBastianiSmooth f) (m : ℕ) :
    IsBastianiSmooth (fun x ↦ f x ^ m) := by
  induction m with
  | zero => simpa using isBastianiSmooth_const (1 : ℝ)
  | succ _ ih => simp_rw [pow_succ]; exact ih.mul hf

/-- Any multivariate polynomial combination of real-valued Bastiani-smooth functions is smooth. -/
theorem isBastianiSmooth_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℝ) {φ : σ → E → ℝ}
    (hφ : ∀ s : σ, IsBastianiSmooth (φ s)) :
    IsBastianiSmooth (fun x ↦ MvPolynomial.eval (fun s ↦ φ s x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using isBastianiSmooth_const a
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ s hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hφ s)

/-- Characterization of `HasIterBastianiDerivOn` into a binary product `F × F₂`. -/
theorem hasIterBastianiDerivOn_prodMk_iff [IsTopologicalAddGroup F]
    {F₂ : Type w} [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂]
    {k : ℕ} {f₁ : E → F} {f₂ : E → F₂} {U : Set E} :
    HasIterBastianiDerivOn k (fun x ↦ (f₁ x, f₂ x)) U ↔
      HasIterBastianiDerivOn k f₁ U ∧ HasIterBastianiDerivOn k f₂ U := by
  simp only [← BastianiDiff.contDiffOn_nat_iff]
  exact ⟨fun h ↦ ⟨BastianiDiff.ContDiffOn.clm_comp (ContinuousLinearMap.fst ℝ F F₂) h,
      BastianiDiff.ContDiffOn.clm_comp (ContinuousLinearMap.snd ℝ F F₂) h⟩,
    fun ⟨h₁, h₂⟩ ↦ BastianiDiff.ContDiffOn.prodMk h₁ h₂⟩

/-- Characterization of `IsBastianiSmoothOn` into a binary product `F × F₂`. -/
theorem isBastianiSmoothOn_prodMk_iff [IsTopologicalAddGroup F]
    {F₂ : Type w} [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂]
    {f₁ : E → F} {f₂ : E → F₂} {U : Set E} :
    IsBastianiSmoothOn (fun x ↦ (f₁ x, f₂ x)) U ↔
      IsBastianiSmoothOn f₁ U ∧ IsBastianiSmoothOn f₂ U :=
  ⟨fun h ↦ ⟨BastianiDiff.ContDiffOn.clm_comp (ContinuousLinearMap.fst ℝ F F₂) h,
      BastianiDiff.ContDiffOn.clm_comp (ContinuousLinearMap.snd ℝ F F₂) h⟩,
    fun ⟨h₁, h₂⟩ ↦ BastianiDiff.ContDiffOn.prodMk h₁ h₂⟩

/-- Characterization of `IsBastianiSmooth` into a binary product `F × F₂`. -/
theorem isBastianiSmooth_prodMk_iff [IsTopologicalAddGroup F]
    {F₂ : Type w} [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul ℝ F₂]
    {f₁ : E → F} {f₂ : E → F₂} :
    IsBastianiSmooth (fun x ↦ (f₁ x, f₂ x)) ↔ IsBastianiSmooth f₁ ∧ IsBastianiSmooth f₂ := by
  simp only [IsBastianiSmooth, BastianiDiff.contDiff_iff_contDiffOn_univ]
  exact isBastianiSmoothOn_prodMk_iff

/-- Coordinatewise characterization of `HasIterBastianiDerivOn` into `∀ i : ι, G i`. -/
theorem hasIterBastianiDerivOn_pi_iff {ι : Type v} {G : ι → Type w}
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalAddGroup (G i)] [∀ i, ContinuousSMul ℝ (G i)]
    {k : ℕ} {f : E → ∀ i, G i} {U : Set E} :
    HasIterBastianiDerivOn k f U ↔ ∀ i : ι, HasIterBastianiDerivOn k (fun x ↦ f x i) U := by
  simp only [← BastianiDiff.contDiffOn_nat_iff]
  exact BastianiDiff.contDiffOn_pi

/-- Coordinatewise characterization of `IsBastianiSmoothOn` into `∀ i : ι, G i`. -/
theorem isBastianiSmoothOn_pi_iff {ι : Type v} {G : ι → Type w}
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalAddGroup (G i)] [∀ i, ContinuousSMul ℝ (G i)]
    {f : E → ∀ i, G i} {U : Set E} :
    IsBastianiSmoothOn f U ↔ ∀ i : ι, IsBastianiSmoothOn (fun x ↦ f x i) U :=
  BastianiDiff.contDiffOn_pi

/-- Coordinatewise characterization of `IsBastianiSmooth` into `∀ i : ι, G i`. -/
theorem isBastianiSmooth_pi_iff {ι : Type v} {G : ι → Type w}
    [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalAddGroup (G i)] [∀ i, ContinuousSMul ℝ (G i)]
    {f : E → ∀ i, G i} : IsBastianiSmooth f ↔ ∀ i : ι, IsBastianiSmooth (fun x ↦ f x i) :=
  BastianiDiff.contDiff_pi

/-- Characterization of `HasIterBastianiDerivOn` on `Set.univ` into a closed submodule `S`. -/
theorem hasIterBastianiDerivOn_univ_submodule_iff
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsTopologicalAddGroup F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {k : ℕ} {f : E → S} :
    HasIterBastianiDerivOn k f Set.univ ↔
      HasIterBastianiDerivOn k (fun x ↦ (f x : F)) Set.univ := by
  simp only [← BastianiDiff.contDiffOn_nat_iff]
  exact (BastianiDiff.contDiffOn_subtypeVal_iff hS isOpen_univ).symm

/-- A map on an open set `U` into a closed linear subspace `S : Submodule ℝ F` is Bastiani-smooth
iff its composition with `Subtype.val : S → F` is Bastiani-smooth on `U`. -/
theorem isBastianiSmoothOn_submodule_iff
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsTopologicalAddGroup F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {f : E → S} {U : Set E} (hU : IsOpen U) :
    IsBastianiSmoothOn f U ↔ IsBastianiSmoothOn (fun x ↦ (f x : F)) U :=
  (BastianiDiff.contDiffOn_subtypeVal_iff hS hU).symm

/-- A map into a closed linear subspace `S : Submodule ℝ F` is Bastiani-smooth iff its composition
with `Subtype.val : S → F` is Bastiani-smooth. -/
theorem isBastianiSmooth_submodule_iff
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsTopologicalAddGroup F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {f : E → S} :
    IsBastianiSmooth f ↔ IsBastianiSmooth (fun x ↦ (f x : F)) := by
  simp only [IsBastianiSmooth, BastianiDiff.contDiff_iff_contDiffOn_univ]
  exact (BastianiDiff.contDiffOn_subtypeVal_iff hS isOpen_univ).symm

/-- **Bastiani Chain Rule** (`HasIterBastianiDerivOn.comp`): composition of `HasIterBastianiDerivOn`
maps on open domains between locally convex (`PolynormableSpace ℝ`) spaces. -/
theorem HasIterBastianiDerivOn.comp {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃] [PolynormableSpace ℝ E₃]
    {k : ℕ} {U : Set E₁} {V : Set E₂} (hU : IsOpen U) (hV : IsOpen V)
    {f : E₁ → E₂} {g : E₂ → E₃} (hmaps : Set.MapsTo f U V)
    (hf : HasIterBastianiDerivOn k f U) (hg : HasIterBastianiDerivOn k g V) :
    HasIterBastianiDerivOn k (g ∘ f) U := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ E₃
  exact BastianiDiff.contDiffOn_nat_iff.mp
    ((BastianiDiff.contDiffOn_nat_iff.mpr hg).comp (BastianiDiff.contDiffOn_nat_iff.mpr hf)
      hU hV hmaps)

/-- **Bastiani Chain Rule** (`IsBastianiSmoothOn.comp`). -/
theorem IsBastianiSmoothOn.comp {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃] [PolynormableSpace ℝ E₃]
    {U : Set E₁} {V : Set E₂} (hU : IsOpen U) (hV : IsOpen V)
    {f : E₁ → E₂} {g : E₂ → E₃} (hmaps : Set.MapsTo f U V)
    (hf : IsBastianiSmoothOn f U) (hg : IsBastianiSmoothOn g V) :
    IsBastianiSmoothOn (g ∘ f) U := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ E₃
  exact BastianiDiff.ContDiffOn.comp hg hf hU hV hmaps

/-- **Global Bastiani Chain Rule** (`IsBastianiSmooth.comp`). -/
theorem IsBastianiSmooth.comp {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃] [PolynormableSpace ℝ E₃]
    {f : E₁ → E₂} {g : E₂ → E₃} (hf : IsBastianiSmooth f) (hg : IsBastianiSmooth g) :
    IsBastianiSmooth (g ∘ f) := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ E₃
  exact BastianiDiff.ContDiff.comp hg hf

end BastianiCalculus

end Papers.arxiv_2602_10926

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinzenz Thoma, Zebang Shen, Niao He, "On
   the Connectedness of Sublevel Sets in Invex Optimization", arXiv:2604.12045v1,
   https://arxiv.org/abs/2604.12045. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import Papers.arxiv_2604_12045.Prerequisites.Optimization.VariationalAnalysis.AlphaPLGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Connected Sublevel Sets of Invex Functions

This module formalizes Section 2 and the accompanying $\alpha$-PL growth appendix of Vinzenz
Thoma, Zebang Shen, and Niao He, *On the Connectedness of Sublevel Sets in Invex Optimization*
(`arXiv:2604.12045v1`) on canonical `EuclideanSpace ℝ (Fin n)` and proper normed space carriers
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_12045.IsInvexEucl`, `Papers.arxiv_2604_12045.IsIncaveEucl`,
  `Papers.arxiv_2604_12045.IsInvexOnEucl`: Euclidean gradient formulations of differential
  invexity, incavity, and open-domain invexity, with stationary-point equivalences, convex-cone
  closure under shared kernels, and monotone convex/concave composition properties.
- `Papers.arxiv_2604_12045.figInvexCounterexample`: planar invex function with disconnected
  global minimizer set `{p | p 1 = 1 ∨ p 1 = -1}` showing asymptotic growth is necessary.
- `Papers.arxiv_2604_12045.katriel_mountain_pass_eucl`: Katriel's topological mountain pass
  theorem on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2604_12045.isPreconnected_sublevelOn_of_isDiffInvexOn`,
  `Papers.arxiv_2604_12045.isConnected_sublevelOn_of_isDiffInvexOn`,
  `Papers.arxiv_2604_12045.isPreconnected_sublevel_of_isDiffInvex`,
  `Papers.arxiv_2604_12045.isConnected_sublevel_of_isDiffInvex`,
  `Papers.arxiv_2604_12045.isConnected_globalMinima_of_isDiffInvex`,
  `Papers.arxiv_2604_12045.isPreconnected_superlevel_of_isDiffIncave`,
  `Papers.arxiv_2604_12045.isConnected_superlevel_of_isDiffIncave`,
  `Papers.arxiv_2604_12045.isConnected_globalMaxima_of_isDiffIncave` (plus Euclidean aliases
  `isPreconnected_sublevel_invex`, `isConnected_sublevel_invex`, `isConnected_globalMinima_invex`,
  `isPreconnected_superlevel_incave`, `isConnected_superlevel_incave`,
  `isConnected_globalMaxima_incave`, `isConnected_sublevelOn_invex`): connectedness of sublevels,
  superlevels, optimal sets, and open-domain sublevels (capturing the stabilizing LQR domain
  remark).
- `Papers.arxiv_2604_12045.HasAlphaPLEucl`, `Papers.arxiv_2604_12045.HasLocalAlphaPLEucl`,
  `Papers.arxiv_2604_12045.hasLocalAlphaGrowth_of_hasLocalAlphaPLEucl`,
  `Papers.arxiv_2604_12045.hasAlphaGrowth_of_hasAlphaPLEucl`,
  `Papers.arxiv_2604_12045.increasingAtInfinity_of_hasAlphaGrowth_isBounded`,
  `Papers.arxiv_2604_12045.isPreconnected_sublevel_of_hasAlphaPL`,
  `Papers.arxiv_2604_12045.isConnected_sublevel_of_hasAlphaPL`,
  `Papers.arxiv_2604_12045.isConnected_globalMinima_of_hasAlphaPL`,
  `Papers.arxiv_2604_12045.isPreconnected_sublevel_alphaPL`,
  `Papers.arxiv_2604_12045.isConnected_sublevel_alphaPL`,
  `Papers.arxiv_2604_12045.isConnected_globalMinima_alphaPL`: $\alpha$-PL gradient dominance,
  $\frac{\alpha}{\alpha - 1}$-growth, and sublevel/minimizer connectedness, plus non-vacuity
  checks in dimension `n = 2`.

## Source correspondence

Corresponds to `chapters/sublevel.tex` and
`chapters/appendix.tex` (`526–596`):
- `sublevel.tex:6-12`: `IsInvexEucl`, `IsIncaveEucl`, cone closure, convex/concave composition.
- `fig:invex` (`sublevel.tex:21-26`): `figInvexCounterexample`,
  `figInvexCounterexample_minima_eq`, `not_isConnected_minima_figInvexCounterexample`.
- `thm:katriel` (`sublevel.tex:30-37`): `katriel_mountain_pass_eucl`.
- `thm:main` (`sublevel.tex:39-43`), `fig:setSconstruction` (`sublevel.tex:46-125`), & superlevel
  remark (`sublevel.tex:129-131`): `isPreconnected_sublevel_of_isDiffInvex`,
  `isConnected_sublevel_of_isDiffInvex`, `isConnected_globalMinima_of_isDiffInvex`,
  `isPreconnected_superlevel_of_isDiffIncave`, `isConnected_superlevel_of_isDiffIncave`,
  `isConnected_globalMaxima_of_isDiffIncave`, and their `*invex`/`*incave` Euclidean forms.
- `def:aPL` (`sublevel.tex:139-145`): `HasAlphaPLEucl`.
- `lem:PLgrowth` (`appendix.tex:526-596`): `HasLocalAlphaPLEucl`,
  `hasLocalAlphaGrowth_of_hasLocalAlphaPLEucl`, `hasAlphaGrowth_of_hasAlphaPLEucl`.
- `prop:PLconnect` (`sublevel.tex:149-156`): `increasingAtInfinity_of_hasAlphaGrowth_isBounded`,
  `isPreconnected_sublevel_of_hasAlphaPL`, `isConnected_sublevel_of_hasAlphaPL`,
  `isConnected_globalMinima_of_hasAlphaPL`, `isPreconnected_sublevel_alphaPL`,
  `isConnected_sublevel_alphaPL`, `isConnected_globalMinima_alphaPL`.
- LQR open-domain remark (`sublevel.tex:160-162`): `IsInvexOnEucl`,
  `isPreconnected_sublevelOn_of_isDiffInvexOn`, `isConnected_sublevelOn_of_isDiffInvexOn`,
  `isConnected_sublevelOn_invex`.

## Formalization Notes

In `sublevel.tex:12`, the parenthetical remark states that incave functions are closed under
composition with monotone decreasing concave functions; the valid closure law preserves incavity
under monotone increasing concave functions, whereas composing an invex function with a monotone
decreasing concave function yields an incave function. Both valid composition laws and a concrete
counterexample to the literal parenthetical wording are formalized below.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2604_12045

/-! ### Gradient and infimum helpers on Euclidean space -/

section Helpers

private lemma inner_gradient_eq_fderiv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ f x, v⟫_ℝ = fderiv ℝ f x v := by
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ f x) = fderiv ℝ f x := by
    rw [gradient, LinearIsometryEquiv.apply_symm_apply]
  rw [← hdual, InnerProductSpace.toDual_apply_apply]

private lemma gradient_eq_zero_iff_fderiv_eq_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ f x = 0 ↔ fderiv ℝ f x = 0 := by
  rw [← toDual_gradient, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)]

private lemma norm_gradient_eq_norm_fderiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma gradient_neg_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (-f) x = -∇ f x := by
  rw [gradient, fderiv_neg, map_neg, gradient]

private lemma deriv_mul_sub_le_of_convexOn {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) (u v : ℝ) :
    φ u + deriv φ u * (v - u) ≤ φ v := by
  have hline : HasDerivAt (fun t : ℝ ↦ φ (u + t * (v - u))) (deriv φ u * (v - u)) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ u + t * (v - u)) (v - u) 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (v - u)).const_add u
    have hφ : HasDerivAt φ (deriv φ u) (u + (0 : ℝ) * (v - u)) := by
      simpa only [zero_mul, add_zero] using (hdiff u).hasDerivAt
    exact hφ.comp 0 hγ
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (u + t * (v - u)) - φ u))
      (𝓝[>] 0) (𝓝 (deriv φ u * (v - u))) := by
    simpa only [zero_add, zero_mul, add_zero, smul_eq_mul] using hline.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (u + t * (v - u)) - φ u) ≤ φ v - φ u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : u + t * (v - u) = (1 - t) • u + t • v := by
      simp only [smul_eq_mul]; ring
    have hcv := hconv.2 (mem_univ u) (mem_univ v) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  linarith [le_of_tendsto htend hle]

private lemma minima_eq_setOf_eq_iInf_of_exists {E : Type*} {f : E → ℝ}
    (hmin : ∃ xMin, IsMinOn f Set.univ xMin) :
    {z : E | IsMinOn f Set.univ z} = {z : E | f z = ⨅ w, f w} := by
  obtain ⟨xMin, hxMin⟩ := hmin
  have : Nonempty E := ⟨xMin⟩
  have hbdd : BddBelow (Set.range f) :=
    ⟨f xMin, Set.forall_mem_range.mpr fun y ↦ hxMin (Set.mem_univ y)⟩
  have hiInf : (⨅ w, f w) = f xMin :=
    le_antisymm (ciInf_le hbdd xMin) (le_ciInf fun y ↦ hxMin (Set.mem_univ y))
  ext z
  simp only [Set.mem_ofPred_eq, hiInf]
  exact ⟨fun hz ↦ le_antisymm (hz (Set.mem_univ xMin)) (hxMin (Set.mem_univ z)),
    fun heq y _ ↦ heq ▸ hxMin (Set.mem_univ y)⟩

end Helpers

/-! ### Invexity and incavity on Euclidean space -/

section Invexity

/-- A differentiable function `f : EuclideanSpace ℝ (Fin n) → ℝ` is *invex* if there exists a
kernel `η` such that `f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y` for all `x, y`. -/
def IsInvexEucl {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ x y, f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y

/-- Definitional equality for `Papers.arxiv_2604_12045.IsInvexEucl`. -/
theorem isInvexEucl_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsInvexEucl f =
      (Differentiable ℝ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ x y, f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y) :=
  (rfl)

/-- Simp characterization of `Papers.arxiv_2604_12045.IsInvexEucl`. -/
@[simp, grind =]
theorem isInvexEucl_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInvexEucl f ↔
      Differentiable ℝ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ x y, f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y :=
  (Iff.rfl)

/-- `Papers.arxiv_2604_12045.IsInvexEucl` coincides with `VariationalAnalysis.IsDiffInvex`
on `EuclideanSpace ℝ (Fin n)`. -/
theorem isInvexEucl_iff_isDiffInvex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInvexEucl f ↔ VariationalAnalysis.IsDiffInvex f := by
  rw [isInvexEucl_iff, VariationalAnalysis.isDiffInvex_iff]
  refine and_congr_right fun _ ↦ exists_congr fun η ↦ forall₂_congr fun x y ↦ ?_
  rw [inner_gradient_eq_fderiv]

/-- Every invex function on `EuclideanSpace ℝ (Fin n)` is differentiable. -/
theorem IsInvexEucl.differentiable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsInvexEucl f) : Differentiable ℝ f :=
  hf.1

/-- Every stationary point of an invex function on `EuclideanSpace ℝ (Fin n)` is a global
minimizer. -/
theorem IsInvexEucl.isMinOn_of_gradient_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsInvexEucl f) {x : EuclideanSpace ℝ (Fin n)} (hx : ∇ f x = 0) :
    IsMinOn f Set.univ x := by
  obtain ⟨_, η, hη⟩ := isInvexEucl_iff.mp hf
  intro y _
  simpa [hx] using hη x y

/-- A differentiable function on `EuclideanSpace ℝ (Fin n)` is invex if and only if every
stationary point is a global minimum. -/
theorem isInvexEucl_iff_forall_gradient_eq_zero_isMinOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f) :
    IsInvexEucl f ↔ ∀ x : EuclideanSpace ℝ (Fin n), ∇ f x = 0 → IsMinOn f Set.univ x := by
  rw [isInvexEucl_iff_isDiffInvex,
    VariationalAnalysis.isDiffInvex_iff_forall_gradient_eq_zero_isMinOn hf]

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is *incave* if `-f` is invex. -/
def IsIncaveEucl {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsInvexEucl (-f)

/-- Definitional equality for `Papers.arxiv_2604_12045.IsIncaveEucl`. -/
theorem isIncaveEucl_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIncaveEucl f = IsInvexEucl (-f) :=
  (rfl)

/-- Characterization of `Papers.arxiv_2604_12045.IsIncaveEucl` via `IsInvexEucl (-f)`. -/
theorem isIncaveEucl_iff_isInvexEucl_neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIncaveEucl f ↔ IsInvexEucl (-f) :=
  (Iff.rfl)

/-- `Papers.arxiv_2604_12045.IsIncaveEucl` coincides with `VariationalAnalysis.IsDiffIncave`
on `EuclideanSpace ℝ (Fin n)`. -/
theorem isIncaveEucl_iff_isDiffIncave {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIncaveEucl f ↔ VariationalAnalysis.IsDiffIncave f := by
  rw [isIncaveEucl_iff_isInvexEucl_neg, isInvexEucl_iff_isDiffInvex,
    VariationalAnalysis.isDiffIncave_iff_isDiffInvex_neg]

/-- Simp characterization of `Papers.arxiv_2604_12045.IsIncaveEucl` via a kernel `η`. -/
@[simp, grind =]
theorem isIncaveEucl_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIncaveEucl f ↔
      Differentiable ℝ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ x y, f y ≤ f x + ⟪∇ f x, η x y⟫_ℝ := by
  rw [isIncaveEucl_iff_isInvexEucl_neg, isInvexEucl_iff, differentiable_neg_iff]
  refine and_congr_right fun _ ↦ exists_congr fun η ↦ forall₂_congr fun x y ↦ ?_
  dsimp only [Pi.neg_apply]
  rw [gradient_neg_apply, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- A differentiable function on `EuclideanSpace ℝ (Fin n)` is incave if and only if every
stationary point is a global maximum. -/
theorem isIncaveEucl_iff_forall_gradient_eq_zero_isMaxOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f) :
    IsIncaveEucl f ↔ ∀ x : EuclideanSpace ℝ (Fin n), ∇ f x = 0 → IsMaxOn f Set.univ x := by
  rw [isIncaveEucl_iff_isDiffIncave,
    VariationalAnalysis.isDiffIncave_iff_forall_fderiv_eq_zero_isMaxOn hf]
  refine forall_congr' fun x ↦ ?_
  rw [gradient_eq_zero_iff_fderiv_eq_zero]

/-- Invex functions sharing a common kernel `η` are closed under addition. -/
theorem IsInvexEucl.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsInvexEucl f) (hg : IsInvexEucl g)
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hηf : ∀ x y, f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y)
    (hηg : ∀ x y, g x + ⟪∇ g x, η x y⟫_ℝ ≤ g y) :
    IsInvexEucl (f + g) := by
  rw [isInvexEucl_iff_isDiffInvex]
  exact (isInvexEucl_iff_isDiffInvex.mp hf).add (isInvexEucl_iff_isDiffInvex.mp hg)
    (fun x y ↦ by simpa only [inner_gradient_eq_fderiv] using hηf x y)
    (fun x y ↦ by simpa only [inner_gradient_eq_fderiv] using hηg x y)

/-- Invex functions are closed under nonnegative scalar multiplication. -/
theorem IsInvexEucl.smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsInvexEucl f) {c : ℝ} (hc : 0 ≤ c) : IsInvexEucl (c • f) := by
  rw [isInvexEucl_iff_isDiffInvex]
  exact (isInvexEucl_iff_isDiffInvex.mp hf).smul hc

/-- Incave functions sharing a common kernel `η` are closed under addition. -/
theorem IsIncaveEucl.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsIncaveEucl f) (hg : IsIncaveEucl g)
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hηf : ∀ x y, f y ≤ f x + ⟪∇ f x, η x y⟫_ℝ)
    (hηg : ∀ x y, g y ≤ g x + ⟪∇ g x, η x y⟫_ℝ) :
    IsIncaveEucl (f + g) := by
  rw [isIncaveEucl_iff_isDiffIncave]
  exact (isIncaveEucl_iff_isDiffIncave.mp hf).add (isIncaveEucl_iff_isDiffIncave.mp hg)
    (fun x y ↦ by simpa only [inner_gradient_eq_fderiv] using hηf x y)
    (fun x y ↦ by simpa only [inner_gradient_eq_fderiv] using hηg x y)

/-- Incave functions are closed under nonnegative scalar multiplication. -/
theorem IsIncaveEucl.smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsIncaveEucl f) {c : ℝ} (hc : 0 ≤ c) : IsIncaveEucl (c • f) := by
  rw [isIncaveEucl_iff_isDiffIncave]
  exact (isIncaveEucl_iff_isDiffIncave.mp hf).smul hc

/-- Every differentiable convex function on `EuclideanSpace ℝ (Fin n)` is invex. -/
theorem convexOn_isInvexEucl {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) : IsInvexEucl f :=
  isInvexEucl_iff_isDiffInvex.mpr (VariationalAnalysis.convexOn_isDiffInvex hconv hdiff)

/-- Composing an invex function with a differentiable, monotone increasing, convex scalar
function preserves invexity (with the same kernel `η`). -/
theorem IsInvexEucl.comp_monotone_convexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hη : ∀ x y, f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y)
    {φ : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_mono : Monotone φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) :
    IsInvexEucl (φ ∘ f) := by
  refine isInvexEucl_iff.mpr ⟨hφ_diff.comp hf, η, fun x y ↦ ?_⟩
  have hcomp : HasFDerivAt (φ ∘ f) (deriv φ (f x) • fderiv ℝ f x) x :=
    (hφ_diff (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt
  have hgrad : ⟪∇ (φ ∘ f) x, η x y⟫_ℝ = deriv φ (f x) * ⟪∇ f x, η x y⟫_ℝ := by
    rw [inner_gradient_eq_fderiv, hcomp.fderiv, smul_apply, smul_eq_mul, inner_gradient_eq_fderiv]
  have hderiv_nn : 0 ≤ deriv φ (f x) := hφ_mono.deriv_nonneg
  have hle_mul : deriv φ (f x) * ⟪∇ f x, η x y⟫_ℝ ≤ deriv φ (f x) * (f y - f x) :=
    mul_le_mul_of_nonneg_left (by linarith [hη x y]) hderiv_nn
  dsimp only [Function.comp_apply]
  linarith [deriv_mul_sub_le_of_convexOn hφ_conv hφ_diff (f x) (f y), hgrad]

/-- Composing an incave function with a differentiable, monotone increasing, concave scalar
function preserves incavity (with the same kernel `η`). -/
theorem IsIncaveEucl.comp_monotone_concaveOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hη : ∀ x y, f y ≤ f x + ⟪∇ f x, η x y⟫_ℝ)
    {φ : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_mono : Monotone φ)
    (hφ_conc : ConcaveOn ℝ Set.univ φ) :
    IsIncaveEucl (φ ∘ f) := by
  let ψ : ℝ → ℝ := fun t ↦ -φ (-t)
  have hψ_diff : Differentiable ℝ ψ := (hφ_diff.comp differentiable_neg).neg
  have hψ_mono : Monotone ψ := fun a b hab ↦ neg_le_neg (hφ_mono (neg_le_neg hab))
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine hφ_conc.neg.comp_linearMap ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  have hneg_η : ∀ x y, (-f) x + ⟪∇ (-f) x, η x y⟫_ℝ ≤ (-f) y := fun x y ↦ by
    dsimp only [Pi.neg_apply]
    rw [gradient_neg_apply, inner_neg_left]
    linarith [hη x y]
  have hinv := IsInvexEucl.comp_monotone_convexOn hf.neg hneg_η hψ_diff hψ_mono hψ_conv
  have heq : ψ ∘ (-f) = -(φ ∘ f) := by
    ext x
    simp [ψ]
  rw [isIncaveEucl_iff_isInvexEucl_neg, ← heq]
  exact hinv

/-- Composing an invex function with a differentiable, monotone decreasing, concave scalar
function yields an incave function. -/
theorem IsInvexEucl.comp_antitone_concaveOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hη : ∀ x y, f x + ⟪∇ f x, η x y⟫_ℝ ≤ f y)
    {φ : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ_anti : Antitone φ)
    (hφ_conc : ConcaveOn ℝ Set.univ φ) :
    IsIncaveEucl (φ ∘ f) := by
  have hinv := IsInvexEucl.comp_monotone_convexOn hf hη hφ_diff.neg hφ_anti.neg hφ_conc.neg
  have heq : (-φ) ∘ f = -(φ ∘ f) := rfl
  rw [isIncaveEucl_iff_isInvexEucl_neg, ← heq]
  exact hinv

/-- Counterexample to the parenthetical remark in `sublevel.tex:12`: `f x = -(x 0)^2` is incave
and `φ t = -t` is differentiable, monotone decreasing, and concave, yet `φ ∘ f` is not incave
since `0` is a stationary point that is not a global maximum. -/
theorem not_isIncaveEucl_comp_antitone_concaveOn_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
    let φ : ℝ → ℝ := fun t ↦ -t
    IsIncaveEucl f ∧ Differentiable ℝ φ ∧ Antitone φ ∧ ConcaveOn ℝ Set.univ φ ∧
      ¬ IsIncaveEucl (φ ∘ f) := by
  intro f φ
  have hcoord : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable
  have hf_diff : Differentiable ℝ f := (hcoord.pow 2).neg
  have hconv_neg : ConvexOn ℝ Set.univ (-f) := by
    have heq : -f = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 := by
      ext x; simp [f]
    rw [heq]
    exact (Even.convexOn_pow (by decide : Even 2)).comp_linearMap
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap
  have hf_incave : IsIncaveEucl f :=
    isIncaveEucl_iff_isInvexEucl_neg.mpr (convexOn_isInvexEucl hconv_neg hf_diff.neg)
  have hφ_diff : Differentiable ℝ φ := differentiable_neg
  have hφ_anti : Antitone φ := fun _ _ h ↦ neg_le_neg h
  have hφ_conc : ConcaveOn ℝ Set.univ φ := by
    have heq : -φ = id := by ext t; simp [φ]
    rw [← neg_neg φ, heq]
    exact (convexOn_id convex_univ).neg
  refine ⟨hf_incave, hφ_diff, hφ_anti, hφ_conc, fun hinc ↦ ?_⟩
  have hcomp_eq : φ ∘ f = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 := by
    ext x; simp [f, φ]
  have hcomp_diff : Differentiable ℝ (φ ∘ f) := hφ_diff.comp hf_diff
  have hmin0 : IsMinOn (φ ∘ f) Set.univ (0 : EuclideanSpace ℝ (Fin 1)) := by
    intro y _
    rw [hcomp_eq]
    simp [sq_nonneg]
  have hgrad0 : ∇ (φ ∘ f) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [gradient_eq_zero_iff_fderiv_eq_zero]
    exact (hmin0.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hmax0 := (isIncaveEucl_iff_forall_gradient_eq_zero_isMaxOn hcomp_diff).mp hinc 0 hgrad0
  have h1 := hmax0 (Set.mem_univ (WithLp.toLp 2 ![1]))
  rw [hcomp_eq] at h1
  norm_num at h1

end Invexity

/-! ### Planar invex counterexample without asymptotic growth -/

section PlanarCounterexample

/-- Planar smooth invex function `p ↦ (1 / (1 + Real.exp (-p 0))) * (p 1 ^ 2 - 1) ^ 2` whose
global minimizer set consists of the two parallel lines `p 1 = ±1`. -/
def figInvexCounterexample (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (1 + Real.exp (-p 0))) * (p 1 ^ 2 - 1) ^ 2

/-- Definitional equality for `Papers.arxiv_2604_12045.figInvexCounterexample`. -/
theorem figInvexCounterexample_def (p : EuclideanSpace ℝ (Fin 2)) :
    figInvexCounterexample p = (1 / (1 + Real.exp (-p 0))) * (p 1 ^ 2 - 1) ^ 2 :=
  (rfl)

/-- Evaluation lemma for `Papers.arxiv_2604_12045.figInvexCounterexample`. -/
@[simp, grind =]
theorem figInvexCounterexample_apply (p : EuclideanSpace ℝ (Fin 2)) :
    figInvexCounterexample p = (1 / (1 + Real.exp (-p 0))) * (p 1 ^ 2 - 1) ^ 2 :=
  (rfl)

/-- `Papers.arxiv_2604_12045.figInvexCounterexample` is $C^1$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_figInvexCounterexample : ContDiff ℝ 1 figInvexCounterexample := by
  have hp0 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hden : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.exp (-p 0)) :=
    contDiff_const.add (Real.contDiff_exp.comp hp0.neg)
  have hden_ne : ∀ p : EuclideanSpace ℝ (Fin 2), 1 + Real.exp (-p 0) ≠ 0 :=
    fun p ↦ (by linarith [Real.exp_pos (-p 0)] : 0 < 1 + Real.exp (-p 0)).ne'
  exact (contDiff_const.div hden hden_ne).mul (((hp1.pow 2).sub contDiff_const).pow 2)

/-- `Papers.arxiv_2604_12045.figInvexCounterexample` is invex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isInvexEucl_figInvexCounterexample : IsInvexEucl figInvexCounterexample := by
  have hdiff : Differentiable ℝ figInvexCounterexample :=
    contDiff_figInvexCounterexample.differentiable one_ne_zero
  rw [isInvexEucl_iff_forall_gradient_eq_zero_isMinOn hdiff]
  intro p hgrad
  have hcrit : fderiv ℝ figInvexCounterexample p = 0 :=
    (gradient_eq_zero_iff_fderiv_eq_zero figInvexCounterexample p).mp hgrad
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let g : ℝ → ℝ := fun t ↦ figInvexCounterexample (p + t • e₀)
  have hg_fderiv : HasDerivAt g (fderiv ℝ figInvexCounterexample p e₀) 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ p + t • e₀) e₀ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e₀).const_add p
    have hf₀ : HasFDerivAt figInvexCounterexample (fderiv ℝ figInvexCounterexample p)
        (p + (0 : ℝ) • e₀) := by
      simpa only [zero_smul, add_zero] using (hdiff p).hasFDerivAt
    exact hf₀.comp_hasDerivAt 0 hray
  have hg_eq : g = fun t : ℝ ↦ (1 + Real.exp (-(p 0 + t)))⁻¹ * (p 1 ^ 2 - 1) ^ 2 := by
    ext t
    simp [g, figInvexCounterexample_apply, e₀, one_div]
  have hg_deriv : HasDerivAt g
      ((Real.exp (-p 0) / (1 + Real.exp (-p 0)) ^ 2) * (p 1 ^ 2 - 1) ^ 2) 0 := by
    rw [hg_eq]
    have hden_pos : 0 < 1 + Real.exp (-p 0) := by linarith [Real.exp_pos (-p 0)]
    have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(p 0 + t))) (-Real.exp (-p 0)) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ -(p 0 + t)) (-1) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).fun_neg
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add harg.exp).congr_deriv (by simp)
    have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-((1 + Real.exp (-p 0)) ^ 2)⁻¹)
        (1 + Real.exp (-(p 0 + 0))) := by
      simpa only [add_zero] using hasDerivAt_inv hden_pos.ne'
    exact ((hinv.comp 0 hexp).mul_const ((p 1 ^ 2 - 1) ^ 2)).congr_deriv (by ring)
  have hderiv0 : (Real.exp (-p 0) / (1 + Real.exp (-p 0)) ^ 2) * (p 1 ^ 2 - 1) ^ 2 = 0 := by
    have h0 : fderiv ℝ figInvexCounterexample p e₀ = 0 := by rw [hcrit]; rfl
    exact hg_deriv.unique (h0 ▸ hg_fderiv)
  have hsig_pos : 0 < Real.exp (-p 0) / (1 + Real.exp (-p 0)) ^ 2 :=
    div_pos (Real.exp_pos _) (sq_pos_of_pos (by linarith [Real.exp_pos (-p 0)]))
  have hp1_sq : (p 1 ^ 2 - 1) ^ 2 = 0 := (mul_eq_zero.mp hderiv0).resolve_left hsig_pos.ne'
  have hp_val : figInvexCounterexample p = 0 := by simp [figInvexCounterexample_apply, hp1_sq]
  intro q _
  have hq_nn : 0 ≤ figInvexCounterexample q := by
    rw [figInvexCounterexample_apply]
    refine mul_nonneg (div_nonneg zero_le_one ?_) (sq_nonneg _)
    linarith [Real.exp_pos (-q 0)]
  exact hp_val.symm ▸ hq_nn

/-- The global minimizer set of `Papers.arxiv_2604_12045.figInvexCounterexample` is the union
of the two horizontal lines `{p | p 1 = 1 ∨ p 1 = -1}`. -/
theorem figInvexCounterexample_minima_eq :
    {p : EuclideanSpace ℝ (Fin 2) | IsMinOn figInvexCounterexample Set.univ p} =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1 ∨ p 1 = -1} := by
  have hnonneg : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ figInvexCounterexample q := fun q ↦ by
    rw [figInvexCounterexample_apply]
    refine mul_nonneg (div_nonneg zero_le_one ?_) (sq_nonneg _)
    linarith [Real.exp_pos (-q 0)]
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp0 : figInvexCounterexample p0 = 0 := by
    simp [figInvexCounterexample_apply, p0]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    have hle : figInvexCounterexample p ≤ 0 := hp0 ▸ hp (Set.mem_univ p0)
    rw [figInvexCounterexample_apply] at hle
    have hden_pos : 0 < 1 + Real.exp (-p 0) := by linarith [Real.exp_pos (-p 0)]
    have hinv_pos : 0 < 1 / (1 + Real.exp (-p 0)) := div_pos one_pos hden_pos
    have hsq0 : (p 1 ^ 2 - 1) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hinv_pos
    have hsq_eq : (p 1 ^ 2 - 1) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))
  · intro hp q _
    have hp_val : figInvexCounterexample p = 0 := by
      rw [figInvexCounterexample_apply]
      rcases hp with h | h <;> simp [h]
    exact hp_val.symm ▸ hnonneg q

/-- The global minimizer set of `Papers.arxiv_2604_12045.figInvexCounterexample` is
disconnected. -/
theorem not_isConnected_minima_figInvexCounterexample :
    ¬ IsConnected {p : EuclideanSpace ℝ (Fin 2) | IsMinOn figInvexCounterexample Set.univ p} := by
  rw [figInvexCounterexample_minima_eq]
  rintro ⟨_, hpre⟩
  let UPos : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1}
  let UNeg : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 < 0}
  have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1 ∨ p 1 = -1} ⊆ UPos ∪ UNeg := by
    rintro p (h | h) <;> [exact Or.inl (by simp [UPos, h]); exact Or.inr (by simp [UNeg, h])]
  let pPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  obtain ⟨w, -, hwPos, hwNeg⟩ := hpre UPos UNeg (isOpen_lt continuous_const hp1)
    (isOpen_lt hp1 continuous_const) hsub
    ⟨pPos, Or.inl (by simp [pPos]), by simp [UPos, pPos]⟩
    ⟨pNeg, Or.inr (by simp [pNeg]), by simp [UNeg, pNeg]⟩
  exact (show (0 : ℝ) < w 1 from hwPos).trans (show w 1 < 0 from hwNeg) |>.false

/-- `Papers.arxiv_2604_12045.figInvexCounterexample` is not increasing at infinity. -/
theorem not_increasingAtInfinity_figInvexCounterexample :
    ¬ VariationalAnalysis.IncreasingAtInfinity figInvexCounterexample := by
  intro hinf
  obtain ⟨K, hK, hlt⟩ := hinf (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(max R 0 + 1), 0]
  have hzK : z ∉ K := fun hz ↦ by
    have hle : ‖z‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hKR hz
    have h0 : |z 0| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hz0 : z 0 = -(max R 0 + 1) := by simp [z]
    rw [hz0, abs_neg, abs_of_pos (by linarith [le_max_right R 0])] at h0
    linarith [le_max_left R 0]
  have hfz := hlt z hzK
  have h0_val : figInvexCounterexample (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
    simp [figInvexCounterexample_apply]; norm_num
  have hz_val : figInvexCounterexample z = 1 / (1 + Real.exp (max R 0 + 1)) := by
    simp [figInvexCounterexample_apply, z]
  rw [h0_val, hz_val] at hfz
  have hexp : (1 : ℝ) < Real.exp (max R 0 + 1) :=
    Real.one_lt_exp_iff.mpr (by linarith [le_max_right R 0])
  have hfrac : 1 / (1 + Real.exp (max R 0 + 1)) < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by linarith)
  linarith

end PlanarCounterexample

/-! ### Katriel's topological Mountain Pass theorem and sublevel connectedness -/

section SublevelConnectedness

/-- **Katriel's topological Mountain Pass theorem** on `EuclideanSpace ℝ (Fin n)`. If `f` is $C^1$
and increasing at infinity, and `S` separates `x₀, x₁ ∈ Sᶜ` with
`max (f x₀) (f x₁) < sInf (f '' S)`, then `f` has a stationary point `x₂` with
`max (f x₀) (f x₁) < f x₂`. -/
theorem katriel_mountain_pass_eucl {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinf : VariationalAnalysis.IncreasingAtInfinity f)
    {S : Set (EuclideanSpace ℝ (Fin n))} {x₀ x₁ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Sᶜ) (hx₁ : x₁ ∈ Sᶜ)
    (hsep : connectedComponentIn Sᶜ x₀ ≠ connectedComponentIn Sᶜ x₁)
    (hval : max (f x₀) (f x₁) < sInf (f '' S)) :
    ∃ x₂ : EuclideanSpace ℝ (Fin n), ∇ f x₂ = 0 ∧ max (f x₀) (f x₁) < f x₂ := by
  obtain ⟨x₂, hcrit, hgt⟩ :=
    VariationalAnalysis.katriel_mountain_pass hf hinf hx₀ hx₁ hsep hval
  exact ⟨x₂, (gradient_eq_zero_iff_fderiv_eq_zero f x₂).mpr hcrit, hgt⟩

private lemma exists_separator_of_not_isPreconnected_sublevel
    {E : Type*} [NormedAddCommGroup E]
    {U K : Set E} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    (hKU : K ⊆ U) (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f U) {c M : ℝ} (hcM : c < M)
    (hK_gt : ∀ z ∈ U \ K, M < f z)
    (hnot : ¬ IsPreconnected {x ∈ U | f x ≤ c}) :
    ∃ (S : Set E) (x₀ x₁ : E), S ⊆ U ∧ x₀ ∈ U \ S ∧ x₁ ∈ U \ S ∧
      f x₀ ≤ c ∧ f x₁ ≤ c ∧
      connectedComponentIn (U \ S) x₀ ≠ connectedComponentIn (U \ S) x₁ ∧
      c < sInf (f '' S) := by
  let L : Set E := {x ∈ U | f x ≤ c}
  have hLK : L ⊆ K := fun x ⟨hxU, hfx⟩ ↦
    by_contra fun hxK ↦ (hK_gt x ⟨hxU, hxK⟩).not_ge (hfx.trans hcM.le)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hL_sub_closed : IsClosed {x : K | f x ≤ c} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp (hf.mono hKU)) continuous_const
  have hL_eq : (Subtype.val : K → E) '' {x : K | f x ≤ c} = L := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, L]
    exact ⟨fun ⟨hxK, hfx⟩ ↦ ⟨hKU hxK, hfx⟩, fun ⟨hxU, hfx⟩ ↦ ⟨hLK ⟨hxU, hfx⟩, hfx⟩⟩
  have hL_comp : IsCompact L := hL_eq ▸ hL_sub_closed.isCompact.image continuous_subtype_val
  rw [IsPreconnected] at hnot
  push Not at hnot
  obtain ⟨U₀, U₁, hU₀, hU₁, hLU, ⟨x₀, hx₀L, hx₀U₀⟩, ⟨x₁, hx₁L, hx₁U₁⟩, hdisj⟩ := hnot
  have hdisj' : ∀ x ∈ L, x ∈ U₀ → x ∉ U₁ := fun x hxL hxU₀ hxU₁ ↦ by
    have : x ∈ (∅ : Set E) := hdisj ▸ ⟨hxL, hxU₀, hxU₁⟩
    exact this
  let F₀ : Set E := L \ U₁
  let F₁ : Set E := L \ U₀
  have hF₀₁_disj : Disjoint F₀ F₁ := Set.disjoint_left.mpr fun x ⟨hxL, hxU₁⟩ ⟨_, hxU₀⟩ ↦
    (hLU hxL).elim (fun h0 ↦ hxU₀ h0) (fun h1 ↦ hxU₁ h1)
  obtain ⟨W₀, W₁, hW₀, hW₁, hF₀W₀, hF₁W₁, hW_disj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hL_comp.diff hU₁) (hL_comp.diff hU₀) hF₀₁_disj
  let S : Set E := U \ (W₀ ∪ W₁)
  have hx₀F₀ : x₀ ∈ F₀ := ⟨hx₀L, hdisj' x₀ hx₀L hx₀U₀⟩
  have hx₁F₁ : x₁ ∈ F₁ := ⟨hx₁L, fun hx₁U₀ ↦ hdisj' x₁ hx₁L hx₁U₀ hx₁U₁⟩
  have hx₀_us : x₀ ∈ U \ S := ⟨hx₀L.1, fun h ↦ h.2 (Or.inl (hF₀W₀ hx₀F₀))⟩
  have hx₁_us : x₁ ∈ U \ S := ⟨hx₁L.1, fun h ↦ h.2 (Or.inr (hF₁W₁ hx₁F₁))⟩
  have hUS_eq : U \ S = (U ∩ W₀) ∪ (U ∩ W₁) := by
    ext z; simp only [S, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]; tauto
  have hsep : connectedComponentIn (U \ S) x₀ ≠ connectedComponentIn (U \ S) x₁ := by
    intro heq
    have hcomp₀ : connectedComponentIn (U \ S) x₀ ⊆ U ∩ W₀ := fun z hz ↦ by
      rcases hUS_eq ▸ connectedComponentIn_subset (U \ S) x₀ hz with h0 | h1
      · exact h0
      · obtain ⟨w, _, ⟨_, hw₀⟩, ⟨_, hw₁⟩⟩ :=
          isPreconnected_connectedComponentIn (U ∩ W₀) (U ∩ W₁) (hU.inter hW₀) (hU.inter hW₁)
            (hUS_eq ▸ connectedComponentIn_subset _ _)
            ⟨x₀, mem_connectedComponentIn hx₀_us, hx₀L.1, hF₀W₀ hx₀F₀⟩ ⟨z, hz, h1⟩
        exact (Set.disjoint_left.mp hW_disj hw₀ hw₁).elim
    exact Set.disjoint_left.mp hW_disj
      (hcomp₀ (heq ▸ mem_connectedComponentIn hx₁_us)).2 (hF₁W₁ hx₁F₁)
  have hS_ne : S.Nonempty := by
    by_contra! hS_emp
    have hUS_u : U \ S = U := by simp [hS_emp]
    have h0 : connectedComponentIn (U \ S) x₀ = U := by
      rw [hUS_u]; exact hU_conn.connectedComponentIn hx₀_us.1
    have h1 : connectedComponentIn (U \ S) x₁ = U := by
      rw [hUS_u]; exact hU_conn.connectedComponentIn hx₁_us.1
    exact hsep (h0.trans h1.symm)
  have hS_gt_c : ∀ z ∈ S, c < f z := fun z ⟨hzU, hzW⟩ ↦ by
    by_contra! hle
    have hzL : z ∈ L := ⟨hzU, hle⟩
    rcases hLU hzL with hzU₀ | hzU₁
    · exact hzW (Or.inl (hF₀W₀ ⟨hzL, hdisj' z hzL hzU₀⟩))
    · exact hzW (Or.inr (hF₁W₁ ⟨hzL, fun hzU₀ ↦ hdisj' z hzL hzU₀ hzU₁⟩))
  have hc_lt_sInf : c < sInf (f '' S) := by
    by_cases hSK : (S ∩ K).Nonempty
    · have hSK_eq : S ∩ K = K \ (W₀ ∪ W₁) := by
        ext z; simp only [S, Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨⟨_, hzW⟩, hzK⟩ ↦ ⟨hzK, hzW⟩, fun ⟨hzK, hzW⟩ ↦ ⟨⟨hKU hzK, hzW⟩, hzK⟩⟩
      obtain ⟨z₀, hz₀, hz₀_min⟩ := (hSK_eq ▸ hK.diff (hW₀.union hW₁)).exists_isMinOn hSK
        (hf.mono (Set.inter_subset_left.trans Set.sdiff_subset))
      refine lt_of_lt_of_le (lt_min hcM (hS_gt_c z₀ hz₀.1)) (le_csInf (hS_ne.image f) ?_)
      rintro _ ⟨z, hzS, rfl⟩
      by_cases hzK : z ∈ K
      · exact (min_le_right _ _).trans (hz₀_min ⟨hzS, hzK⟩)
      · exact (min_le_left _ _).trans (hK_gt z ⟨hzS.1, hzK⟩).le
    · rw [Set.not_nonempty_iff_eq_empty] at hSK
      refine hcM.trans_le (le_csInf (hS_ne.image f) ?_)
      rintro _ ⟨z, hzS, rfl⟩
      exact (hK_gt z ⟨hzS.1, fun hzK ↦ by
        have : z ∈ (∅ : Set E) := hSK ▸ ⟨hzS, hzK⟩; exact this⟩).le
  exact ⟨S, x₀, x₁, Set.sdiff_subset, hx₀_us, hx₁_us, hx₀L.2, hx₁L.2, hsep, hc_lt_sInf⟩

/-- **Sublevel preconnectedness on open domains.** Let `U` be a connected open subset of a
finite-dimensional real normed space `E`. If `f : E → ℝ` is $C^1$ on `U`, differentiably invex on
`U`, and increasing at infinity on `U`, then every sublevel set `{x ∈ U | f x ≤ c}` is
preconnected. -/
theorem isPreconnected_sublevelOn_of_isDiffInvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f U) (hinv : VariationalAnalysis.IsDiffInvexOn U f)
    (hinf : VariationalAnalysis.IncreasingAtInfinityOn U f) (c : ℝ) :
    IsPreconnected {x ∈ U | f x ≤ c} := by
  by_contra hnot
  have hne_univ : {x ∈ U | f x ≤ c} ≠ U := fun h ↦ hnot (h.symm ▸ hU_conn)
  obtain ⟨y₀, hy₀U, hy₀_gt⟩ : ∃ y₀ ∈ U, c < f y₀ := by
    by_contra! hall
    exact hne_univ (Set.Subset.antisymm (Set.sep_subset U _) fun x hx ↦ ⟨hx, hall x hx⟩)
  obtain ⟨K, hKU, hK, hK_gt⟩ := hinf y₀ hy₀U
  obtain ⟨S, x₀, x₁, hSU, hx₀, hx₁, hx₀_le, hx₁_le, hsep, hc_lt⟩ :=
    exists_separator_of_not_isPreconnected_sublevel hU hU_conn hKU hK hf.continuousOn
      hy₀_gt hK_gt hnot
  have hval : max (f x₀) (f x₁) < sInf (f '' S) := (max_le hx₀_le hx₁_le).trans_lt hc_lt
  obtain ⟨x₂, hx₂U, hcrit, hx₂_gt⟩ :=
    VariationalAnalysis.katriel_mountain_pass_on_open hU hU_conn hf hinf hSU hx₀ hx₁ hsep hval
  exact ((le_max_left (f x₀) (f x₁)).trans_lt hx₂_gt).not_ge (hinv.2 x₂ hx₂U hcrit hx₀.1)

/-- **Sublevel connectedness on open domains.** Under the hypotheses of
`Papers.arxiv_2604_12045.isPreconnected_sublevelOn_of_isDiffInvexOn`, every nonempty sublevel
set `{x ∈ U | f x ≤ c}` is connected. -/
theorem isConnected_sublevelOn_of_isDiffInvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f U) (hinv : VariationalAnalysis.IsDiffInvexOn U f)
    (hinf : VariationalAnalysis.IncreasingAtInfinityOn U f) {c : ℝ}
    (hne : ∃ x ∈ U, f x ≤ c) :
    IsConnected {x ∈ U | f x ≤ c} :=
  ⟨hne, isPreconnected_sublevelOn_of_isDiffInvexOn hU hU_conn hf hinv hinf c⟩

/-- **Global sublevel preconnectedness.** On a proper real normed space `E`, if `f : E → ℝ` is
$C^1$, differentiably invex, and increasing at infinity, then every sublevel set `{x : E | f x ≤ c}`
is preconnected. -/
theorem isPreconnected_sublevel_of_isDiffInvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinv : VariationalAnalysis.IsDiffInvex f)
    (hinf : VariationalAnalysis.IncreasingAtInfinity f) (c : ℝ) :
    IsPreconnected {x : E | f x ≤ c} := by
  have : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one (isCompact_closedBall (0 : E) 1)
  simpa only [Set.mem_univ, true_and] using
    isPreconnected_sublevelOn_of_isDiffInvexOn isOpen_univ convex_univ.isPreconnected
      hf.contDiffOn
      ((VariationalAnalysis.isDiffInvexOn_univ (hf.differentiable one_ne_zero)).mpr hinv)
      (VariationalAnalysis.increasingAtInfinityOn_univ.mpr hinf) c

/-- **Global sublevel connectedness.** On a proper real normed space `E`, if `f : E → ℝ` is $C^1$,
differentiably invex, and increasing at infinity, then every nonempty sublevel set
`{x : E | f x ≤ c}` is connected. -/
theorem isConnected_sublevel_of_isDiffInvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinv : VariationalAnalysis.IsDiffInvex f)
    (hinf : VariationalAnalysis.IncreasingAtInfinity f) {c : ℝ} (hne : ∃ x : E, f x ≤ c) :
    IsConnected {x : E | f x ≤ c} :=
  ⟨hne, isPreconnected_sublevel_of_isDiffInvex hf hinv hinf c⟩

/-- **Connectedness of global minimizers.** On a proper real normed space `E`, if `f : E → ℝ` is
$C^1$, differentiably invex, and increasing at infinity, then the set of global minimizers
`{x : E | IsMinOn f Set.univ x}` is nonempty and connected. -/
theorem isConnected_globalMinima_of_isDiffInvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinv : VariationalAnalysis.IsDiffInvex f)
    (hinf : VariationalAnalysis.IncreasingAtInfinity f) :
    IsConnected {x : E | IsMinOn f Set.univ x} := by
  obtain ⟨x_min, hmin⟩ :=
    VariationalAnalysis.exists_isMinOn_of_increasingAtInfinity hf.continuous hinf
  have heq : {x : E | IsMinOn f Set.univ x} = {x : E | f x ≤ f x_min} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ hx (Set.mem_univ x_min), fun hle y hy ↦ hle.trans (hmin hy)⟩
  rw [heq]
  exact isConnected_sublevel_of_isDiffInvex hf hinv hinf ⟨x_min, le_rfl⟩

/-- **Global superlevel preconnectedness.** On a proper real normed space `E`, if `f : E → ℝ` is
$C^1$, differentiably incave, and decreasing at infinity, then every superlevel set
`{x : E | c ≤ f x}` is preconnected. -/
theorem isPreconnected_superlevel_of_isDiffIncave
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinc : VariationalAnalysis.IsDiffIncave f)
    (hdec : VariationalAnalysis.DecreasingAtInfinity f) (c : ℝ) :
    IsPreconnected {x : E | c ≤ f x} := by
  have heq : {x : E | c ≤ f x} = {x : E | (-f) x ≤ -c} := by
    ext x; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
  rw [heq]
  exact isPreconnected_sublevel_of_isDiffInvex hf.neg hinc hdec (-c)

/-- **Global superlevel connectedness.** On a proper real normed space `E`, if `f : E → ℝ` is
$C^1$, differentiably incave, and decreasing at infinity, then every nonempty superlevel set
`{x : E | c ≤ f x}` is connected. -/
theorem isConnected_superlevel_of_isDiffIncave
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinc : VariationalAnalysis.IsDiffIncave f)
    (hdec : VariationalAnalysis.DecreasingAtInfinity f) {c : ℝ} (hne : ∃ x : E, c ≤ f x) :
    IsConnected {x : E | c ≤ f x} :=
  ⟨hne, isPreconnected_superlevel_of_isDiffIncave hf hinc hdec c⟩

/-- **Connectedness of global maximizers.** On a proper real normed space `E`, if `f : E → ℝ` is
$C^1$, differentiably incave, and decreasing at infinity, then the set of global maximizers
`{x : E | IsMaxOn f Set.univ x}` is nonempty and connected. -/
theorem isConnected_globalMaxima_of_isDiffIncave
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinc : VariationalAnalysis.IsDiffIncave f)
    (hdec : VariationalAnalysis.DecreasingAtInfinity f) :
    IsConnected {x : E | IsMaxOn f Set.univ x} := by
  have heq : {x : E | IsMaxOn f Set.univ x} = {x : E | IsMinOn (-f) Set.univ x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hx y hy ↦ neg_le_neg_iff.mpr (hx hy), fun hx y hy ↦ neg_le_neg_iff.mp (hx hy)⟩
  rw [heq]
  exact isConnected_globalMinima_of_isDiffInvex hf.neg hinc hdec

/-- Any sublevel set of a $C^1$ invex function on `EuclideanSpace ℝ (Fin n)` that is increasing at
infinity is preconnected. -/
theorem isPreconnected_sublevel_invex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinv : IsInvexEucl f) (hinf : VariationalAnalysis.IncreasingAtInfinity f)
    (c : ℝ) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin n) | f x ≤ c} :=
  isPreconnected_sublevel_of_isDiffInvex hf (isInvexEucl_iff_isDiffInvex.mp hinv) hinf c

/-- Every nonempty sublevel set (`⨅ z, f z ≤ c`) of a $C^1$ invex function on
`EuclideanSpace ℝ (Fin n)` that is increasing at infinity is connected. -/
theorem isConnected_sublevel_invex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinv : IsInvexEucl f) (hinf : VariationalAnalysis.IncreasingAtInfinity f)
    {c : ℝ} (hc : (⨅ z, f z) ≤ c) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | f x ≤ c} := by
  obtain ⟨xMin, hxMin⟩ :=
    VariationalAnalysis.exists_isMinOn_of_increasingAtInfinity hf.continuous hinf
  have hmem : xMin ∈ {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z} := by
    rw [← minima_eq_setOf_eq_iInf_of_exists ⟨xMin, hxMin⟩]
    exact hxMin
  exact isConnected_sublevel_of_isDiffInvex hf (isInvexEucl_iff_isDiffInvex.mp hinv) hinf
    ⟨xMin, le_of_eq_of_le hmem hc⟩

/-- The set of global minimizers `{x | f x = ⨅ z, f z}` of a $C^1$ invex function on
`EuclideanSpace ℝ (Fin n)` that is increasing at infinity is nonempty and connected. -/
theorem isConnected_globalMinima_invex {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinv : IsInvexEucl f) (hinf : VariationalAnalysis.IncreasingAtInfinity f) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z} := by
  obtain ⟨xMin, hxMin⟩ :=
    VariationalAnalysis.exists_isMinOn_of_increasingAtInfinity hf.continuous hinf
  rw [← minima_eq_setOf_eq_iInf_of_exists ⟨xMin, hxMin⟩]
  exact isConnected_globalMinima_of_isDiffInvex hf (isInvexEucl_iff_isDiffInvex.mp hinv) hinf

/-- Any superlevel set of a $C^1$ incave function on `EuclideanSpace ℝ (Fin n)` that is
decreasing at infinity is preconnected. -/
theorem isPreconnected_superlevel_incave {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinc : IsIncaveEucl f) (hdec : VariationalAnalysis.DecreasingAtInfinity f)
    (c : ℝ) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin n) | c ≤ f x} :=
  isPreconnected_superlevel_of_isDiffIncave hf (isIncaveEucl_iff_isDiffIncave.mp hinc) hdec c

/-- Every nonempty superlevel set (`c ≤ ⨆ z, f z`) of a $C^1$ incave function on
`EuclideanSpace ℝ (Fin n)` that is decreasing at infinity is connected. -/
theorem isConnected_superlevel_incave {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinc : IsIncaveEucl f) (hdec : VariationalAnalysis.DecreasingAtInfinity f)
    {c : ℝ} (hc : c ≤ ⨆ z, f z) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | c ≤ f x} := by
  obtain ⟨xMax, hxMax⟩ := VariationalAnalysis.exists_isMaxOn_of_decreasingAtInfinity
    hf.continuous hdec
  have hbdd : BddAbove (Set.range f) :=
    VariationalAnalysis.bddAbove_range_of_decreasingAtInfinity hf.continuous hdec
  have hsSup : (⨆ z, f z) = f xMax :=
    le_antisymm (ciSup_le fun z ↦ hxMax (Set.mem_univ z)) (le_ciSup hbdd xMax)
  exact isConnected_superlevel_of_isDiffIncave hf (isIncaveEucl_iff_isDiffIncave.mp hinc) hdec
    ⟨xMax, hc.trans_eq hsSup⟩

/-- The set of global maximizers `{x | f x = ⨆ z, f z}` of a $C^1$ incave function on
`EuclideanSpace ℝ (Fin n)` that is decreasing at infinity is nonempty and connected. -/
theorem isConnected_globalMaxima_incave {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hinc : IsIncaveEucl f) (hdec : VariationalAnalysis.DecreasingAtInfinity f) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | f x = ⨆ z, f z} := by
  obtain ⟨xMax, hxMax⟩ := VariationalAnalysis.exists_isMaxOn_of_decreasingAtInfinity
    hf.continuous hdec
  have hbdd : BddAbove (Set.range f) :=
    VariationalAnalysis.bddAbove_range_of_decreasingAtInfinity hf.continuous hdec
  have hsSup : (⨆ z, f z) = f xMax :=
    le_antisymm (ciSup_le fun z ↦ hxMax (Set.mem_univ z)) (le_ciSup hbdd xMax)
  have heq : {x : EuclideanSpace ℝ (Fin n) | f x = ⨆ z, f z} =
      {x : EuclideanSpace ℝ (Fin n) | IsMaxOn f Set.univ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, hsSup]
    exact ⟨fun hx y _ ↦ hx.symm ▸ hxMax (Set.mem_univ y),
      fun hx ↦ le_antisymm (hxMax (Set.mem_univ x)) (hx (Set.mem_univ xMax))⟩
  rw [heq]
  exact isConnected_globalMaxima_of_isDiffIncave hf (isIncaveEucl_iff_isDiffIncave.mp hinc) hdec

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is *invex on `U`* if it is differentiable on `U`
and every stationary point in `U` minimizes `f` on `U`. -/
def IsInvexOnEucl {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  DifferentiableOn ℝ f U ∧ ∀ x ∈ U, ∇ f x = 0 → IsMinOn f U x

/-- Definitional equality for `Papers.arxiv_2604_12045.IsInvexOnEucl`. -/
theorem isInvexOnEucl_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsInvexOnEucl U f =
      (DifferentiableOn ℝ f U ∧ ∀ x ∈ U, ∇ f x = 0 → IsMinOn f U x) :=
  (rfl)

/-- Simp characterization of `Papers.arxiv_2604_12045.IsInvexOnEucl`. -/
@[simp, grind =]
theorem isInvexOnEucl_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInvexOnEucl U f ↔
      DifferentiableOn ℝ f U ∧ ∀ x ∈ U, ∇ f x = 0 → IsMinOn f U x :=
  (Iff.rfl)

/-- `Papers.arxiv_2604_12045.IsInvexOnEucl` coincides with
`VariationalAnalysis.IsDiffInvexOn`. -/
theorem isInvexOnEucl_iff_isDiffInvexOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInvexOnEucl U f ↔ VariationalAnalysis.IsDiffInvexOn U f := by
  rw [isInvexOnEucl_iff, VariationalAnalysis.isDiffInvexOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [gradient_eq_zero_iff_fderiv_eq_zero]

/-- Open-domain sublevel connectedness for $C^1$ invex functions increasing at infinity on a
connected open set `U ⊆ EuclideanSpace ℝ (Fin n)` (capturing the stabilizing LQR domain
remark). -/
theorem isConnected_sublevelOn_invex {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hinv : IsInvexOnEucl U f) (hinf : VariationalAnalysis.IncreasingAtInfinityOn U f)
    {c : ℝ} (hne : ∃ x ∈ U, f x ≤ c) :
    IsConnected {x ∈ U | f x ≤ c} :=
  isConnected_sublevelOn_of_isDiffInvexOn hU hU_conn hf
    (isInvexOnEucl_iff_isDiffInvexOn.mp hinv) hinf hne

end SublevelConnectedness

/-! ### Generalized $\alpha$-PL condition, error-bound growth, and sublevel connectedness -/

section AlphaPL

/-- A differentiable function `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfies the *$\alpha$-PL
condition* with exponent `α > 0` and constant `μ > 0` if `f` attains its global minimum and
`μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α` for every `x`. -/
def HasAlphaPLEucl {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α μ : ℝ) : Prop :=
  0 < α ∧ 0 < μ ∧ Differentiable ℝ f ∧ (∃ xMin, IsMinOn f Set.univ xMin) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α

/-- Definitional equality for `Papers.arxiv_2604_12045.HasAlphaPLEucl`. -/
theorem hasAlphaPLEucl_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α μ : ℝ) :
    HasAlphaPLEucl f α μ =
      (0 < α ∧ 0 < μ ∧ Differentiable ℝ f ∧ (∃ xMin, IsMinOn f Set.univ xMin) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α) :=
  (rfl)

/-- Simp characterization of `Papers.arxiv_2604_12045.HasAlphaPLEucl`. -/
@[simp, grind =]
theorem hasAlphaPLEucl_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ} :
    HasAlphaPLEucl f α μ ↔
      0 < α ∧ 0 < μ ∧ Differentiable ℝ f ∧ (∃ xMin, IsMinOn f Set.univ xMin) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α :=
  (Iff.rfl)

/-- `Papers.arxiv_2604_12045.HasAlphaPLEucl` coincides with `Optimization.HasAlphaPL` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem hasAlphaPLEucl_iff_hasAlphaPL {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ} :
    HasAlphaPLEucl f α μ ↔ Optimization.HasAlphaPL f α μ := by
  rw [hasAlphaPLEucl_iff, Optimization.hasAlphaPL_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [norm_gradient_eq_norm_fderiv]
  rfl

/-- Every $\alpha$-PL function on `EuclideanSpace ℝ (Fin n)` is invex. -/
theorem HasAlphaPLEucl.isInvexEucl {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ}
    (hpl : HasAlphaPLEucl f α μ) : IsInvexEucl f :=
  isInvexEucl_iff_isDiffInvex.mpr (hasAlphaPLEucl_iff_hasAlphaPL.mp hpl).isDiffInvex

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` satisfies the *local $\alpha$-PL condition* on
an open neighborhood `N` of its global minimizer set `{z | IsMinOn f Set.univ z}` if
`μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α` on `N`. -/
def HasLocalAlphaPLEucl {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α μ : ℝ) : Prop :=
  ∃ N : Set (EuclideanSpace ℝ (Fin n)), IsOpen N ∧ {z | IsMinOn f Set.univ z} ⊆ N ∧
    0 < α ∧ 0 < μ ∧ DifferentiableOn ℝ f N ∧ (∃ xMin, IsMinOn f Set.univ xMin) ∧
    ∀ x ∈ N, μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α

/-- Definitional equality for `Papers.arxiv_2604_12045.HasLocalAlphaPLEucl`. -/
theorem hasLocalAlphaPLEucl_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α μ : ℝ) :
    HasLocalAlphaPLEucl f α μ =
      (∃ N : Set (EuclideanSpace ℝ (Fin n)), IsOpen N ∧ {z | IsMinOn f Set.univ z} ⊆ N ∧
        0 < α ∧ 0 < μ ∧ DifferentiableOn ℝ f N ∧ (∃ xMin, IsMinOn f Set.univ xMin) ∧
        ∀ x ∈ N, μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α) :=
  (rfl)

/-- Simp characterization of `Papers.arxiv_2604_12045.HasLocalAlphaPLEucl`. -/
@[simp, grind =]
theorem hasLocalAlphaPLEucl_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ} :
    HasLocalAlphaPLEucl f α μ ↔
      ∃ N : Set (EuclideanSpace ℝ (Fin n)), IsOpen N ∧ {z | IsMinOn f Set.univ z} ⊆ N ∧
        0 < α ∧ 0 < μ ∧ DifferentiableOn ℝ f N ∧ (∃ xMin, IsMinOn f Set.univ xMin) ∧
        ∀ x ∈ N, μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α :=
  (Iff.rfl)

/-- `Papers.arxiv_2604_12045.HasLocalAlphaPLEucl` coincides with `Optimization.HasLocalAlphaPL`
on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasLocalAlphaPLEucl_iff_hasLocalAlphaPL {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ} :
    HasLocalAlphaPLEucl f α μ ↔ Optimization.HasLocalAlphaPL f α μ := by
  rw [hasLocalAlphaPLEucl_iff, Optimization.hasLocalAlphaPL_iff]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Optimization.hasAlphaPLOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [norm_gradient_eq_norm_fderiv]
  rfl

/-- Local $\alpha$-PL (`α > 1`) on an open neighborhood `N_PL` of the global minimizer set `P`
implies local $\frac{\alpha}{\alpha - 1}$-growth on an open neighborhood `N_G ⊆ N_PL` of `P`. -/
theorem hasLocalAlphaGrowth_of_hasLocalAlphaPLEucl {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f) {α μ : ℝ} (hα : 1 < α)
    {N_PL : Set (EuclideanSpace ℝ (Fin n))} (hN_PL : IsOpen N_PL)
    (hP_sub : {z | IsMinOn f Set.univ z} ⊆ N_PL) (hμ : 0 < μ)
    (hmin : ∃ xMin, IsMinOn f Set.univ xMin)
    (hineq : ∀ x ∈ N_PL, μ * (f x - ⨅ z, f z) ≤ ‖∇ f x‖ ^ α) :
    ∃ N_G : Set (EuclideanSpace ℝ (Fin n)), IsOpen N_G ∧ {z | IsMinOn f Set.univ z} ⊆ N_G ∧
      N_G ⊆ N_PL ∧
      ∀ x ∈ N_G,
        ((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1)) *
          Metric.infDist x {z | f z = ⨅ w, f w} ^ (α / (α - 1)) ≤ f x - ⨅ w, f w := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hplOn : Optimization.HasAlphaPLOn N_PL f α μ := by
    rw [Optimization.hasAlphaPLOn_iff]
    refine ⟨hα_pos, hμ, hf.differentiableOn, hmin, fun x hx ↦ ?_⟩
    rw [← norm_gradient_eq_norm_fderiv]
    exact hineq x hx
  have hlocal : Optimization.HasLocalAlphaPL f α μ :=
    Optimization.hasLocalAlphaPL_iff.mpr ⟨N_PL, hN_PL, hP_sub, hplOn⟩
  obtain ⟨N₀, hN₀_open, hP₀, hgrowth⟩ :=
    Optimization.hasLocalAlphaGrowth_iff.mp (hlocal.hasLocalAlphaGrowth hf hα)
  refine ⟨N₀ ∩ N_PL, hN₀_open.inter hN_PL, Set.subset_inter hP₀ hP_sub,
    Set.inter_subset_right, fun x hx ↦ ?_⟩
  have hbound := (Optimization.hasAlphaGrowthOn_iff.mp hgrowth).2.2.2 x hx.1
  rwa [← minima_eq_setOf_eq_iInf_of_exists hmin]

/-- Bundled differentiable local $\alpha$-PL (`α > 1`) implies `Optimization.HasLocalAlphaGrowth`
with exponent `α / (α - 1)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem HasLocalAlphaPLEucl.hasLocalAlphaGrowth {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f) {α μ : ℝ} (hα : 1 < α)
    (hpl : HasLocalAlphaPLEucl f α μ) :
    Optimization.HasLocalAlphaGrowth f (α / (α - 1))
      (((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))) :=
  (hasLocalAlphaPLEucl_iff_hasLocalAlphaPL.mp hpl).hasLocalAlphaGrowth hf hα

/-- Global $\alpha$-PL (`α > 1`) implies global $\frac{\alpha}{\alpha - 1}$-growth on
`EuclideanSpace ℝ (Fin n)`. -/
theorem hasAlphaGrowth_of_hasAlphaPLEucl {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {α μ : ℝ} (hα : 1 < α)
    (hpl : HasAlphaPLEucl f α μ) :
    Optimization.HasAlphaGrowth f (α / (α - 1))
        (((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1))) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ((α - 1) / α) ^ (α / (α - 1)) * μ ^ (1 / (α - 1)) *
          Metric.infDist x {z | f z = ⨅ w, f w} ^ (α / (α - 1)) ≤ f x - ⨅ w, f w := by
  have hg := (hasAlphaPLEucl_iff_hasAlphaPL.mp hpl).hasAlphaGrowth hα
  have hmin := (hasAlphaPLEucl_iff.mp hpl).2.2.2.1
  refine ⟨hg, fun x ↦ ?_⟩
  have hbound := (Optimization.hasAlphaGrowth_iff.mp hg).2.2.2 x
  rwa [← minima_eq_setOf_eq_iInf_of_exists hmin]

/-- On a proper real normed space, global $q$-growth (`q > 0`, `η > 0`) together with boundedness
of the global minimizer set implies `VariationalAnalysis.IncreasingAtInfinity f`. -/
theorem increasingAtInfinity_of_hasAlphaGrowth_isBounded
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} {q η : ℝ} (hg : Optimization.HasAlphaGrowth f q η)
    (hbdd : Bornology.IsBounded {z : E | IsMinOn f Set.univ z}) :
    VariationalAnalysis.IncreasingAtInfinity f := by
  obtain ⟨hq, hη, ⟨xMin, hxMin⟩, hgrowth⟩ := Optimization.hasAlphaGrowth_iff.mp hg
  rw [VariationalAnalysis.increasingAtInfinity_iff_forall_exists_norm_lt]
  let P : Set E := {z : E | IsMinOn f Set.univ z}
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : E)
  have hdist_lower : ∀ z : E, ‖z‖ - R₀ ≤ Metric.infDist z P := fun z ↦ by
    rw [Metric.le_infDist ⟨xMin, hxMin⟩]
    intro w hwP
    have hw_norm : ‖w‖ ≤ R₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hwP
    have htri : ‖z‖ ≤ dist z w + ‖w‖ := by
      rw [dist_eq_norm]
      simpa only [sub_add_cancel] using norm_add_le (z - w) w
    linarith
  intro x
  let M : ℝ := max (f x - sInf (Set.range f)) 0 + 1
  have hM_pos : 0 < M := by positivity
  let D : ℝ := (M / η) ^ (1 / q)
  refine ⟨max R₀ 0 + D, fun z hz ↦ ?_⟩
  have hD_lt : D < Metric.infDist z P := by linarith [hdist_lower z, le_max_left R₀ 0]
  have hrpow_lt : M / η < Metric.infDist z P ^ q := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (div_pos hM_pos hη) (1 / q)).le hD_lt hq
    rwa [one_div, Real.rpow_inv_rpow (div_pos hM_pos hη).le hq.ne'] at hlt
  have hmul_lt : M < η * Metric.infDist z P ^ q := by rw [div_lt_iff₀ hη] at hrpow_lt; linarith
  have hfx_lt_M : f x - sInf (Set.range f) < M := by
    dsimp only [M]; linarith [le_max_left (f x - sInf (Set.range f)) 0]
  linarith [hgrowth z]

/-- **Sublevel preconnectedness under $\alpha$-PL.** On a proper real normed space `E`, if
`f : E → ℝ` is $C^1$, satisfies `Optimization.HasAlphaPL f α μ` with `1 < α`, and has bounded
global minimizer set `{z : E | IsMinOn f Set.univ z}`, then every sublevel set
`{x : E | f x ≤ c}` is preconnected. -/
theorem isPreconnected_sublevel_of_hasAlphaPL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {α μ : ℝ} (hα : 1 < α)
    (hpl : Optimization.HasAlphaPL f α μ)
    (hbdd : Bornology.IsBounded {z : E | IsMinOn f Set.univ z}) (c : ℝ) :
    IsPreconnected {x : E | f x ≤ c} :=
  isPreconnected_sublevel_of_isDiffInvex hf hpl.isDiffInvex
    (increasingAtInfinity_of_hasAlphaGrowth_isBounded (hpl.hasAlphaGrowth hα) hbdd) c

/-- **Sublevel connectedness under $\alpha$-PL.** Under the hypotheses of
`Papers.arxiv_2604_12045.isPreconnected_sublevel_of_hasAlphaPL`, every nonempty sublevel set
`{x : E | f x ≤ c}` is connected. -/
theorem isConnected_sublevel_of_hasAlphaPL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {α μ : ℝ} (hα : 1 < α)
    (hpl : Optimization.HasAlphaPL f α μ)
    (hbdd : Bornology.IsBounded {z : E | IsMinOn f Set.univ z})
    {c : ℝ} (hne : ∃ x : E, f x ≤ c) :
    IsConnected {x : E | f x ≤ c} :=
  ⟨hne, isPreconnected_sublevel_of_hasAlphaPL hf hα hpl hbdd c⟩

/-- **Connectedness of global minimizers under $\alpha$-PL.** Under the hypotheses of
`Papers.arxiv_2604_12045.isPreconnected_sublevel_of_hasAlphaPL`, the global minimizer set
`{z : E | IsMinOn f Set.univ z}` is nonempty and connected. -/
theorem isConnected_globalMinima_of_hasAlphaPL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {α μ : ℝ} (hα : 1 < α)
    (hpl : Optimization.HasAlphaPL f α μ)
    (hbdd : Bornology.IsBounded {z : E | IsMinOn f Set.univ z}) :
    IsConnected {z : E | IsMinOn f Set.univ z} :=
  isConnected_globalMinima_of_isDiffInvex hf hpl.isDiffInvex
    (increasingAtInfinity_of_hasAlphaGrowth_isBounded (hpl.hasAlphaGrowth hα) hbdd)

/-- Every sublevel set of a $C^1$ global $\alpha$-PL function (`α > 1`) with bounded global
minimizer set is preconnected. -/
theorem isPreconnected_sublevel_alphaPL {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) {α μ : ℝ} (hα : 1 < α)
    (hpl : HasAlphaPLEucl f α μ)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z}) (c : ℝ) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin n) | f x ≤ c} := by
  have hmin := (hasAlphaPLEucl_iff.mp hpl).2.2.2.1
  rw [← minima_eq_setOf_eq_iInf_of_exists hmin] at hbdd
  exact isPreconnected_sublevel_of_hasAlphaPL hf hα (hasAlphaPLEucl_iff_hasAlphaPL.mp hpl) hbdd c

/-- Every nonempty sublevel set (`⨅ z, f z ≤ c`) of a $C^1$ global $\alpha$-PL function (`α > 1`)
with bounded global minimizer set is connected. -/
theorem isConnected_sublevel_alphaPL {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) {α μ : ℝ} (hα : 1 < α)
    (hpl : HasAlphaPLEucl f α μ)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z})
    {c : ℝ} (hc : (⨅ z, f z) ≤ c) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | f x ≤ c} := by
  obtain ⟨xMin, hxMin⟩ := (hasAlphaPLEucl_iff.mp hpl).2.2.2.1
  have hmem : xMin ∈ {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z} := by
    rw [← minima_eq_setOf_eq_iInf_of_exists ⟨xMin, hxMin⟩]
    exact hxMin
  exact ⟨⟨xMin, le_of_eq_of_le hmem hc⟩, isPreconnected_sublevel_alphaPL hf hα hpl hbdd c⟩

/-- The global minimizer set `{x | f x = ⨅ z, f z}` of a $C^1$ global $\alpha$-PL function
(`α > 1`) with bounded minimizer set is nonempty and connected. -/
theorem isConnected_globalMinima_alphaPL {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) {α μ : ℝ} (hα : 1 < α)
    (hpl : HasAlphaPLEucl f α μ)
    (hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z}) :
    IsConnected {x : EuclideanSpace ℝ (Fin n) | f x = ⨅ z, f z} := by
  have hmin := (hasAlphaPLEucl_iff.mp hpl).2.2.2.1
  rw [← minima_eq_setOf_eq_iInf_of_exists hmin] at hbdd ⊢
  exact isConnected_globalMinima_of_hasAlphaPL hf hα (hasAlphaPLEucl_iff_hasAlphaPL.mp hpl) hbdd

end AlphaPL

/-! ### Non-vacuity checks in dimension two -/

section NonVacuity

/-- Two-dimensional $C^1$ global $2$-PL witness with compact non-singleton minimizer square
`[-1, 1] × [-1, 1]`. -/
def flatSquareTwoPL (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Optimization.flatMinimaTwoPLWitness (x 0) + Optimization.flatMinimaTwoPLWitness (x 1)

/-- Definitional equality for `Papers.arxiv_2604_12045.flatSquareTwoPL`. -/
theorem flatSquareTwoPL_def (x : EuclideanSpace ℝ (Fin 2)) :
    flatSquareTwoPL x =
      Optimization.flatMinimaTwoPLWitness (x 0) + Optimization.flatMinimaTwoPLWitness (x 1) :=
  (rfl)

/-- Evaluation lemma for `Papers.arxiv_2604_12045.flatSquareTwoPL`. -/
@[simp, grind =]
theorem flatSquareTwoPL_apply (x : EuclideanSpace ℝ (Fin 2)) :
    flatSquareTwoPL x =
      Optimization.flatMinimaTwoPLWitness (x 0) + Optimization.flatMinimaTwoPLWitness (x 1) :=
  (rfl)

/-- `Papers.arxiv_2604_12045.flatSquareTwoPL` is $C^1$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_flatSquareTwoPL : ContDiff ℝ 1 flatSquareTwoPL := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (Optimization.contDiff_flatMinimaTwoPLWitness.comp hp0).add
    (Optimization.contDiff_flatMinimaTwoPLWitness.comp hp1)

private lemma flatMinimaTwoPLWitness_nonneg (t : ℝ) :
    0 ≤ Optimization.flatMinimaTwoPLWitness t := by
  rw [Optimization.flatMinimaTwoPLWitness_apply]
  positivity

private lemma flatMinimaTwoPLWitness_eq_zero_iff (t : ℝ) :
    Optimization.flatMinimaTwoPLWitness t = 0 ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 : Optimization.flatMinimaTwoPLWitness 0 = 0 := by
    simp [Optimization.flatMinimaTwoPLWitness_apply]
  constructor
  · intro ht
    have hmin : IsMinOn Optimization.flatMinimaTwoPLWitness Set.univ t :=
      fun y _ ↦ ht.symm ▸ flatMinimaTwoPLWitness_nonneg y
    have hmem : t ∈ {z : ℝ | IsMinOn Optimization.flatMinimaTwoPLWitness Set.univ z} := hmin
    rwa [Optimization.globalMinima_flatMinimaTwoPLWitness] at hmem
  · intro ht
    have hmem : t ∈ {z : ℝ | IsMinOn Optimization.flatMinimaTwoPLWitness Set.univ z} := by
      rwa [Optimization.globalMinima_flatMinimaTwoPLWitness]
    exact le_antisymm (h0 ▸ hmem (Set.mem_univ 0)) (flatMinimaTwoPLWitness_nonneg t)

/-- Exact characterization of the global minimizer set of `flatSquareTwoPL` as
`[-1, 1] × [-1, 1]`. -/
theorem flatSquareTwoPL_minima_eq :
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} =
      {x : EuclideanSpace ℝ (Fin 2) | flatSquareTwoPL x = ⨅ z, flatSquareTwoPL z} := by
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ flatSquareTwoPL x := fun x ↦
    add_nonneg (flatMinimaTwoPLWitness_nonneg (x 0)) (flatMinimaTwoPLWitness_nonneg (x 1))
  have hf0 : flatSquareTwoPL 0 = 0 := by
    simp [flatSquareTwoPL_apply, Optimization.flatMinimaTwoPLWitness_apply]
  have hiInf : (⨅ z, flatSquareTwoPL z) = 0 := by
    refine le_antisymm ?_ (le_ciInf hf_nn)
    rw [← hf0]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr hf_nn⟩ 0
  ext x
  simp only [Set.mem_ofPred_eq, hiInf]
  constructor
  · rintro ⟨hx0, hx1⟩
    rw [flatSquareTwoPL_apply, (flatMinimaTwoPLWitness_eq_zero_iff (x 0)).mpr hx0,
      (flatMinimaTwoPLWitness_eq_zero_iff (x 1)).mpr hx1, add_zero]
  · intro hx
    rw [flatSquareTwoPL_apply] at hx
    have h0 : Optimization.flatMinimaTwoPLWitness (x 0) = 0 :=
      le_antisymm (by linarith [flatMinimaTwoPLWitness_nonneg (x 1)])
        (flatMinimaTwoPLWitness_nonneg (x 0))
    have h1 : Optimization.flatMinimaTwoPLWitness (x 1) = 0 :=
      le_antisymm (by linarith [flatMinimaTwoPLWitness_nonneg (x 0)])
        (flatMinimaTwoPLWitness_nonneg (x 1))
    exact ⟨(flatMinimaTwoPLWitness_eq_zero_iff (x 0)).mp h0,
      (flatMinimaTwoPLWitness_eq_zero_iff (x 1)).mp h1⟩

/-- Concrete `n = 2` non-vacuity verification: `flatSquareTwoPL` simultaneously satisfies global
`2`-PL (`μ = 4`), invexity, bounded minimizer square `[-1, 1] × [-1, 1]`, asymptotic growth at
infinity, connected global minimizers, and connected sublevels for all `c ≥ 0`. -/
theorem nonVacuity_alphaPL_two_dim :
    HasAlphaPLEucl flatSquareTwoPL 2 4 ∧
      IsInvexEucl flatSquareTwoPL ∧
      VariationalAnalysis.IncreasingAtInfinity flatSquareTwoPL ∧
      IsConnected {x : EuclideanSpace ℝ (Fin 2) | flatSquareTwoPL x = ⨅ z, flatSquareTwoPL z} ∧
      ∀ c : ℝ, 0 ≤ c → IsConnected {x : EuclideanSpace ℝ (Fin 2) | flatSquareTwoPL x ≤ c} := by
  obtain ⟨hplφ, -⟩ := Optimization.hasAlphaPL_flatMinimaTwoPLWitness
  have hdiffφ : Differentiable ℝ Optimization.flatMinimaTwoPLWitness :=
    Optimization.contDiff_flatMinimaTwoPLWitness.differentiable one_ne_zero
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ flatSquareTwoPL x := fun x ↦
    add_nonneg (flatMinimaTwoPLWitness_nonneg (x 0)) (flatMinimaTwoPLWitness_nonneg (x 1))
  have hf0 : flatSquareTwoPL 0 = 0 := by
    simp [flatSquareTwoPL_apply, Optimization.flatMinimaTwoPLWitness_apply]
  have hiInf : (⨅ z, flatSquareTwoPL z) = 0 :=
    le_antisymm (hf0 ▸ ciInf_le ⟨0, Set.forall_mem_range.mpr hf_nn⟩ 0) (le_ciInf hf_nn)
  have h0_min : IsMinOn flatSquareTwoPL Set.univ 0 := fun y _ ↦ hf0.symm ▸ hf_nn y
  have hsInfφ : sInf (Set.range Optimization.flatMinimaTwoPLWitness) = 0 :=
    le_antisymm (csInf_le ⟨0, Set.forall_mem_range.mpr flatMinimaTwoPLWitness_nonneg⟩
      ⟨0, by simp [Optimization.flatMinimaTwoPLWitness_apply]⟩)
      (le_csInf ⟨0, 0, by simp [Optimization.flatMinimaTwoPLWitness_apply]⟩
        (by rintro _ ⟨t, rfl⟩; exact flatMinimaTwoPLWitness_nonneg t))
  have hpl_in : ∀ t : ℝ, 4 * Optimization.flatMinimaTwoPLWitness t ≤
      deriv Optimization.flatMinimaTwoPLWitness t ^ 2 := fun t ↦ by
    have h := (Optimization.hasAlphaPL_iff.mp hplφ).2.2.2.2 t
    rw [hsInfφ, sub_zero, Real.rpow_two, (hdiffφ t).hasDerivAt.hasFDerivAt.fderiv,
      ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hpl : HasAlphaPLEucl flatSquareTwoPL 2 4 := by
    rw [hasAlphaPLEucl_iff]
    refine ⟨zero_lt_two, by norm_num, contDiff_flatSquareTwoPL.differentiable one_ne_zero,
      ⟨0, h0_min⟩, fun x ↦ ?_⟩
    rw [hiInf, sub_zero, Real.rpow_two, norm_gradient_eq_norm_fderiv]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![deriv Optimization.flatMinimaTwoPLWitness (x 0),
        deriv Optimization.flatMinimaTwoPLWitness (x 1)]
    have hfd : fderiv ℝ flatSquareTwoPL x =
        deriv Optimization.flatMinimaTwoPLWitness (x 0) • p0 +
          deriv Optimization.flatMinimaTwoPLWitness (x 1) • p1 := by
      have h0 := ((hdiffφ (x 0)).hasDerivAt).comp_hasFDerivAt x p0.hasFDerivAt
      have h1 := ((hdiffφ (x 1)).hasDerivAt).comp_hasFDerivAt x p1.hasFDerivAt
      have heq : (Optimization.flatMinimaTwoPLWitness ∘ ⇑p0 +
          Optimization.flatMinimaTwoPLWitness ∘ ⇑p1) = flatSquareTwoPL := by
        ext z; simp [flatSquareTwoPL_apply, p0, p1]
      exact (heq ▸ h0.add h1).fderiv
    have hdu : fderiv ℝ flatSquareTwoPL x =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g := by
      ext v
      rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [g, p0, p1]; ring
    have hgnorm : ‖fderiv ℝ flatSquareTwoPL x‖ ^ 2 =
        deriv Optimization.flatMinimaTwoPLWitness (x 0) ^ 2 +
          deriv Optimization.flatMinimaTwoPLWitness (x 1) ^ 2 := by
      rw [hdu, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [g, Real.norm_eq_abs, sq_abs]
    rw [hgnorm, flatSquareTwoPL_apply]
    linarith [hpl_in (x 0), hpl_in (x 1)]
  have hbdd : Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin 2) | flatSquareTwoPL x = ⨅ z, flatSquareTwoPL z} := by
    rw [← flatSquareTwoPL_minima_eq]
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_sq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hx0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
      have hx1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
      simp only [Real.norm_eq_abs, sq_abs]; linarith
    nlinarith [norm_nonneg x]
  have hinf : VariationalAnalysis.IncreasingAtInfinity flatSquareTwoPL :=
    increasingAtInfinity_of_hasAlphaGrowth_isBounded
      (hasAlphaGrowth_of_hasAlphaPLEucl one_lt_two hpl).1
      (by rwa [minima_eq_setOf_eq_iInf_of_exists ⟨0, h0_min⟩])
  refine ⟨hpl, hpl.isInvexEucl, hinf,
    isConnected_globalMinima_alphaPL contDiff_flatSquareTwoPL one_lt_two hpl hbdd,
    fun c hc ↦ isConnected_sublevel_alphaPL contDiff_flatSquareTwoPL one_lt_two hpl hbdd
      (hiInf ▸ hc)⟩

/-- Concrete `n = 2` open-domain non-vacuity check on the proper open half-plane
`U = {p | 0 < p 0}` with `f p = p 0 + (p 0)⁻¹ + p 1 ^ 2`, verifying all hypotheses of
`Papers.arxiv_2604_12045.isConnected_sublevelOn_invex` jointly. -/
theorem nonVacuity_openDomain_invex_two_dim :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 + (p 0)⁻¹ + p 1 ^ 2
    IsOpen U ∧ IsPreconnected U ∧ ContDiffOn ℝ 1 f U ∧ IsInvexOnEucl U f ∧
      VariationalAnalysis.IncreasingAtInfinityOn U f ∧
      ∀ c : ℝ, 2 ≤ c → IsConnected {p ∈ U | f p ≤ c} := by
  intro U f
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hU_open : IsOpen U := isOpen_lt continuous_const p0.continuous
  have hU_conn : IsPreconnected U := (show Convex ℝ U from fun x hx y hy a b ha hb hab ↦ by
    change 0 < (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      have hy0 : 0 < y 0 := hy
      simpa using hy0
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)).isPreconnected
  have hf_cd : ContDiffOn ℝ 1 f U :=
    (p0.contDiff.contDiffOn.add
      (p0.contDiff.contDiffOn.inv fun p (hp : p ∈ U) ↦ (show (0 : ℝ) < p 0 from hp).ne')).add
      (p1.contDiff.pow 2).contDiffOn
  have hinv : IsInvexOnEucl U f := by
    refine isInvexOnEucl_iff.mpr ⟨hf_cd.differentiableOn one_ne_zero, fun x hx hgrad ↦ ?_⟩
    have hfd_zero : fderiv ℝ f x = 0 := (gradient_eq_zero_iff_fderiv_eq_zero f x).mp hgrad
    have hfd_eq : fderiv ℝ f x = ((1 : ℝ) - (x 0 ^ 2)⁻¹) • p0 + (2 * x 1) • p1 := by
      have hp0x : p0 x = x 0 := rfl
      have hp1x : p1 x = x 1 := rfl
      have hsum := (p0.hasFDerivAt.add
        ((hasDerivAt_inv hx.ne').comp_hasFDerivAt x p0.hasFDerivAt)).add
        ((p1.hasFDerivAt (x := x)).pow 2)
      have heq : (⇑p0 + (fun y ↦ y⁻¹) ∘ ⇑p0 + fun z ↦ p1 z ^ 2) = f := by
        ext z; rfl
      have hcoeff : p0 + -(x 0 ^ 2)⁻¹ • p0 + ((2 : ℕ) • x 1 ^ (2 - 1)) • p1 =
          ((1 : ℝ) - (x 0 ^ 2)⁻¹) • p0 + (2 * x 1) • p1 := by
        ext z; simp only [add_apply, smul_apply, smul_eq_mul, Nat.cast_ofNat, nsmul_eq_mul]; ring
      rw [hp0x, hp1x, heq, hcoeff] at hsum
      exact hsum.fderiv
    have he0 : 1 - (x 0 ^ 2)⁻¹ = 0 := by
      have h := congrArg (· (WithLp.toLp 2 ![1, 0])) hfd_eq
      rw [hfd_zero] at h; simpa [p0, p1] using h.symm
    have he1 : 2 * x 1 = 0 := by
      have h := congrArg (· (WithLp.toLp 2 ![0, 1])) hfd_eq
      rw [hfd_zero] at h; simpa [p0, p1] using h.symm
    have hx0_sq : x 0 ^ 2 = 1 := by
      simpa using congrArg Inv.inv (show (x 0 ^ 2)⁻¹ = 1 by linarith)
    have hx0 : x 0 = 1 :=
      (sq_eq_one_iff.mp hx0_sq).resolve_right (fun h ↦ by linarith [show (0 : ℝ) < x 0 from hx])
    intro y hy
    have hfx : f x = 2 := by simp [f, hx0, show x 1 = 0 by linarith]; norm_num
    have hy0 : 0 < y 0 := hy
    have ham : 2 ≤ y 0 + (y 0)⁻¹ := by
      have hmul : 2 * y 0 ≤ y 0 * y 0 + 1 := by nlinarith [sq_nonneg (y 0 - 1)]
      calc 2 = (2 * y 0) / y 0 := by field_simp
        _ ≤ (y 0 * y 0 + 1) / y 0 := div_le_div_of_nonneg_right hmul hy0.le
        _ = y 0 + (y 0)⁻¹ := by field_simp
    change f x ≤ f y; dsimp only [f] at hfx ⊢; linarith [ham, sq_nonneg (y 1)]
  have hinf : VariationalAnalysis.IncreasingAtInfinityOn U f := by
    intro x _
    let M : ℝ := max (f x) 1 + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right (f x) 1]
    have hfx_lt : f x < M := by dsimp only [M]; linarith [le_max_left (f x) 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Set.Icc M⁻¹ M ∧ z 1 ∈ Set.Icc (-M) M}
    have hK_bdd : Bornology.IsBounded K := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
        (r := 2 * M)).subset fun z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_sq : ‖z‖ ^ 2 ≤ (2 * M) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hz0 : z 0 ^ 2 ≤ M ^ 2 := by nlinarith [hz.1.1, hz.1.2, inv_pos.mpr hM_pos]
        have hz1 : z 1 ^ 2 ≤ M ^ 2 := by nlinarith [hz.2.1, hz.2.2]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg z, hM_pos]
    refine ⟨K, fun _ hz ↦ lt_of_lt_of_le (inv_pos.mpr hM_pos) hz.1.1,
      Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage p0.continuous).inter (isClosed_Icc.preimage p1.continuous))
        hK_bdd, fun z hz ↦ hfx_lt.trans ?_⟩
    have hzU : 0 < z 0 := hz.1
    by_cases h1 : z 0 < M⁻¹
    · dsimp only [f]; linarith [(lt_inv_comm₀ hM_pos hzU).mpr h1, sq_nonneg (z 1)]
    · push Not at h1
      by_cases h2 : M < z 0
      · dsimp only [f]; linarith [inv_pos.mpr hzU, sq_nonneg (z 1)]
      · push Not at h2
        have h34 : M < |z 1| := by by_contra! hle; exact hz.2 ⟨⟨h1, h2⟩, abs_le.mp hle⟩
        have hsq : M ^ 2 < z 1 ^ 2 := by rw [← sq_abs (z 1)]; nlinarith [hM_pos]
        dsimp only [f]
        nlinarith [show (1 : ℝ) < M by dsimp only [M]; linarith [le_max_right (f x) 1],
          inv_pos.mpr hzU]
  refine ⟨hU_open, hU_conn, hf_cd, hinv, hinf, fun c hc ↦ ?_⟩
  let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  exact isConnected_sublevelOn_invex hU_open hU_conn hf_cd hinv hinf
    ⟨x1, by change (0 : ℝ) < 1; norm_num,
      by have hv : f x1 = 2 := by simp [f, x1]; norm_num
         linarith⟩

end NonVacuity

end Papers.arxiv_2604_12045

end

end

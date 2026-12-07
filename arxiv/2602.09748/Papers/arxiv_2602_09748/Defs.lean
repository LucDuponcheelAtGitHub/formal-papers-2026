module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Otto, Jannis Kurtz, Dick den Hertog,
   Ilker Birbil, "Linear Model Extraction via Factual and Counterfactual Queries",
   arXiv:2602.09748 (v1), https://arxiv.org/abs/2602.09748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SeminormDuality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.SmoothGauge
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Classifiers, Equivalent Hyperplanes, and Query Mechanisms

Foundational definitions, standing properties, and convex-analytic reformulations from Section 2
(Preliminaries) of Daan Otto, Jannis Kurtz, Dick den Hertog, and Ilker Birbil, *Linear Model
Extraction via Factual and Counterfactual Queries* (`arXiv:2602.09748v2`), verified under
standard Lean axioms:

1. **Linear classifiers**: `linearClassifier a b x` in `{-1, 1}`, positive-scaling invariance,
   and existence of positive and negative instances when `a ≠ 0`.
2. **Equivalent hyperplanes**: `EquivalentHyperplane` and its nonzero-scalar characterization
   `EquivalentHyperplane a b aHat bHat ↔ ∃ c ≠ 0, aHat = c • a ∧ bHat = c * b` for `a ≠ 0`.
3. **Factual queries and opposite closed regions**: `factualQuery`, `oppositeClosedRegion`, and
   `oppositeClosedRegion_eq_closure` over `EuclideanSpace ℝ (Fin p)`.
4. **Counterfactual and robust counterfactual queries**: `IsOptimalCF`, `IsCFMechanism`,
   `robustOppositeRegion`, `IsOptimalRCF`, `IsRCFMechanism`, compactness-based attainability,
   and the dual-norm halfspace reformulation over `N₂.closedBall 0 ρ`.
5. **Differentiable norms**: `IsDifferentiableNorm`, singleton gradient subdifferentials on
   `{0}ᶜ`, `isDifferentiableNorm_normSeminorm`, and planar `ℓ₁` / `ℓ_∞` non-differentiability.

## Main declarations

* `Papers.arxiv_2602_09748.linearClassifier`,
  `Papers.arxiv_2602_09748.exists_yes_and_no_of_ne_zero`,
  `Papers.arxiv_2602_09748.EquivalentHyperplane`,
  `Papers.arxiv_2602_09748.equivalentHyperplane_iff_exists_smul`.
* `Papers.arxiv_2602_09748.factualQuery`, `Papers.arxiv_2602_09748.oppositeClosedRegion`,
  `Papers.arxiv_2602_09748.oppositeClosedRegion_eq_closure`,
  `Papers.arxiv_2602_09748.IsOptimalCF`, `Papers.arxiv_2602_09748.IsCFMechanism`,
  `Papers.arxiv_2602_09748.exists_isOptimalCF`.
* `Papers.arxiv_2602_09748.robustOppositeRegion`, `Papers.arxiv_2602_09748.IsOptimalRCF`,
  `Papers.arxiv_2602_09748.IsRCFMechanism`,
  `Papers.arxiv_2602_09748.mem_robustOppositeRegion_closedBall_iff`,
  `Papers.arxiv_2602_09748.exists_isOptimalRCF_closedBall`,
  `Papers.arxiv_2602_09748.IsDifferentiableNorm`,
  `Papers.arxiv_2602_09748.isDifferentiableNorm_normSeminorm`,
  `Papers.arxiv_2602_09748.not_isDifferentiableNorm_lpSeminorm_one_fin2`,
  `Papers.arxiv_2602_09748.not_isDifferentiableNorm_lpSeminorm_top_fin2`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Section 2 (`preprint_version.tex:94-157`), Definition 1 (`preprint_version.tex:115-118`),
Definition 2 (`preprint_version.tex:122-125`), Definition 3 (`\label{eq:CF_problem}`,
`preprint_version.tex:129-141`), Definition 4 (`\label{eq:robust_CF_problem}`,
`preprint_version.tex:144-155` and `preprint_version.tex:923-926`), and norm differentiability
(`preprint_version.tex:156`).

## Formalization Notes
None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2602_09748

variable {p : ℕ}

private lemma inner_smul_div_norm_sq {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (c : ℝ) :
    ⟪a, (c / ‖a‖ ^ 2) • a⟫_ℝ = c := by
  have hsq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hsq]

private lemma exists_min_seminorm_on_isClosed {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN₁ : N₁.IsNorm) {C : Set (EuclideanSpace ℝ (Fin p))} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) (xF : EuclideanSpace ℝ (Fin p)) :
    ∃ xStar ∈ C, ∀ z ∈ C, N₁ (xStar - xF) ≤ N₁ (z - xF) := by
  obtain ⟨z₀, hz₀⟩ := hC_ne
  let r : ℝ := N₁ (z₀ - xF)
  let K : Set (EuclideanSpace ℝ (Fin p)) := C ∩ N₁.closedBall xF r
  have hK_compact : IsCompact K := (hN₁.isCompact_closedBall xF r).inter_left hC_closed
  have hz₀K : z₀ ∈ K := ⟨hz₀, N₁.mem_closedBall.mpr le_rfl⟩
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin p) ↦ N₁ (z - xF)) :=
    N₁.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  obtain ⟨xStar, hxStarK, hxStarMin⟩ :=
    hK_compact.exists_isMinOn ⟨z₀, hz₀K⟩ hcont.continuousOn
  refine ⟨xStar, hxStarK.1, fun z hzC ↦ ?_⟩
  rcases le_or_gt (N₁ (z - xF)) r with hzr | hzr
  · exact isMinOn_iff.mp hxStarMin z ⟨hzC, N₁.mem_closedBall.mpr hzr⟩
  · exact (isMinOn_iff.mp hxStarMin z₀ hz₀K).trans hzr.le

/-! ### 1. Linear Binary Classifier -/

/-- Binary linear classifier returning `1` when `0 ≤ ⟪a, x⟫_ℝ - b` and `-1` otherwise. -/
noncomputable def linearClassifier (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ := if 0 ≤ ⟪a, x⟫_ℝ - b then 1 else -1
theorem linearClassifier_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    linearClassifier a b x = if 0 ≤ ⟪a, x⟫_ℝ - b then 1 else -1 := by rfl

/-- `linearClassifier a b x = 1` holds if and only if `b ≤ ⟪a, x⟫_ℝ`. -/
theorem linearClassifier_eq_one_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {x : EuclideanSpace ℝ (Fin p)} : linearClassifier a b x = 1 ↔ b ≤ ⟪a, x⟫_ℝ := by
  rw [linearClassifier_def]; split_ifs with h
  · exact ⟨fun _ ↦ sub_nonneg.mp h, fun _ ↦ rfl⟩
  · exact ⟨fun hne ↦ by norm_num at hne, fun hle ↦ absurd (sub_nonneg.mpr hle) h⟩

/-- `linearClassifier a b x = -1` holds if and only if `⟪a, x⟫_ℝ < b`. -/
theorem linearClassifier_eq_neg_one_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {x : EuclideanSpace ℝ (Fin p)} : linearClassifier a b x = -1 ↔ ⟪a, x⟫_ℝ < b := by
  rw [linearClassifier_def]; split_ifs with h
  · exact ⟨fun hne ↦ by norm_num at hne, fun hlt ↦ absurd h (not_le.mpr (sub_neg.mpr hlt))⟩
  · exact ⟨fun _ ↦ sub_neg.mp (lt_of_not_ge h), fun _ ↦ rfl⟩

/-- Every input `x` is classified as either `1` or `-1`. -/
theorem linearClassifier_eq_one_or_neg_one (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    linearClassifier a b x = 1 ∨ linearClassifier a b x = -1 := by
  rw [linearClassifier_def]; split_ifs <;> simp

@[simp] theorem linearClassifier_ne_zero (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : linearClassifier a b x ≠ 0 := by
  rcases linearClassifier_eq_one_or_neg_one a b x with h | h <;> rw [h] <;> norm_num
@[simp] theorem sq_linearClassifier (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : linearClassifier a b x ^ 2 = 1 := by
  rcases linearClassifier_eq_one_or_neg_one a b x with h | h <;> rw [h] <;> norm_num
@[simp] theorem mul_self_linearClassifier (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    linearClassifier a b x * linearClassifier a b x = 1 := by
  simpa [sq] using sq_linearClassifier a b x
@[simp] theorem abs_linearClassifier (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : |linearClassifier a b x| = 1 := by
  rcases linearClassifier_eq_one_or_neg_one a b x with h | h <;> rw [h] <;> norm_num

/-- Signed margin `linearClassifier a b x * (⟪a, x⟫_ℝ - b)` is always nonnegative. -/
theorem mul_sub_nonneg_linearClassifier (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : 0 ≤ linearClassifier a b x * (⟪a, x⟫_ℝ - b) := by
  rw [linearClassifier_def]; split_ifs with h
  · simpa using h
  · linarith [lt_of_not_ge h]

/-- Scaling `(a, b)` by a strictly positive scalar preserves `linearClassifier` everywhere. -/
theorem linearClassifier_smul_pos {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin p))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    linearClassifier (c • a) (c * b) x = linearClassifier a b x := by
  have hsign : 0 ≤ ⟪c • a, x⟫_ℝ - c * b ↔ 0 ≤ ⟪a, x⟫_ℝ - b := by
    rw [real_inner_smul_left, ← mul_sub]; exact mul_nonneg_iff_of_pos_left hc
  simp only [linearClassifier_def, hsign]

/-- A nonzero vector in `EuclideanSpace ℝ (Fin p)` witnesses positive dimension `0 < p`. -/
theorem pos_dim_of_ne_zero {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) : 0 < p := by
  by_contra hp; rcases Nat.eq_zero_of_not_pos hp with rfl; exact ha (Subsingleton.elim a 0)

/-- When `a ≠ 0`, both a positive (`1`) instance and a negative (`-1`) instance exist. -/
theorem exists_yes_and_no_of_ne_zero {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ) :
    (∃ x, linearClassifier a b x = 1) ∧ (∃ y, linearClassifier a b y = -1) := by
  let x₀ : EuclideanSpace ℝ (Fin p) := (b / ‖a‖ ^ 2) • a
  have hx₀ : ⟪a, x₀⟫_ℝ = b := inner_smul_div_norm_sq ha b
  refine ⟨⟨x₀, linearClassifier_eq_one_iff.mpr hx₀.ge⟩, ⟨x₀ - a, ?_⟩⟩
  rw [linearClassifier_eq_neg_one_iff, inner_sub_right, hx₀, real_inner_self_eq_norm_sq]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ha)]

/-! ### 2. Equivalent Hyperplanes -/

/-- Two hyperplane parameter pairs `(a, b)` and `(aHat, bHat)` are equivalent if their zero loci
in `EuclideanSpace ℝ (Fin p)` coincide. -/
def EquivalentHyperplane (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (aHat : EuclideanSpace ℝ (Fin p)) (bHat : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin p), ⟪aHat, x⟫_ℝ - bHat = 0 ↔ ⟪a, x⟫_ℝ - b = 0
theorem equivalentHyperplane_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (aHat : EuclideanSpace ℝ (Fin p)) (bHat : ℝ) :
    EquivalentHyperplane a b aHat bHat =
      ∀ x : EuclideanSpace ℝ (Fin p), ⟪aHat, x⟫_ℝ - bHat = 0 ↔ ⟪a, x⟫_ℝ - b = 0 := by rfl
@[simp, grind =] theorem equivalentHyperplane_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {aHat : EuclideanSpace ℝ (Fin p)} {bHat : ℝ} :
    EquivalentHyperplane a b aHat bHat ↔
      ∀ x : EuclideanSpace ℝ (Fin p), ⟪aHat, x⟫_ℝ - bHat = 0 ↔ ⟪a, x⟫_ℝ - b = 0 := by rfl
theorem EquivalentHyperplane.refl (a : EuclideanSpace ℝ (Fin p)) (b : ℝ) :
    EquivalentHyperplane a b a b := by intro _; rfl
theorem EquivalentHyperplane.symm {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {aHat : EuclideanSpace ℝ (Fin p)} {bHat : ℝ} (h : EquivalentHyperplane a b aHat bHat) :
    EquivalentHyperplane aHat bHat a b := by intro x; exact (h x).symm
theorem EquivalentHyperplane.trans {a₁ : EuclideanSpace ℝ (Fin p)} {b₁ : ℝ}
    {a₂ : EuclideanSpace ℝ (Fin p)} {b₂ : ℝ} {a₃ : EuclideanSpace ℝ (Fin p)} {b₃ : ℝ}
    (h₁₂ : EquivalentHyperplane a₁ b₁ a₂ b₂) (h₂₃ : EquivalentHyperplane a₂ b₂ a₃ b₃) :
    EquivalentHyperplane a₁ b₁ a₃ b₃ := by intro x; exact (h₂₃ x).trans (h₁₂ x)

/-- Scaling `(a, b)` by any nonzero scalar `c ≠ 0` yields an equivalent hyperplane. -/
theorem equivalentHyperplane_of_smul {c : ℝ} (hc : c ≠ 0) (a : EuclideanSpace ℝ (Fin p))
    (b : ℝ) : EquivalentHyperplane a b (c • a) (c * b) := by
  intro x; rw [real_inner_smul_left, ← mul_sub, mul_eq_zero_iff_left hc]

/-- For `a ≠ 0`, `(aHat, bHat)` is equivalent to `(a, b)` iff `(aHat, bHat) = (c • a, c * b)`
for some nonzero scalar `c : ℝ`. -/
theorem equivalentHyperplane_iff_exists_smul {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    {b : ℝ} {aHat : EuclideanSpace ℝ (Fin p)} {bHat : ℝ} :
    EquivalentHyperplane a b aHat bHat ↔
      ∃ c : ℝ, c ≠ 0 ∧ aHat = c • a ∧ bHat = c * b := by
  refine ⟨fun h ↦ ?_,
    fun ⟨c, hc, haHat, hbHat⟩ ↦ haHat ▸ hbHat ▸ equivalentHyperplane_of_smul hc a b⟩
  have hnorm_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  let x₀ : EuclideanSpace ℝ (Fin p) := (b / ‖a‖ ^ 2) • a
  have hx₀_a : ⟪a, x₀⟫_ℝ = b := inner_smul_div_norm_sq ha b
  have hx₀_hat : ⟪aHat, x₀⟫_ℝ = bHat := sub_eq_zero.mp ((h x₀).mpr (sub_eq_zero.mpr hx₀_a))
  have horth : ∀ u : EuclideanSpace ℝ (Fin p), ⟪a, u⟫_ℝ = 0 → ⟪aHat, u⟫_ℝ = 0 := fun u hu ↦ by
    have hxu : ⟪a, x₀ + u⟫_ℝ - b = 0 := by rw [inner_add_right, hx₀_a, hu, add_zero, sub_self]
    have hhat_u := (h (x₀ + u)).mpr hxu; rw [inner_add_right, hx₀_hat] at hhat_u; linarith
  let c : ℝ := ⟪aHat, a⟫_ℝ / ‖a‖ ^ 2
  have haHat : aHat = c • a := by
    apply sub_eq_zero.mp <| inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
    let w : EuclideanSpace ℝ (Fin p) := aHat - c • a
    let u : EuclideanSpace ℝ (Fin p) := w - (⟪a, w⟫_ℝ / ‖a‖ ^ 2) • a
    have hu : ⟪a, u⟫_ℝ = 0 := by
      simp only [u, inner_sub_right, inner_smul_div_norm_sq ha, sub_self]
    have hhat_u : ⟪aHat, u⟫_ℝ = 0 := horth u hu
    rw [inner_sub_right, real_inner_smul_right] at hhat_u
    change ⟪aHat - c • a, w⟫_ℝ = 0; rw [inner_sub_left, real_inner_smul_left]
    have heq : (⟪a, w⟫_ℝ / ‖a‖ ^ 2) * ⟪aHat, a⟫_ℝ = c * ⟪a, w⟫_ℝ := by dsimp [c]; ring
    linarith
  have hbHat : bHat = c * b := by rw [← hx₀_hat, haHat, real_inner_smul_left, hx₀_a]
  have hc : c ≠ 0 := fun hc0 ↦ by
    have hcontra := (h (x₀ + a)).mp (by simp [haHat, hbHat, hc0])
    rw [inner_add_right, hx₀_a, real_inner_self_eq_norm_sq, add_sub_cancel_left] at hcontra
    exact hnorm_sq hcontra
  exact ⟨c, hc, haHat, hbHat⟩

/-- Any hyperplane equivalent to `(a, b)` with `a ≠ 0` also has a nonzero normal vector. -/
theorem EquivalentHyperplane.ne_zero {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {aHat : EuclideanSpace ℝ (Fin p)} {bHat : ℝ} (h : EquivalentHyperplane a b aHat bHat) :
    aHat ≠ 0 := by
  obtain ⟨c, hc, rfl, _⟩ := (equivalentHyperplane_iff_exists_smul ha).mp h
  exact smul_ne_zero hc ha

/-! ### 3. Factual Queries -/

/-- The factual query mechanism `q_F(x) = h_{a,b}(x)` returning the binary label of `x`. -/
noncomputable def factualQuery (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ := linearClassifier a b x
theorem factualQuery_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ) :
    factualQuery a b = linearClassifier a b := by rfl
@[simp, grind =] theorem factualQuery_apply (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : factualQuery a b x = linearClassifier a b x := by rfl

/-! ### 4. Opposite Closed Classification Region -/

/-- Closed halfspace `{z | factualQuery a b xF * (⟪a, z⟫_ℝ - b) ≤ 0}` opposite to `xF`. -/
def oppositeClosedRegion (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  {z | factualQuery a b xF * (⟪a, z⟫_ℝ - b) ≤ 0}
theorem oppositeClosedRegion_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) :
    oppositeClosedRegion a b xF = {z | factualQuery a b xF * (⟪a, z⟫_ℝ - b) ≤ 0} := by rfl
@[simp, grind =] theorem mem_oppositeClosedRegion_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {xF z : EuclideanSpace ℝ (Fin p)} :
    z ∈ oppositeClosedRegion a b xF ↔ factualQuery a b xF * (⟪a, z⟫_ℝ - b) ≤ 0 := by rfl
theorem mem_oppositeClosedRegion_of_neg_one {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {xF z : EuclideanSpace ℝ (Fin p)} (h : factualQuery a b xF = -1) :
    z ∈ oppositeClosedRegion a b xF ↔ b ≤ ⟪a, z⟫_ℝ := by
  rw [mem_oppositeClosedRegion_iff, h]; constructor <;> intro hz <;> linarith
theorem mem_oppositeClosedRegion_of_one {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {xF z : EuclideanSpace ℝ (Fin p)} (h : factualQuery a b xF = 1) :
    z ∈ oppositeClosedRegion a b xF ↔ ⟪a, z⟫_ℝ ≤ b := by
  rw [mem_oppositeClosedRegion_iff, h]; constructor <;> intro hz <;> linarith

/-- `oppositeClosedRegion a b xF` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_oppositeClosedRegion (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) : IsClosed (oppositeClosedRegion a b xF) := by
  change IsClosed {z : EuclideanSpace ℝ (Fin p) | factualQuery a b xF * (⟪a, z⟫_ℝ - b) ≤ 0}
  exact isClosed_le (continuous_const.mul
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).sub continuous_const))
    continuous_const

/-- `oppositeClosedRegion a b xF` is convex in `EuclideanSpace ℝ (Fin p)`. -/
theorem convex_oppositeClosedRegion (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (xF : EuclideanSpace ℝ (Fin p)) : Convex ℝ (oppositeClosedRegion a b xF) := by
  intro x hx y hy u v hu hv huv; rw [mem_oppositeClosedRegion_iff] at hx hy ⊢
  have hlin : factualQuery a b xF * (⟪a, u • x + v • y⟫_ℝ - b) =
      u * (factualQuery a b xF * (⟪a, x⟫_ℝ - b)) +
        v * (factualQuery a b xF * (⟪a, y⟫_ℝ - b)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination (factualQuery a b xF * b) * huv
  rw [hlin]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hy)

/-- For `a ≠ 0` and every `xF`, `oppositeClosedRegion a b xF` equals the closure of
`{z | linearClassifier a b z ≠ linearClassifier a b xF}`. -/
theorem oppositeClosedRegion_eq_closure {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0)
    (b : ℝ) (xF : EuclideanSpace ℝ (Fin p)) :
    oppositeClosedRegion a b xF =
      closure {z | linearClassifier a b z ≠ linearClassifier a b xF} := by
  rcases linearClassifier_eq_one_or_neg_one a b xF with hxF | hxF
  · have hqf : factualQuery a b xF = 1 := by simp [hxF]
    have hstrict : {z | linearClassifier a b z ≠ linearClassifier a b xF} =
        {z | ⟪a, z⟫_ℝ < b} := by
      ext z; change linearClassifier a b z ≠ linearClassifier a b xF ↔ ⟪a, z⟫_ℝ < b; rw [hxF]
      rcases linearClassifier_eq_one_or_neg_one a b z with hz | hz
      · have hle := linearClassifier_eq_one_iff.mp hz
        rw [hz]; exact ⟨fun h ↦ absurd rfl h, fun hlt ↦ by linarith⟩
      · have hlt := linearClassifier_eq_neg_one_iff.mp hz
        rw [hz]; exact ⟨fun _ ↦ hlt, fun _ ↦ by norm_num⟩
    rw [hstrict]; apply Set.Subset.antisymm
    · intro z hz
      have hzb : ⟪a, z⟫_ℝ ≤ b := (mem_oppositeClosedRegion_of_one hqf).mp hz
      rw [Metric.mem_closure_iff]; intro ε hε
      have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
      let t : ℝ := ε / (2 * ‖a‖)
      have ht : 0 < t := div_pos hε (mul_pos two_pos han)
      refine ⟨z - t • a, ?_, ?_⟩
      · change ⟪a, z - t • a⟫_ℝ < b
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [mul_pos ht (sq_pos_of_pos han)]
      · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hcalc : ε / (2 * ‖a‖) * ‖a‖ = ε / 2 := by field_simp [han.ne']
        dsimp only [t]; rw [hcalc]; linarith
    · exact closure_minimal (fun z hz ↦ (mem_oppositeClosedRegion_of_one hqf).mpr (le_of_lt hz))
        (isClosed_oppositeClosedRegion a b xF)
  · have hqf : factualQuery a b xF = -1 := by simp [hxF]
    have heq : {z | linearClassifier a b z ≠ linearClassifier a b xF} =
        oppositeClosedRegion a b xF := by
      ext z; rw [mem_oppositeClosedRegion_of_neg_one hqf]
      change linearClassifier a b z ≠ linearClassifier a b xF ↔ b ≤ ⟪a, z⟫_ℝ; rw [hxF]
      rcases linearClassifier_eq_one_or_neg_one a b z with hz | hz
      · have hle := linearClassifier_eq_one_iff.mp hz
        rw [hz]; exact ⟨fun _ ↦ hle, fun _ ↦ by norm_num⟩
      · have hlt := linearClassifier_eq_neg_one_iff.mp hz
        rw [hz]; exact ⟨fun h ↦ absurd rfl h, fun hle ↦ by linarith⟩
    rw [heq, (isClosed_oppositeClosedRegion a b xF).closure_eq]

/-- `xF ∈ oppositeClosedRegion a b xF` holds iff `xF` lies on the hyperplane `⟪a, xF⟫_ℝ = b`. -/
theorem self_mem_oppositeClosedRegion_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {xF : EuclideanSpace ℝ (Fin p)} : xF ∈ oppositeClosedRegion a b xF ↔ ⟪a, xF⟫_ℝ = b := by
  rw [mem_oppositeClosedRegion_iff, factualQuery_apply]; constructor
  · intro hle
    have heq := le_antisymm hle (mul_sub_nonneg_linearClassifier a b xF)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (linearClassifier_ne_zero a b xF))
  · intro heq; rw [heq, sub_self, mul_zero]

/-! ### 5. Counterfactual Queries -/

/-- `xCF` is an optimal counterfactual for `xF` if `xCF ∈ oppositeClosedRegion a b xF` and `xCF`
minimizes `N₁ (z - xF)` over `oppositeClosedRegion a b xF`. -/
def IsOptimalCF (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (xF xCF : EuclideanSpace ℝ (Fin p)) : Prop :=
  xCF ∈ oppositeClosedRegion a b xF ∧
    ∀ z ∈ oppositeClosedRegion a b xF, N₁ (xCF - xF) ≤ N₁ (z - xF)
theorem isOptimalCF_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (xF xCF : EuclideanSpace ℝ (Fin p)) :
    IsOptimalCF a b N₁ xF xCF = (xCF ∈ oppositeClosedRegion a b xF ∧
      ∀ z ∈ oppositeClosedRegion a b xF, N₁ (xCF - xF) ≤ N₁ (z - xF)) := by rfl
@[simp, grind =] theorem isOptimalCF_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {xF xCF : EuclideanSpace ℝ (Fin p)} :
    IsOptimalCF a b N₁ xF xCF ↔ xCF ∈ oppositeClosedRegion a b xF ∧
      ∀ z ∈ oppositeClosedRegion a b xF, N₁ (xCF - xF) ≤ N₁ (z - xF) := by rfl
theorem IsOptimalCF.mem_oppositeClosedRegion {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hCF : IsOptimalCF a b N₁ xF xCF) : xCF ∈ oppositeClosedRegion a b xF := by exact hCF.1
theorem IsOptimalCF.le {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hCF : IsOptimalCF a b N₁ xF xCF) {z : EuclideanSpace ℝ (Fin p)}
    (hz : z ∈ oppositeClosedRegion a b xF) : N₁ (xCF - xF) ≤ N₁ (z - xF) := by exact hCF.2 z hz

/-- `qCF` is a counterfactual query mechanism if `qCF x` is optimal for every input `x`. -/
def IsCFMechanism (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ x, IsOptimalCF a b N₁ x (qCF x)
theorem isCFMechanism_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    IsCFMechanism a b N₁ qCF = ∀ x, IsOptimalCF a b N₁ x (qCF x) := by rfl
@[simp, grind =] theorem isCFMechanism_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    {qCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} :
    IsCFMechanism a b N₁ qCF ↔ ∀ x, IsOptimalCF a b N₁ x (qCF x) := by rfl

/-- Under `N₁.IsNorm`, an optimal counterfactual `xCF` equals `xF` iff `⟪a, xF⟫_ℝ = b`. -/
theorem IsOptimalCF.eq_self_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hN₁ : N₁.IsNorm) (hCF : IsOptimalCF a b N₁ xF xCF) : xCF = xF ↔ ⟪a, xF⟫_ℝ = b := by
  refine ⟨fun h ↦ self_mem_oppositeClosedRegion_iff.mp (h ▸ hCF.1), fun hxF ↦ ?_⟩
  have hmem : xF ∈ oppositeClosedRegion a b xF := self_mem_oppositeClosedRegion_iff.mpr hxF
  have hle : N₁ (xCF - xF) ≤ 0 := by simpa using hCF.2 xF hmem
  exact sub_eq_zero.mp (hN₁.eq_zero_iff.mp (le_antisymm hle (apply_nonneg N₁ _)))
theorem IsOptimalCF.ne_self_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {xF xCF : EuclideanSpace ℝ (Fin p)}
    (hN₁ : N₁.IsNorm) (hCF : IsOptimalCF a b N₁ xF xCF) : xCF ≠ xF ↔ ⟪a, xF⟫_ℝ ≠ b :=
  not_congr (hCF.eq_self_iff hN₁)

/-- Existence of an optimal counterfactual `xCF` whenever `a ≠ 0` and `N₁.IsNorm`. -/
theorem exists_isOptimalCF {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    (xF : EuclideanSpace ℝ (Fin p)) : ∃ xCF, IsOptimalCF a b N₁ xF xCF := by
  have hne : (oppositeClosedRegion a b xF).Nonempty := ⟨(b / ‖a‖ ^ 2) • a, by
    rw [mem_oppositeClosedRegion_iff, inner_smul_div_norm_sq ha b, sub_self, mul_zero]⟩
  obtain ⟨xCF, hxCF, hmin⟩ :=
    exists_min_seminorm_on_isClosed hN₁ (isClosed_oppositeClosedRegion a b xF) hne xF
  exact ⟨xCF, hxCF, hmin⟩

/-! ### 6. Robust Counterfactual Queries -/

/-- Robust opposite region `{z | ∀ s ∈ S, z + s ∈ oppositeClosedRegion a b xF}`. -/
def robustOppositeRegion (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) (xF : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin p)) := {z | ∀ s ∈ S, z + s ∈ oppositeClosedRegion a b xF}
theorem robustOppositeRegion_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) (xF : EuclideanSpace ℝ (Fin p)) :
    robustOppositeRegion a b S xF =
      {z | ∀ s ∈ S, z + s ∈ oppositeClosedRegion a b xF} := by rfl
@[simp, grind =] theorem mem_robustOppositeRegion_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} {xF z : EuclideanSpace ℝ (Fin p)} :
    z ∈ robustOppositeRegion a b S xF ↔ ∀ s ∈ S, z + s ∈ oppositeClosedRegion a b xF := by rfl
theorem isClosed_robustOppositeRegion (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) (xF : EuclideanSpace ℝ (Fin p)) :
    IsClosed (robustOppositeRegion a b S xF) := by
  have heq : robustOppositeRegion a b S xF =
      ⋂ s ∈ S, (fun z : EuclideanSpace ℝ (Fin p) ↦ z + s) ⁻¹' oppositeClosedRegion a b xF := by
    ext z; simp [mem_robustOppositeRegion_iff]
  rw [heq]
  exact isClosed_biInter fun s _ ↦
    (isClosed_oppositeClosedRegion a b xF).preimage (continuous_id.add continuous_const)

/-- `xRCF` is an optimal robust counterfactual for `xF` if `xRCF ∈ robustOppositeRegion a b S xF`
and `xRCF` minimizes `N₁ (z - xF)` over `robustOppositeRegion a b S xF`. -/
def IsOptimalRCF (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (S : Set (EuclideanSpace ℝ (Fin p)))
    (xF xRCF : EuclideanSpace ℝ (Fin p)) : Prop :=
  xRCF ∈ robustOppositeRegion a b S xF ∧
    ∀ z ∈ robustOppositeRegion a b S xF, N₁ (xRCF - xF) ≤ N₁ (z - xF)
theorem isOptimalRCF_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (S : Set (EuclideanSpace ℝ (Fin p)))
    (xF xRCF : EuclideanSpace ℝ (Fin p)) :
    IsOptimalRCF a b N₁ S xF xRCF = (xRCF ∈ robustOppositeRegion a b S xF ∧
      ∀ z ∈ robustOppositeRegion a b S xF, N₁ (xRCF - xF) ≤ N₁ (z - xF)) := by rfl
@[simp, grind =] theorem isOptimalRCF_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {S : Set (EuclideanSpace ℝ (Fin p))}
    {xF xRCF : EuclideanSpace ℝ (Fin p)} :
    IsOptimalRCF a b N₁ S xF xRCF ↔ xRCF ∈ robustOppositeRegion a b S xF ∧
      ∀ z ∈ robustOppositeRegion a b S xF, N₁ (xRCF - xF) ≤ N₁ (z - xF) := by rfl
theorem IsOptimalRCF.mem_robustOppositeRegion {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {S : Set (EuclideanSpace ℝ (Fin p))}
    {xF xRCF : EuclideanSpace ℝ (Fin p)} (hRCF : IsOptimalRCF a b N₁ S xF xRCF) :
    xRCF ∈ robustOppositeRegion a b S xF := by exact hRCF.1
theorem IsOptimalRCF.le {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {S : Set (EuclideanSpace ℝ (Fin p))}
    {xF xRCF : EuclideanSpace ℝ (Fin p)} (hRCF : IsOptimalRCF a b N₁ S xF xRCF)
    {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ robustOppositeRegion a b S xF) :
    N₁ (xRCF - xF) ≤ N₁ (z - xF) := by exact hRCF.2 z hz

/-- `qRCF` is a robust counterfactual query mechanism if `qRCF x` is optimal for every `x`. -/
def IsRCFMechanism (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (S : Set (EuclideanSpace ℝ (Fin p)))
    (qRCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ x, IsOptimalRCF a b N₁ S x (qRCF x)
theorem isRCFMechanism_def (a : EuclideanSpace ℝ (Fin p)) (b : ℝ)
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (S : Set (EuclideanSpace ℝ (Fin p)))
    (qRCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :
    IsRCFMechanism a b N₁ S qRCF = ∀ x, IsOptimalRCF a b N₁ S x (qRCF x) := by rfl
@[simp, grind =] theorem isRCFMechanism_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {S : Set (EuclideanSpace ℝ (Fin p))}
    {qRCF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} :
    IsRCFMechanism a b N₁ S qRCF ↔ ∀ x, IsOptimalRCF a b N₁ S x (qRCF x) := by rfl

/-- Dual-norm halfspace reformulation of `robustOppositeRegion` over `N₂.closedBall 0 ρ`. -/
theorem mem_robustOppositeRegion_closedBall_iff {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {xF z : EuclideanSpace ℝ (Fin p)} :
    z ∈ robustOppositeRegion a b (N₂.closedBall 0 ρ) xF ↔
      factualQuery a b xF * (⟪a, z⟫_ℝ - b) + ρ * N₂.dualInner a ≤ 0 := by
  let q : ℝ := factualQuery a b xF
  have hq_norm : N₂.dualInner (q • a) = N₂.dualInner a := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]; simp [q]
  have hpoint : ∀ s : EuclideanSpace ℝ (Fin p),
      (z + s ∈ oppositeClosedRegion a b xF) ↔ ⟪q • a, s⟫_ℝ ≤ -(q * (⟪a, z⟫_ℝ - b)) := by
    intro s; rw [mem_oppositeClosedRegion_iff, inner_add_right, real_inner_smul_left]
    change q * (⟪a, z⟫_ℝ + ⟪a, s⟫_ℝ - b) ≤ 0 ↔ q * ⟪a, s⟫_ℝ ≤ -(q * (⟪a, z⟫_ℝ - b))
    constructor <;> intro hs <;> linarith
  rw [mem_robustOppositeRegion_iff]; simp_rw [Seminorm.mem_closedBall_zero, hpoint]
  rw [hN₂.forall_mem_closedBall_inner_le_iff hρ (q • a) (-(q * (⟪a, z⟫_ℝ - b))), hq_norm]
  change ρ * N₂.dualInner a ≤ -(factualQuery a b xF * (⟪a, z⟫_ℝ - b)) ↔ _
  constructor <;> intro hz <;> linarith

/-- When `a ≠ 0` and `0 < ρ`, every optimal robust counterfactual over `N₂.closedBall 0 ρ`
strictly differs from `xF`. -/
theorem IsOptimalRCF.ne_self {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) : xRCF ≠ xF := by
  rintro rfl
  have hmem := (mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le).mp hRCF.1
  have hpos : 0 < ρ * N₂.dualInner a := mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
  have hnonneg : 0 ≤ factualQuery a b xRCF * (⟪a, xRCF⟫_ℝ - b) := by
    simpa using mul_sub_nonneg_linearClassifier a b xRCF
  linarith

/-- When `a ≠ 0` and `0 < ρ`, every optimal robust counterfactual over `N₂.closedBall 0 ρ`
has opposite factual classification to `xF`. -/
theorem IsOptimalRCF.factualQuery_eq_neg {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) {b : ℝ}
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₂ : N₂.IsNorm) {ρ : ℝ} (hρ : 0 < ρ)
    {xF xRCF : EuclideanSpace ℝ (Fin p)}
    (hRCF : IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF) :
    factualQuery a b xRCF = -factualQuery a b xF := by
  have hmem := (mem_robustOppositeRegion_closedBall_iff hN₂ hρ.le).mp hRCF.1
  have hpos : 0 < ρ * N₂.dualInner a := mul_pos hρ (hN₂.dualInner_isNorm.pos_of_ne_zero ha)
  simp only [factualQuery_apply] at hmem ⊢
  rcases linearClassifier_eq_one_or_neg_one a b xF with hxF | hxF <;> rw [hxF] at hmem ⊢
  · simpa using linearClassifier_eq_neg_one_iff.mpr (by linarith : ⟪a, xRCF⟫_ℝ < b)
  · simpa using linearClassifier_eq_one_iff.mpr (by linarith : b ≤ ⟪a, xRCF⟫_ℝ)

/-- Existence of an optimal robust counterfactual over `N₂.closedBall 0 ρ` (`0 ≤ ρ`, `a ≠ 0`). -/
theorem exists_isOptimalRCF_closedBall {a : EuclideanSpace ℝ (Fin p)} (ha : a ≠ 0) (b : ℝ)
    {N₁ N₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm) (hN₂ : N₂.IsNorm)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (xF : EuclideanSpace ℝ (Fin p)) :
    ∃ xRCF, IsOptimalRCF a b N₁ (N₂.closedBall 0 ρ) xF xRCF := by
  have hne : (robustOppositeRegion a b (N₂.closedBall 0 ρ) xF).Nonempty := by
    let q : ℝ := factualQuery a b xF
    refine ⟨((b - q * (ρ * N₂.dualInner a)) / ‖a‖ ^ 2) • a, ?_⟩
    rw [mem_robustOppositeRegion_closedBall_iff hN₂ hρ, inner_smul_div_norm_sq ha]
    have hq2 : q * q = 1 := by simp [q]
    change q * (b - q * (ρ * N₂.dualInner a) - b) + ρ * N₂.dualInner a ≤ 0
    linear_combination -(ρ * N₂.dualInner a) * hq2
  obtain ⟨xRCF, hxRCF, hmin⟩ := exists_min_seminorm_on_isClosed hN₁
    (isClosed_robustOppositeRegion a b (N₂.closedBall 0 ρ) xF) hne xF
  exact ⟨xRCF, hxRCF, hmin⟩

/-! ### 7. Differentiable Norms -/

/-- A seminorm `N` on `EuclideanSpace ℝ (Fin p)` is a differentiable norm if `N.IsNorm` holds
and `N` is Fréchet-differentiable at every `x ≠ 0`. -/
def IsDifferentiableNorm (N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) : Prop :=
  N.IsNorm ∧ ∀ x : EuclideanSpace ℝ (Fin p), x ≠ 0 → DifferentiableAt ℝ N x
theorem isDifferentiableNorm_def (N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    IsDifferentiableNorm N =
      (N.IsNorm ∧ ∀ x : EuclideanSpace ℝ (Fin p), x ≠ 0 → DifferentiableAt ℝ N x) := by rfl
@[simp, grind =] theorem isDifferentiableNorm_iff {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} :
    IsDifferentiableNorm N ↔
      N.IsNorm ∧ ∀ x : EuclideanSpace ℝ (Fin p), x ≠ 0 → DifferentiableAt ℝ N x := by rfl
theorem IsDifferentiableNorm.isNorm {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN : IsDifferentiableNorm N) : N.IsNorm := by exact hN.1
theorem IsDifferentiableNorm.differentiableAt {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))}
    (hN : IsDifferentiableNorm N) {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    DifferentiableAt ℝ N x := by exact hN.2 x hx

/-- Singleton subdifferential `{gradient N x}` of a differentiable norm `N` at `x ≠ 0`. -/
theorem IsDifferentiableNorm.subdifferential_eq_singleton_gradient
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN : IsDifferentiableNorm N)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p))) (fun y ↦ (N y : EReal)) x =
      {gradient N x} :=
  TauCeti.subdifferential_innerₗ_coe_eq_singleton_gradient N.convexOn (hN.differentiableAt hx)
theorem IsDifferentiableNorm.mem_subdifferential_iff_eq_gradient
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN : IsDifferentiableNorm N)
    {x v : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p))) (fun y ↦ (N y : EReal)) x ↔
      v = gradient N x :=
  TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_gradient N.convexOn (hN.differentiableAt hx)
theorem IsDifferentiableNorm.inner_gradient_self
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN : IsDifferentiableNorm N)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) : ⟪gradient N x, x⟫_ℝ = N x :=
  ((hN.isNorm.mem_subdifferential_innerₗ_iff x (gradient N x)).mp
    ((hN.mem_subdifferential_iff_eq_gradient hx).mpr rfl)).1
theorem IsDifferentiableNorm.dualInner_gradient
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN : IsDifferentiableNorm N)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) : N.dualInner (gradient N x) = 1 := by
  have hsub := (hN.isNorm.mem_subdifferential_innerₗ_iff x (gradient N x)).mp
    ((hN.mem_subdifferential_iff_eq_gradient hx).mpr rfl)
  apply le_antisymm hsub.2
  have hpos : 0 < N x := hN.isNorm.pos_of_ne_zero hx
  have hcs := hN.isNorm.inner_le_dualInner_mul (gradient N x) x; rw [hsub.1] at hcs; nlinarith
theorem IsDifferentiableNorm.gradient_ne_zero
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN : IsDifferentiableNorm N)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) : gradient N x ≠ 0 := fun hg0 ↦ by
  have heq := hN.inner_gradient_self hx
  rw [hg0, inner_zero_left] at heq; exact (hN.isNorm.ne_zero_of_ne_zero hx) heq.symm

/-- The Euclidean norm `normSeminorm ℝ (EuclideanSpace ℝ (Fin p))` is a differentiable norm. -/
theorem isDifferentiableNorm_normSeminorm :
    IsDifferentiableNorm (normSeminorm ℝ (EuclideanSpace ℝ (Fin p))) := by
  refine ⟨Seminorm.isNorm_normSeminorm, fun x hx ↦ ?_⟩
  rw [coe_normSeminorm]; exact differentiableAt_id.norm ℝ hx

/-- The planar `ℓ₁` norm `EuclideanSpace.lpSeminorm (Fin 2) 1` is not a differentiable norm. -/
theorem not_isDifferentiableNorm_lpSeminorm_one_fin2 :
    ¬ IsDifferentiableNorm (EuclideanSpace.lpSeminorm (Fin 2) 1) := fun hdiff ↦ by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [x₀] at hval
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hv₀ :=
    (EuclideanSpace.mem_subdifferential_lpSeminorm_one_corner_iff v₀).mpr (by norm_num [v₀])
  have hv₁ :=
    (EuclideanSpace.mem_subdifferential_lpSeminorm_one_corner_iff v₁).mpr (by norm_num [v₁])
  have hv_eq : v₀ = v₁ := ((hdiff.mem_subdifferential_iff_eq_gradient hx₀).mp hv₀).trans
    ((hdiff.mem_subdifferential_iff_eq_gradient hx₀).mp hv₁).symm
  have hval := congr_fun (congr_arg WithLp.ofLp hv_eq) 1; norm_num [v₀, v₁] at hval

/-- The planar `ℓ_∞` norm `EuclideanSpace.lpSeminorm (Fin 2) ⊤` is not a differentiable norm. -/
theorem not_isDifferentiableNorm_lpSeminorm_top_fin2 :
    ¬ IsDifferentiableNorm (EuclideanSpace.lpSeminorm (Fin 2) ⊤) := fun hdiff ↦ by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [x₀] at hval
  have hnorm_x₀ : EuclideanSpace.lpSeminorm (Fin 2) ⊤ x₀ = 1 := by
    rw [EuclideanSpace.lpSeminorm_top_eq_sup']; apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num [x₀]
    · have h0 : |x₀.ofLp 0| = 1 := by norm_num [x₀]
      exact h0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ |x₀.ofLp i|) (Finset.mem_univ 0)
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hv₀ : v₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (EuclideanSpace.lpSeminorm (Fin 2) ⊤ x : EReal)) x₀ := by
    rw [(EuclideanSpace.isNorm_lpSeminorm (ι := Fin 2) ⊤).mem_subdifferential_innerₗ_iff,
      EuclideanSpace.dualInner_lpSeminorm_top, hnorm_x₀,
      EuclideanSpace.lpSeminorm_one_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [v₀, x₀]
  have hv₁ : v₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (EuclideanSpace.lpSeminorm (Fin 2) ⊤ x : EReal)) x₀ := by
    rw [(EuclideanSpace.isNorm_lpSeminorm (ι := Fin 2) ⊤).mem_subdifferential_innerₗ_iff,
      EuclideanSpace.dualInner_lpSeminorm_top, hnorm_x₀,
      EuclideanSpace.lpSeminorm_one_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [v₁, x₀]
  have hv_eq : v₀ = v₁ := ((hdiff.mem_subdifferential_iff_eq_gradient hx₀).mp hv₀).trans
    ((hdiff.mem_subdifferential_iff_eq_gradient hx₀).mp hv₁).symm
  have hval := congr_fun (congr_arg WithLp.ofLp hv_eq) 0; norm_num [v₀, v₁] at hval

end Papers.arxiv_2602_09748

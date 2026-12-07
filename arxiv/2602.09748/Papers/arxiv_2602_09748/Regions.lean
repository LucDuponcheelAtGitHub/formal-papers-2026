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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2602_09748.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FinCases

/-!
# Factual and Counterfactual Classification Regions

Dual and conic characterizations of guaranteed `'No'` and `'Yes'` classification regions under
factual and counterfactual query observations from Section 3 and Section 4.1 of Daan Otto,
Jannis Kurtz, Dick den Hertog, and Ilker Birbil, *Linear Model Extraction via Factual and
Counterfactual Queries* (`arXiv:2602.09748v2`), verified under standard Lean axioms:

1. **Factual uncertainty cone and classification regions**: `factualUncertaintySet`,
   `factualNoRegion`, `factualYesRegion`, convexity, soundness, convex-hull inclusions, exact
   Farkas dual polyhedral characterizations (`factualNoRegion_eq`, `factualYesRegion_eq`), and a
   planar witness where `factualNoRegion` strictly extends beyond `convexHull ℝ (xData '' I₀)`.
2. **Counterfactual uncertainty cone and classification regions**: `cfUncertaintySet`,
   `cfNoRegion`, `cfYesRegion`, ball and boundary-hyperplane soundness for optimal
   counterfactuals, and monotonicity with respect to factual regions.
3. **Homogenized conic duality for counterfactual regions**: closed-perspective conic sets
   `cfConicNoSet` and `cfConicYesSet`, weak duality, exact bipolar characterization
   `cfNoRegion = closure cfConicNoSet` and `cfYesRegion = closure cfConicYesSet` via Hahn–Banach
   separation, and closure-free equality when the homogenized cone slice is closed.
4. **Planar counterexamples for printed sign and Euclidean non-closedness**: genuine-carrier
   counterexamples (`counterexample_thm_region_CF_printed_sign` and
   `counterexample_thm_region_CF_unclosed_l2`) on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2602_09748.factualUncertaintySet`,
  `Papers.arxiv_2602_09748.factualNoRegion`,
  `Papers.arxiv_2602_09748.factualYesRegion`,
  `Papers.arxiv_2602_09748.convexHull_subset_factualNoRegion`,
  `Papers.arxiv_2602_09748.convexHull_subset_factualYesRegion`,
  `Papers.arxiv_2602_09748.factualNoRegion_eq`,
  `Papers.arxiv_2602_09748.factualYesRegion_eq`,
  `Papers.arxiv_2602_09748.convexHull_ssubset_factualNoRegion_fin2`.
* `Papers.arxiv_2602_09748.cfUncertaintySet`,
  `Papers.arxiv_2602_09748.mem_cfUncertaintySet_of_isOptimalCF`,
  `Papers.arxiv_2602_09748.cfNoRegion`,
  `Papers.arxiv_2602_09748.cfYesRegion`,
  `Papers.arxiv_2602_09748.cfConicNoSet`,
  `Papers.arxiv_2602_09748.cfConicYesSet`,
  `Papers.arxiv_2602_09748.cfConicNoSet_subset_cfNoRegion`,
  `Papers.arxiv_2602_09748.cfConicYesSet_subset_cfYesRegion`,
  `Papers.arxiv_2602_09748.cfNoRegion_eq_closure_cfConicNoSet`,
  `Papers.arxiv_2602_09748.cfYesRegion_eq_closure_cfConicYesSet`,
  `Papers.arxiv_2602_09748.cfNoRegion_eq_cfConicNoSet_of_isClosed`,
  `Papers.arxiv_2602_09748.cfYesRegion_eq_cfConicYesSet_of_isClosed`.
* `Papers.arxiv_2602_09748.counterexample_thm_region_CF_printed_sign`,
  `Papers.arxiv_2602_09748.counterexample_thm_region_CF_unclosed_l2`.

## Source correspondence

Anchored to `preprint_version.tex` (`arXiv:2602.09748v2`):
Section 3 (`preprint_version.tex:189-242`), `\label{eq:Uncertainty_ab_F}`
(`preprint_version.tex:193-195`), `\label{eq:no-rgn-opt}` and `\label{eq:yes-rgn-opt}`
(`preprint_version.tex:203-214`), Theorem 2 (`\label{thm:rgn_factuals}`,
`preprint_version.tex:217-233`, proof `preprint_version.tex:746-768`), Section 4.1
(`preprint_version.tex:250-318`), `\label{eq:CF_J0_0}`–`\label{eq:CF_J1_1}`
(`preprint_version.tex:252-276`), and Theorem 3 (`\label{thm:region-CF}`,
`preprint_version.tex:281-316`, proof `preprint_version.tex:772-811`).

## Formalization Notes

In Theorem 3 (`\label{thm:region-CF}`, `preprint_version.tex:287-313`), the displayed conic sets
write `- \sum_{j \in J} y_b` in lines 288 and 304 (whereas the derivation in line 802 has
`+ \sum_{j \in J} y_b^{(j)}`), divide by `u_j` while allowing `u_j = 0`, and omit topological
closure when the second-order/norm perspective cone has non-closed linear image (such as under
the Euclidean `ℓ₂` norm when the primal ball is tangent to the separating hyperplane without
strict feasibility). Both printed-sign and `ℓ₂` non-closedness phenomena are witnessed on
`EuclideanSpace ℝ (Fin 2)` in `counterexample_thm_region_CF_printed_sign` and
`counterexample_thm_region_CF_unclosed_l2`, and repaired via `cfConicNoSet`, `cfConicYesSet`,
`cfNoRegion_eq_closure_cfConicNoSet`, and `cfYesRegion_eq_closure_cfConicYesSet`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2602_09748

variable {p : ℕ} {I : Type*}

/-! ### 1. Factual Uncertainty Set and Classification Regions -/

/-- Uncertainty polyhedral cone of hyperplane parameters `(a, b)` consistent with negative labels
on `I₀` and positive labels on `I₁`. -/
def factualUncertaintySet (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p) × ℝ) :=
  {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
    (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2)}

/-- Definitional expansion of `factualUncertaintySet`. -/
theorem factualUncertaintySet_def (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    factualUncertaintySet xData I₀ I₁ =
      {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2)} := by rfl

/-- Membership characterization for `factualUncertaintySet`. -/
@[simp, grind =]
theorem mem_factualUncertaintySet_iff {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    ab ∈ factualUncertaintySet xData I₀ I₁ ↔
      (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) := by rfl

/-- The origin `(0, 0)` belongs to `factualUncertaintySet xData I₀ I₁`. -/
theorem zero_mem_factualUncertaintySet (xData : I → EuclideanSpace ℝ (Fin p))
    (I₀ I₁ : Finset I) : (0, 0) ∈ factualUncertaintySet xData I₀ I₁ := by
  simp

/-- Any true classifier `(a, b)` outputting `-1` on `I₀` and `1` on `I₁` lies in
`factualUncertaintySet xData I₀ I₁`. -/
theorem mem_factualUncertaintySet_of_factualQuery {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (h₀ : ∀ i ∈ I₀, factualQuery a b (xData i) = -1)
    (h₁ : ∀ i ∈ I₁, factualQuery a b (xData i) = 1) :
    (a, b) ∈ factualUncertaintySet xData I₀ I₁ := by
  rw [mem_factualUncertaintySet_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hlt := linearClassifier_eq_neg_one_iff.mp ((factualQuery_apply a b (xData i)).symm.trans
      (h₀ i hi))
    linarith
  · have hle := linearClassifier_eq_one_iff.mp ((factualQuery_apply a b (xData i)).symm.trans
      (h₁ i hi))
    linarith

/-- `factualUncertaintySet xData I₀ I₁` is convex. -/
theorem convex_factualUncertaintySet (xData : I → EuclideanSpace ℝ (Fin p))
    (I₀ I₁ : Finset I) : Convex ℝ (factualUncertaintySet xData I₀ I₁) := by
  intro ab₁ hab₁ ab₂ hab₂ c₁ c₂ hc₁ hc₂ _
  rw [mem_factualUncertaintySet_iff] at hab₁ hab₂ ⊢
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · change ⟪c₁ • ab₁.1 + c₂ • ab₂.1, xData i⟫_ℝ - (c₁ * ab₁.2 + c₂ * ab₂.2) ≤ 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hab₁.1 i hi, hab₂.1 i hi]
  · change 0 ≤ ⟪c₁ • ab₁.1 + c₂ • ab₂.1, xData i⟫_ℝ - (c₁ * ab₁.2 + c₂ * ab₂.2)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hab₁.2 i hi, hab₂.2 i hi]

/-- Negating `(a, b)` swaps `I₀` and `I₁` in `factualUncertaintySet`. -/
theorem neg_mem_factualUncertaintySet_iff {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    -ab ∈ factualUncertaintySet xData I₀ I₁ ↔ ab ∈ factualUncertaintySet xData I₁ I₀ := by
  rw [mem_factualUncertaintySet_iff, mem_factualUncertaintySet_iff]
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun ⟨h₁, h₀⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have h := h₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2 at h; rw [inner_neg_left] at h
    linarith
  · have h := h₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0 at h; rw [inner_neg_left] at h
    linarith
  · have h := h₀ i hi; change ⟪-ab.1, xData i⟫_ℝ - -ab.2 ≤ 0; rw [inner_neg_left]; linarith
  · have h := h₁ i hi; change 0 ≤ ⟪-ab.1, xData i⟫_ℝ - -ab.2; rw [inner_neg_left]; linarith

/-- Guaranteed `'No'` region consisting of all points `x` satisfying `⟪a, x⟫_ℝ - b ≤ 0` across
every `(a, b) ∈ factualUncertaintySet xData I₀ I₁`. -/
def factualNoRegion (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ factualUncertaintySet xData I₀ I₁, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0}

/-- Definitional expansion of `factualNoRegion`. -/
theorem factualNoRegion_def (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    factualNoRegion xData I₀ I₁ =
      {x | ∀ ab ∈ factualUncertaintySet xData I₀ I₁, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by rfl

/-- Membership characterization for `factualNoRegion`. -/
@[simp, grind =]
theorem mem_factualNoRegion_iff {xData : I → EuclideanSpace ℝ (Fin p)} {I₀ I₁ : Finset I}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ factualNoRegion xData I₀ I₁ ↔
      ∀ ab ∈ factualUncertaintySet xData I₀ I₁, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0 := by rfl

/-- Guaranteed `'Yes'` region consisting of all points `x` satisfying `0 ≤ ⟪a, x⟫_ℝ - b` across
every `(a, b) ∈ factualUncertaintySet xData I₀ I₁`. -/
def factualYesRegion (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ factualUncertaintySet xData I₀ I₁, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2}

/-- Definitional expansion of `factualYesRegion`. -/
theorem factualYesRegion_def (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    factualYesRegion xData I₀ I₁ =
      {x | ∀ ab ∈ factualUncertaintySet xData I₀ I₁, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2} := by rfl

/-- Membership characterization for `factualYesRegion`. -/
@[simp, grind =]
theorem mem_factualYesRegion_iff {xData : I → EuclideanSpace ℝ (Fin p)} {I₀ I₁ : Finset I}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ factualYesRegion xData I₀ I₁ ↔
      ∀ ab ∈ factualUncertaintySet xData I₀ I₁, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2 := by rfl

/-- Label-swapping duality `factualYesRegion xData I₀ I₁ = factualNoRegion xData I₁ I₀`. -/
theorem factualYesRegion_eq_factualNoRegion_swap (xData : I → EuclideanSpace ℝ (Fin p))
    (I₀ I₁ : Finset I) :
    factualYesRegion xData I₀ I₁ = factualNoRegion xData I₁ I₀ := by
  ext x
  rw [mem_factualYesRegion_iff, mem_factualNoRegion_iff]
  constructor
  · intro hx ab hab
    have h := hx (-ab) (neg_mem_factualUncertaintySet_iff.mpr hab)
    change 0 ≤ ⟪-ab.1, x⟫_ℝ - -ab.2 at h; rw [inner_neg_left] at h; linarith
  · intro hx ab hab
    have h := hx (-ab) (neg_mem_factualUncertaintySet_iff.mp (by simpa using hab))
    change ⟪-ab.1, x⟫_ℝ - -ab.2 ≤ 0 at h; rw [inner_neg_left] at h; linarith

/-- `factualNoRegion xData I₀ I₁` is convex. -/
theorem convex_factualNoRegion (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    Convex ℝ (factualNoRegion xData I₀ I₁) := by
  intro x₁ hx₁ x₂ hx₂ c₁ c₂ hc₁ hc₂ hsum ab hab
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h₁ := hx₁ ab hab
  have h₂ := hx₂ ab hab
  have hb : ab.2 = (c₁ + c₂) * ab.2 := by rw [hsum, one_mul]
  rw [hb]; nlinarith

/-- `factualYesRegion xData I₀ I₁` is convex. -/
theorem convex_factualYesRegion (xData : I → EuclideanSpace ℝ (Fin p)) (I₀ I₁ : Finset I) :
    Convex ℝ (factualYesRegion xData I₀ I₁) := by
  rw [factualYesRegion_eq_factualNoRegion_swap]
  exact convex_factualNoRegion xData I₁ I₀

/-- Soundness of `factualNoRegion`: every `(a, b) ∈ factualUncertaintySet xData I₀ I₁` assigns
nonpositive margin `⟪a, x⟫_ℝ - b ≤ 0` to every `x ∈ factualNoRegion xData I₀ I₁`. -/
theorem margin_nonpos_of_mem_factualNoRegion {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ factualUncertaintySet xData I₀ I₁) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ factualNoRegion xData I₀ I₁) : ⟪a, x⟫_ℝ - b ≤ 0 :=
  hx (a, b) hab

/-- Soundness of `factualYesRegion`: every `(a, b) ∈ factualUncertaintySet xData I₀ I₁` assigns
nonnegative margin `0 ≤ ⟪a, x⟫_ℝ - b` to every `x ∈ factualYesRegion xData I₀ I₁`. -/
theorem margin_nonneg_of_mem_factualYesRegion {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ factualUncertaintySet xData I₀ I₁) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ factualYesRegion xData I₀ I₁) : 0 ≤ ⟪a, x⟫_ℝ - b :=
  hx (a, b) hab

/-- Every `x ∈ factualYesRegion xData I₀ I₁` is classified as `1` by every
`(a, b) ∈ factualUncertaintySet xData I₀ I₁`. -/
theorem factualQuery_eq_one_of_mem_factualYesRegion {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ factualUncertaintySet xData I₀ I₁) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ factualYesRegion xData I₀ I₁) : factualQuery a b x = 1 := by
  rw [factualQuery_apply, linearClassifier_eq_one_iff]
  linarith [margin_nonneg_of_mem_factualYesRegion hab hx]

/-- Every `x ∈ factualNoRegion xData I₀ I₁` not lying on the boundary `⟪a, x⟫_ℝ = b` is
classified as `-1` by `(a, b) ∈ factualUncertaintySet xData I₀ I₁`. -/
theorem factualQuery_eq_neg_one_of_mem_factualNoRegion {xData : I → EuclideanSpace ℝ (Fin p)}
    {I₀ I₁ : Finset I} {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (hab : (a, b) ∈ factualUncertaintySet xData I₀ I₁) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ factualNoRegion xData I₀ I₁) (hbdy : ⟪a, x⟫_ℝ ≠ b) :
    factualQuery a b x = -1 := by
  rw [factualQuery_apply, linearClassifier_eq_neg_one_iff]
  have hle : ⟪a, x⟫_ℝ ≤ b := sub_nonpos.mp (margin_nonpos_of_mem_factualNoRegion hab hx)
  exact lt_of_le_of_ne hle hbdy

/-- The convex hull of the negatively labeled points `xData '' I₀` lies inside
`factualNoRegion xData I₀ I₁`. -/
theorem convexHull_subset_factualNoRegion (xData : I → EuclideanSpace ℝ (Fin p))
    (I₀ I₁ : Finset I) :
    convexHull ℝ (xData '' (I₀ : Set I)) ⊆ factualNoRegion xData I₀ I₁ := by
  refine convexHull_min ?_ (convex_factualNoRegion xData I₀ I₁)
  rintro _ ⟨i, hi, rfl⟩ ab hab
  exact hab.1 i hi

/-- The convex hull of the positively labeled points `xData '' I₁` lies inside
`factualYesRegion xData I₀ I₁`. -/
theorem convexHull_subset_factualYesRegion (xData : I → EuclideanSpace ℝ (Fin p))
    (I₀ I₁ : Finset I) :
    convexHull ℝ (xData '' (I₁ : Set I)) ⊆ factualYesRegion xData I₀ I₁ := by
  refine convexHull_min ?_ (convex_factualYesRegion xData I₀ I₁)
  rintro _ ⟨i, hi, rfl⟩ ab hab
  exact hab.2 i hi

/-! ### 2. Farkas Dual Characterization of Factual Regions -/

/-- Dual polyhedral characterization of `factualNoRegion` when `I₀` and `I₁` partition `I`. -/
theorem factualNoRegion_eq [Fintype I] [DecidableEq I]
    (xData : I → EuclideanSpace ℝ (Fin p)) {I₀ I₁ : Finset I}
    (hDisj : Disjoint I₀ I₁) (hUnion : I₀ ∪ I₁ = Finset.univ) :
    factualNoRegion xData I₀ I₁ =
      {x | ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
        ∑ i ∈ I₀, u i - ∑ i ∈ I₁, u i = 1 ∧
        ∑ i ∈ I₀, u i • xData i - ∑ i ∈ I₁, u i • xData i = x} := by
  ext x
  let s : I → ℝ := fun i ↦ if i ∈ I₀ then 1 else -1
  have hs₀ : ∀ i ∈ I₀, s i = 1 := fun i hi ↦ by simp [s, hi]
  have hs₁ : ∀ i ∈ I₁, s i = -1 := fun i hi ↦ by simp [s, Finset.disjoint_right.mp hDisj hi]
  let A : Matrix I (Fin p ⊕ Unit) ℝ := Matrix.of fun i col ↦
    Sum.elim (fun k ↦ s i * (xData i).ofLp k) (fun _ ↦ -s i) col
  let c : Fin p ⊕ Unit → ℝ := Sum.elim x.ofLp (fun _ ↦ -1)
  have hmulVec : ∀ ab : EuclideanSpace ℝ (Fin p) × ℝ, ∀ i : I,
      (A *ᵥ Sum.elim ab.1.ofLp (fun _ ↦ ab.2)) i = s i * (⟪ab.1, xData i⟫_ℝ - ab.2) := by
    intro ab i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, A, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [PiLp.inner_apply]
    have hsum : ∑ k : Fin p, s i * (xData i).ofLp k * ab.1.ofLp k =
        s i * ∑ k : Fin p, ⟪ab.1.ofLp k, (xData i).ofLp k⟫_ℝ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.inner_apply]; ring
    rw [hsum]; ring
  have hdot : ∀ ab : EuclideanSpace ℝ (Fin p) × ℝ,
      c ⬝ᵥ Sum.elim ab.1.ofLp (fun _ ↦ ab.2) = ⟪ab.1, x⟫_ℝ - ab.2 := by
    intro ab
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, c,
      Sum.elim_inl, Sum.elim_inr]
    rw [PiLp.inner_apply]
    have hsum : ∑ k : Fin p, x.ofLp k * ab.1.ofLp k =
        ∑ k : Fin p, ⟪ab.1.ofLp k, x.ofLp k⟫_ℝ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Real.inner_apply]; ring
    rw [hsum]; ring
  have hPrimal : x ∈ factualNoRegion xData I₀ I₁ ↔
      ∀ v : Fin p ⊕ Unit → ℝ, A *ᵥ v ≤ 0 → c ⬝ᵥ v ≤ 0 := by
    rw [mem_factualNoRegion_iff]
    constructor
    · intro hx v hv
      let ab : EuclideanSpace ℝ (Fin p) × ℝ :=
        (WithLp.toLp 2 (fun k ↦ v (Sum.inl k)), v (Sum.inr ()))
      have hv_eq : v = Sum.elim ab.1.ofLp (fun _ ↦ ab.2) := by
        ext col; rcases col with k | ⟨⟩ <;> rfl
      rw [hv_eq, hdot]
      refine hx ab ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hvi : (A *ᵥ v) i ≤ 0 := hv i
        rw [hv_eq, hmulVec, hs₀ i hi, one_mul] at hvi; exact hvi
      · have hvi : (A *ᵥ v) i ≤ 0 := hv i
        rw [hv_eq, hmulVec, hs₁ i hi] at hvi; linarith
    · intro hv ab hab
      rw [← hdot]
      refine hv _ fun i ↦ ?_
      change (A *ᵥ Sum.elim ab.1.ofLp (fun _ ↦ ab.2)) i ≤ 0
      rw [hmulVec]
      rcases Finset.mem_union.mp (hUnion ▸ Finset.mem_univ i) with hi | hi
      · rw [hs₀ i hi, one_mul]; exact hab.1 i hi
      · rw [hs₁ i hi]; linarith [hab.2 i hi]
  rw [hPrimal, ← Matrix.farkas_homogeneous]
  change (∃ u : I → ℝ, 0 ≤ u ∧ Aᵀ *ᵥ u = c) ↔ _
  constructor
  · rintro ⟨u, hu, hAu⟩
    refine ⟨u, fun i ↦ hu i, ?_, ?_⟩
    · have hunit := congr_fun hAu (Sum.inr ())
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, A, Matrix.of_apply, c,
        Sum.elim_inr] at hunit
      rw [← hUnion, Finset.sum_union hDisj] at hunit
      have h0 : ∑ i ∈ I₀, -s i * u i = -∑ i ∈ I₀, u i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hs₀ i hi]; ring
      have h1 : ∑ i ∈ I₁, -s i * u i = ∑ i ∈ I₁, u i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hs₁ i hi]; ring
      rw [h0, h1] at hunit; linarith
    · apply WithLp.ofLp_injective 2; ext k
      have hk := congr_fun hAu (Sum.inl k)
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, A, Matrix.of_apply, c,
        Sum.elim_inl] at hk
      rw [← hUnion, Finset.sum_union hDisj] at hk
      have h0 : ∑ i ∈ I₀, s i * (xData i).ofLp k * u i = ∑ i ∈ I₀, u i * (xData i).ofLp k :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hs₀ i hi]; ring
      have h1 : ∑ i ∈ I₁, s i * (xData i).ofLp k * u i = -∑ i ∈ I₁, u i * (xData i).ofLp k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hs₁ i hi]; ring
      rw [h0, h1] at hk
      simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  · rintro ⟨u, hu, hsum1, hsumx⟩
    refine ⟨u, hu, ?_⟩
    ext col; rcases col with k | ⟨⟩
    · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, A, Matrix.of_apply, c,
        Sum.elim_inl]
      rw [← hUnion, Finset.sum_union hDisj]
      have h0 : ∑ i ∈ I₀, s i * (xData i).ofLp k * u i = ∑ i ∈ I₀, u i * (xData i).ofLp k :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hs₀ i hi]; ring
      have h1 : ∑ i ∈ I₁, s i * (xData i).ofLp k * u i = -∑ i ∈ I₁, u i * (xData i).ofLp k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hs₁ i hi]; ring
      have hx_k := congr_fun (congr_arg WithLp.ofLp hsumx) k
      simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx_k
      rw [h0, h1]; linarith
    · simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, A, Matrix.of_apply, c,
        Sum.elim_inr]
      rw [← hUnion, Finset.sum_union hDisj]
      have h0 : ∑ i ∈ I₀, -s i * u i = -∑ i ∈ I₀, u i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hs₀ i hi]; ring
      have h1 : ∑ i ∈ I₁, -s i * u i = ∑ i ∈ I₁, u i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hs₁ i hi]; ring
      rw [h0, h1]; linarith

/-- Dual polyhedral characterization of `factualYesRegion` when `I₀` and `I₁` partition `I`. -/
theorem factualYesRegion_eq [Fintype I] [DecidableEq I]
    (xData : I → EuclideanSpace ℝ (Fin p)) {I₀ I₁ : Finset I}
    (hDisj : Disjoint I₀ I₁) (hUnion : I₀ ∪ I₁ = Finset.univ) :
    factualYesRegion xData I₀ I₁ =
      {x | ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
        ∑ i ∈ I₁, u i - ∑ i ∈ I₀, u i = 1 ∧
        ∑ i ∈ I₁, u i • xData i - ∑ i ∈ I₀, u i • xData i = x} := by
  rw [factualYesRegion_eq_factualNoRegion_swap]
  exact factualNoRegion_eq xData hDisj.symm (Finset.union_comm I₁ I₀ ▸ hUnion)

/-- Concrete planar witness showing that when both `I₀` and `I₁` are nonempty, `factualNoRegion`
strictly contains `convexHull ℝ (xData '' I₀)`. -/
theorem convexHull_ssubset_factualNoRegion_fin2 :
    let xData : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then !₂[(0 : ℝ), 0] else !₂[(1 : ℝ), 0]
    let I₀ : Finset (Fin 2) := {0}
    let I₁ : Finset (Fin 2) := {1}
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : ℝ := 1 / 2
    (∀ i ∈ I₀, factualQuery a b (xData i) = -1) ∧
      (∀ i ∈ I₁, factualQuery a b (xData i) = 1) ∧
      convexHull ℝ (xData '' (I₀ : Set (Fin 2))) ⊂ factualNoRegion xData I₀ I₁ := by
  dsimp only
  let xData : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then !₂[(0 : ℝ), 0] else !₂[(1 : ℝ), 0]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi, factualQuery_apply, linearClassifier_eq_neg_one_iff]
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [xData]
  · intro i hi
    rw [Finset.mem_singleton.mp hi, factualQuery_apply, linearClassifier_eq_one_iff]
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [xData]
  · refine ssubset_iff_subset_not_subset.mpr
      ⟨convexHull_subset_factualNoRegion xData {0} {1}, fun hsub ↦ ?_⟩
    have hx_mem : !₂[(-1 : ℝ), 0] ∈ factualNoRegion xData {0} {1} := by
      intro ab hab
      have h0 : ⟪ab.1, !₂[(0 : ℝ), 0]⟫_ℝ - ab.2 ≤ 0 := hab.1 0 (Finset.mem_singleton_self 0)
      have h1 : 0 ≤ ⟪ab.1, !₂[(1 : ℝ), 0]⟫_ℝ - ab.2 := hab.2 1 (Finset.mem_singleton_self 1)
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0 h1 ⊢
      simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
      linarith
    have himg : xData '' (({0} : Finset (Fin 2)) : Set (Fin 2)) = {!₂[(0 : ℝ), 0]} := by
      simp [xData]
    have hhull : !₂[(-1 : ℝ), 0] ∈ convexHull ℝ {!₂[(0 : ℝ), 0]} := himg ▸ hsub hx_mem
    rw [convexHull_singleton, Set.mem_singleton_iff] at hhull
    have hval := congr_fun (congr_arg WithLp.ofLp hhull) 0
    norm_num at hval

/-! ### 3. Counterfactual Uncertainty Set and Soundness -/

/-- Uncertainty set of hyperplane parameters `(a, b)` consistent with factual labels on `I₀`, `I₁`
and minimal-edit counterfactuals `xCF j` on `J₀`, `J₁` under `N₁`. -/
def cfUncertaintySet [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p) × ℝ) :=
  {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
    (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
    (∀ j ∈ J₀, ∀ z, N₁ (z - xData j) ≤ N₁ (xData j - xCF j) → ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
    (∀ j ∈ J₁, ∀ z, N₁ (z - xData j) ≤ N₁ (xData j - xCF j) → 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
    (∀ j ∈ J₀ ∪ J₁, ⟪ab.1, xCF j⟫_ℝ - ab.2 = 0)}

/-- Definitional expansion of `cfUncertaintySet`. -/
theorem cfUncertaintySet_def [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁ =
      {ab | (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, ∀ z, N₁ (z - xData j) ≤ N₁ (xData j - xCF j) → ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ j ∈ J₁, ∀ z, N₁ (z - xData j) ≤ N₁ (xData j - xCF j) → 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀ ∪ J₁, ⟪ab.1, xCF j⟫_ℝ - ab.2 = 0)} := by rfl

/-- Membership characterization for `cfUncertaintySet`. -/
@[simp, grind =]
theorem mem_cfUncertaintySet_iff [DecidableEq I] {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁ ↔
      (∀ i ∈ I₀, ⟪ab.1, xData i⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ i ∈ I₁, 0 ≤ ⟪ab.1, xData i⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀, ∀ z, N₁ (z - xData j) ≤ N₁ (xData j - xCF j) → ⟪ab.1, z⟫_ℝ - ab.2 ≤ 0) ∧
        (∀ j ∈ J₁, ∀ z, N₁ (z - xData j) ≤ N₁ (xData j - xCF j) → 0 ≤ ⟪ab.1, z⟫_ℝ - ab.2) ∧
        (∀ j ∈ J₀ ∪ J₁, ⟪ab.1, xCF j⟫_ℝ - ab.2 = 0) := by rfl

/-- Ball soundness for a negatively classified factual point `xF`: if `factualQuery a b xF = -1`
and `IsOptimalCF a b N₁ xF xCF`, every `z` with `N₁ (z - xF) ≤ N₁ (xF - xCF)` satisfies
`⟪a, z⟫_ℝ - b ≤ 0`. -/
theorem margin_nonpos_of_isOptimalCF_of_neg_one {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF xCF z : EuclideanSpace ℝ (Fin p)} (hq : factualQuery a b xF = -1)
    (hCF : IsOptimalCF a b N₁ xF xCF) (hz : N₁ (z - xF) ≤ N₁ (xF - xCF)) :
    ⟪a, z⟫_ℝ - b ≤ 0 := by
  have hxF : ⟪a, xF⟫_ℝ < b :=
    linearClassifier_eq_neg_one_iff.mp ((factualQuery_apply a b xF).symm.trans hq)
  by_contra hpos
  have hbz : b < ⟪a, z⟫_ℝ := by linarith
  let t : ℝ := (b - ⟪a, xF⟫_ℝ) / (⟪a, z⟫_ℝ - ⟪a, xF⟫_ℝ)
  have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
  have ht_lt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let w : EuclideanSpace ℝ (Fin p) := xF + t • (z - xF)
  have hw_mem : w ∈ oppositeClosedRegion a b xF := by
    rw [mem_oppositeClosedRegion_iff]
    have hinner : ⟪a, w⟫_ℝ = b := by
      dsimp only [w, t]
      rw [inner_add_right, real_inner_smul_right, inner_sub_right,
        div_mul_cancel₀ _ (by linarith : ⟪a, z⟫_ℝ - ⟪a, xF⟫_ℝ ≠ 0)]
      ring
    rw [hinner, sub_self, mul_zero]
  have hmin : N₁ (xCF - xF) ≤ t * N₁ (z - xF) := by
    have hle := hCF.le hw_mem
    have hw_sub : w - xF = t • (z - xF) := add_sub_cancel_left xF _
    rw [hw_sub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos] at hle
    exact hle
  have hrev : N₁ (xF - xCF) = N₁ (xCF - xF) := by rw [← neg_sub, map_neg_eq_map]
  have h0 : N₁ (xCF - xF) = 0 := by
    have hnn : 0 ≤ N₁ (xCF - xF) := apply_nonneg N₁ _
    nlinarith [hz, hrev, mul_le_mul_of_nonneg_left (hz.trans_eq hrev) ht_pos.le]
  have heq : xCF = xF := sub_eq_zero.mp (hN₁.eq_zero_iff.mp h0)
  have hxb : ⟪a, xF⟫_ℝ = b := (hCF.eq_self_iff hN₁).mp heq
  linarith

/-- Ball soundness for a positively classified factual point `xF`: if `factualQuery a b xF = 1`
and `IsOptimalCF a b N₁ xF xCF`, every `z` with `N₁ (z - xF) ≤ N₁ (xF - xCF)` satisfies
`0 ≤ ⟪a, z⟫_ℝ - b`. -/
theorem margin_nonneg_of_isOptimalCF_of_one {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF xCF z : EuclideanSpace ℝ (Fin p)} (hq : factualQuery a b xF = 1)
    (hCF : IsOptimalCF a b N₁ xF xCF) (hz : N₁ (z - xF) ≤ N₁ (xF - xCF)) :
    0 ≤ ⟪a, z⟫_ℝ - b := by
  have hxF : b ≤ ⟪a, xF⟫_ℝ :=
    linearClassifier_eq_one_iff.mp ((factualQuery_apply a b xF).symm.trans hq)
  by_contra hneg
  have hzb : ⟪a, z⟫_ℝ < b := by linarith
  rcases eq_or_lt_of_le hxF with hb_eq | hb_lt
  · have heq : xCF = xF := (hCF.eq_self_iff hN₁).mpr hb_eq.symm
    rw [heq, sub_self, map_zero] at hz
    have hz_eq : z = xF :=
      sub_eq_zero.mp (hN₁.eq_zero_iff.mp (le_antisymm hz (apply_nonneg N₁ _)))
    rw [hz_eq, hb_eq] at hzb
    exact lt_irrefl _ hzb
  · let t : ℝ := (⟪a, xF⟫_ℝ - b) / (⟪a, xF⟫_ℝ - ⟪a, z⟫_ℝ)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_lt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let w : EuclideanSpace ℝ (Fin p) := xF + t • (z - xF)
    have hw_mem : w ∈ oppositeClosedRegion a b xF := by
      rw [mem_oppositeClosedRegion_iff]
      have hinner : ⟪a, w⟫_ℝ = b := by
        dsimp only [w, t]
        rw [inner_add_right, real_inner_smul_right, inner_sub_right]
        field_simp [show ⟪a, xF⟫_ℝ - ⟪a, z⟫_ℝ ≠ 0 by linarith]
        ring
      rw [hinner, sub_self, mul_zero]
    have hmin : N₁ (xCF - xF) ≤ t * N₁ (z - xF) := by
      have hle := hCF.le hw_mem
      have hw_sub : w - xF = t • (z - xF) := add_sub_cancel_left xF _
      rw [hw_sub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos] at hle
      exact hle
    have hrev : N₁ (xF - xCF) = N₁ (xCF - xF) := by rw [← neg_sub, map_neg_eq_map]
    have h0 : N₁ (xCF - xF) = 0 := by
      have hnn : 0 ≤ N₁ (xCF - xF) := apply_nonneg N₁ _
      nlinarith [hz, hrev, mul_le_mul_of_nonneg_left (hz.trans_eq hrev) ht_pos.le]
    have heq : xCF = xF := sub_eq_zero.mp (hN₁.eq_zero_iff.mp h0)
    have hxb : ⟪a, xF⟫_ℝ = b := (hCF.eq_self_iff hN₁).mp heq
    linarith

/-- Every optimal counterfactual `xCF` under a norm `N₁` lies on the decision boundary
`⟪a, xCF⟫_ℝ - b = 0`. -/
theorem IsOptimalCF.margin_eq_zero {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {xF xCF : EuclideanSpace ℝ (Fin p)} (hCF : IsOptimalCF a b N₁ xF xCF) :
    ⟪a, xCF⟫_ℝ - b = 0 := by
  have hrev : N₁ (xCF - xF) ≤ N₁ (xF - xCF) := by rw [← neg_sub, map_neg_eq_map]
  rcases linearClassifier_eq_one_or_neg_one a b xF with hxF | hxF
  · have hq : factualQuery a b xF = 1 := (factualQuery_apply a b xF).trans hxF
    have hge := margin_nonneg_of_isOptimalCF_of_one hN₁ hq hCF hrev
    have hle := (mem_oppositeClosedRegion_of_one hq).mp hCF.mem_oppositeClosedRegion
    linarith
  · have hq : factualQuery a b xF = -1 := (factualQuery_apply a b xF).trans hxF
    have hle := margin_nonpos_of_isOptimalCF_of_neg_one hN₁ hq hCF hrev
    have hge := (mem_oppositeClosedRegion_of_neg_one hq).mp hCF.mem_oppositeClosedRegion
    linarith

/-- Soundness of `cfUncertaintySet`: any classifier `(a, b)` consistent with factual queries on
`I₀`, `I₁` and optimal counterfactuals on `J₀ ⊆ I₀`, `J₁ ⊆ I₁` belongs to
`cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁`. -/
theorem mem_cfUncertaintySet_of_isOptimalCF [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁)
    {a : EuclideanSpace ℝ (Fin p)} {b : ℝ}
    (h₀ : ∀ i ∈ I₀, factualQuery a b (xData i) = -1)
    (h₁ : ∀ i ∈ I₁, factualQuery a b (xData i) = 1)
    (hCF : ∀ j ∈ J₀ ∪ J₁, IsOptimalCF a b N₁ (xData j) (xCF j)) :
    (a, b) ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁ := by
  have hfact := mem_factualUncertaintySet_of_factualQuery h₀ h₁
  rw [mem_cfUncertaintySet_iff]
  refine ⟨hfact.1, hfact.2, fun j hj z hz ↦ ?_, fun j hj z hz ↦ ?_, fun j hj ↦ ?_⟩
  · exact margin_nonpos_of_isOptimalCF_of_neg_one hN₁ (h₀ j (hJ₀ hj))
      (hCF j (Finset.mem_union_left J₁ hj)) hz
  · exact margin_nonneg_of_isOptimalCF_of_one hN₁ (h₁ j (hJ₁ hj))
      (hCF j (Finset.mem_union_right J₀ hj)) hz
  · exact (hCF j hj).margin_eq_zero hN₁

/-- `cfUncertaintySet` refines `factualUncertaintySet`. -/
theorem cfUncertaintySet_subset_factualUncertaintySet [DecidableEq I]
    (xData xCF : I → EuclideanSpace ℝ (Fin p)) (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (I₀ I₁ J₀ J₁ : Finset I) :
    cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁ ⊆ factualUncertaintySet xData I₀ I₁ :=
  fun _ hab ↦ ⟨hab.1, hab.2.1⟩

/-- Guaranteed `'No'` region under factual and counterfactual observations. -/
def cfNoRegion [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0}

/-- Definitional expansion of `cfNoRegion`. -/
theorem cfNoRegion_def [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ =
      {x | ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by rfl

/-- Membership characterization for `cfNoRegion`. -/
@[simp, grind =]
theorem mem_cfNoRegion_iff [DecidableEq I] {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ ↔
      ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0 := by rfl

/-- Guaranteed `'Yes'` region under factual and counterfactual observations. -/
def cfYesRegion [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2}

/-- Definitional expansion of `cfYesRegion`. -/
theorem cfYesRegion_def [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ =
      {x | ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2} := by rfl

/-- Membership characterization for `cfYesRegion`. -/
@[simp, grind =]
theorem mem_cfYesRegion_iff [DecidableEq I] {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ ↔
      ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2 := by rfl

/-- Adding counterfactual observations enlarges the guaranteed `'No'` region. -/
theorem factualNoRegion_subset_cfNoRegion [DecidableEq I]
    (xData xCF : I → EuclideanSpace ℝ (Fin p)) (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (I₀ I₁ J₀ J₁ : Finset I) :
    factualNoRegion xData I₀ I₁ ⊆ cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ :=
  fun _ hx ab hab ↦ hx ab (cfUncertaintySet_subset_factualUncertaintySet _ _ _ _ _ _ _ hab)

/-- Adding counterfactual observations enlarges the guaranteed `'Yes'` region. -/
theorem factualYesRegion_subset_cfYesRegion [DecidableEq I]
    (xData xCF : I → EuclideanSpace ℝ (Fin p)) (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (I₀ I₁ J₀ J₁ : Finset I) :
    factualYesRegion xData I₀ I₁ ⊆ cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ :=
  fun _ hx ab hab ↦ hx ab (cfUncertaintySet_subset_factualUncertaintySet _ _ _ _ _ _ _ hab)

/-- `cfNoRegion` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_cfNoRegion [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    IsClosed (cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁) := by
  have heq : cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ =
      ⋂ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁,
        {x : EuclideanSpace ℝ (Fin p) | ⟪ab.1, x⟫_ℝ - ab.2 ≤ 0} := by
    ext x; simp [mem_cfNoRegion_iff]
  rw [heq]
  exact isClosed_biInter fun ab _ ↦ isClosed_le
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).sub continuous_const)
    continuous_const

/-- `cfYesRegion` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_cfYesRegion [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    IsClosed (cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁) := by
  have heq : cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ =
      ⋂ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁,
        {x : EuclideanSpace ℝ (Fin p) | 0 ≤ ⟪ab.1, x⟫_ℝ - ab.2} := by
    ext x; simp [mem_cfYesRegion_iff]
  rw [heq]
  exact isClosed_biInter fun ab _ ↦ isClosed_le continuous_const
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).sub continuous_const)

/-! ### 4. Homogenized Conic Sets and Bipolar Characterization -/

/-- Closed-perspective homogenized conic set for the counterfactual `'No'` region. -/
def cfConicNoSet [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  let J := J₀ ∪ J₁
  {x | ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
    (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
    -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J, yB j - ∑ j ∈ J, v j = -1 ∧
    ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
      ∑ j ∈ J, yA j + ∑ j ∈ J, v j • xCF j = x ∧
    (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
    (∀ j ∈ J₀, yB j + u j = 0) ∧
    (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
    (∀ j ∈ J₁, yB j - u j = 0)}

/-- Definitional expansion of `cfConicNoSet`. -/
theorem cfConicNoSet_def [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁ =
      let J := J₀ ∪ J₁
      {x | ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
        (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
        -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J, yB j - ∑ j ∈ J, v j = -1 ∧
        ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
          ∑ j ∈ J, yA j + ∑ j ∈ J, v j • xCF j = x ∧
        (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₀, yB j + u j = 0) ∧
        (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₁, yB j - u j = 0)} := by rfl

/-- Membership characterization for `cfConicNoSet`. -/
@[simp, grind =]
theorem mem_cfConicNoSet_iff [DecidableEq I] {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁ ↔
      ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
        (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
        -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J₀ ∪ J₁, yB j - ∑ j ∈ J₀ ∪ J₁, v j = -1 ∧
        ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
          ∑ j ∈ J₀ ∪ J₁, yA j + ∑ j ∈ J₀ ∪ J₁, v j • xCF j = x ∧
        (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₀, yB j + u j = 0) ∧
        (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₁, yB j - u j = 0) := by rfl

/-- Closed-perspective homogenized conic set for the counterfactual `'Yes'` region. -/
def cfConicYesSet [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  let J := J₀ ∪ J₁
  {x | ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
    (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
    -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J, yB j - ∑ j ∈ J, v j = 1 ∧
    ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
      ∑ j ∈ J, yA j + ∑ j ∈ J, v j • xCF j = -x ∧
    (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
    (∀ j ∈ J₀, yB j + u j = 0) ∧
    (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
    (∀ j ∈ J₁, yB j - u j = 0)}

/-- Definitional expansion of `cfConicYesSet`. -/
theorem cfConicYesSet_def [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁ =
      let J := J₀ ∪ J₁
      {x | ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
        (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
        -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J, yB j - ∑ j ∈ J, v j = 1 ∧
        ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
          ∑ j ∈ J, yA j + ∑ j ∈ J, v j • xCF j = -x ∧
        (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₀, yB j + u j = 0) ∧
        (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₁, yB j - u j = 0)} := by rfl

/-- Membership characterization for `cfConicYesSet`. -/
@[simp, grind =]
theorem mem_cfConicYesSet_iff [DecidableEq I] {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁ ↔
      ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
        (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
        -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J₀ ∪ J₁, yB j - ∑ j ∈ J₀ ∪ J₁, v j = 1 ∧
        ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
          ∑ j ∈ J₀ ∪ J₁, yA j + ∑ j ∈ J₀ ∪ J₁, v j • xCF j = -x ∧
        (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₀, yB j + u j = 0) ∧
        (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
        (∀ j ∈ J₁, yB j - u j = 0) := by rfl

private def cfGeneratorCone [DecidableEq I] (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Set (EuclideanSpace ℝ (Fin p) × ℝ) :=
  let J := J₀ ∪ J₁
  {w | ∃ (t u v : I → ℝ) (yA : I → EuclideanSpace ℝ (Fin p)) (yB : I → ℝ),
    (∀ i, 0 ≤ t i) ∧ (∀ j, 0 ≤ u j) ∧
    -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i + ∑ j ∈ J, yB j - ∑ j ∈ J, v j = w.2 ∧
    ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
      ∑ j ∈ J, yA j + ∑ j ∈ J, v j • xCF j = w.1 ∧
    (∀ j ∈ J₀, N₁ (yA j - u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
    (∀ j ∈ J₀, yB j + u j = 0) ∧
    (∀ j ∈ J₁, N₁ (yA j + u j • xData j) ≤ u j * N₁ (xData j - xCF j)) ∧
    (∀ j ∈ J₁, yB j - u j = 0)}

private lemma zero_mem_cfGeneratorCone [DecidableEq I]
    (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    (0, 0) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ :=
  ⟨0, 0, 0, 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp, by simp,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma add_mem_cfGeneratorCone [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {w₁ w₂ : EuclideanSpace ℝ (Fin p) × ℝ}
    (hw₁ : w₁ ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁)
    (hw₂ : w₂ ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁) :
    w₁ + w₂ ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
  obtain ⟨t₁, u₁, v₁, yA₁, yB₁, ht₁, hu₁, hwB₁, hwA₁, hN₀₁, hyB₀₁, hN₁₁, hyB₁₁⟩ := hw₁
  obtain ⟨t₂, u₂, v₂, yA₂, yB₂, ht₂, hu₂, hwB₂, hwA₂, hN₀₂, hyB₀₂, hN₁₂, hyB₁₂⟩ := hw₂
  refine ⟨t₁ + t₂, u₁ + u₂, v₁ + v₂, yA₁ + yA₂, yB₁ + yB₂,
    fun i ↦ add_nonneg (ht₁ i) (ht₂ i), fun j ↦ add_nonneg (hu₁ j) (hu₂ j),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Prod.snd_add]; linarith
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.fst_add]
    rw [← hwA₁, ← hwA₂]; abel
  · intro j hj
    have hsub : (yA₁ j + yA₂ j) - (u₁ j + u₂ j) • xData j =
        (yA₁ j - u₁ j • xData j) + (yA₂ j - u₂ j • xData j) := by rw [add_smul]; abel
    simp only [Pi.add_apply]; rw [hsub, add_mul]
    exact (map_add_le_add N₁ _ _).trans (add_le_add (hN₀₁ j hj) (hN₀₂ j hj))
  · intro j hj; simp only [Pi.add_apply]; linarith [hyB₀₁ j hj, hyB₀₂ j hj]
  · intro j hj
    have hadd : (yA₁ j + yA₂ j) + (u₁ j + u₂ j) • xData j =
        (yA₁ j + u₁ j • xData j) + (yA₂ j + u₂ j • xData j) := by rw [add_smul]; abel
    simp only [Pi.add_apply]; rw [hadd, add_mul]
    exact (map_add_le_add N₁ _ _).trans (add_le_add (hN₁₁ j hj) (hN₁₂ j hj))
  · intro j hj; simp only [Pi.add_apply]; linarith [hyB₁₁ j hj, hyB₁₂ j hj]

private lemma smul_mem_cfGeneratorCone [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} {I₀ I₁ J₀ J₁ : Finset I}
    {c : ℝ} (hc : 0 ≤ c) {w : EuclideanSpace ℝ (Fin p) × ℝ}
    (hw : w ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁) :
    c • w ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
  obtain ⟨t, u, v, yA, yB, ht, hu, hwB, hwA, hN₀, hyB₀, hN₁, hyB₁⟩ := hw
  refine ⟨c • t, c • u, c • v, c • yA, c • yB,
    fun i ↦ mul_nonneg hc (ht i), fun j ↦ mul_nonneg hc (hu j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Prod.smul_snd]
    linear_combination c * hwB
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_fst]
    rw [← hwA]; module
  · intro j hj
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsub : c • yA j - (c * u j) • xData j = c • (yA j - u j • xData j) := by
      rw [smul_sub, mul_smul]
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hN₀ j hj) hc
  · intro j hj; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hyB₀ j hj
  · intro j hj
    simp only [Pi.smul_apply, smul_eq_mul]
    have hadd : c • yA j + (c * u j) • xData j = c • (yA j + u j • xData j) := by
      rw [smul_add, mul_smul]
    rw [hadd, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hN₁ j hj) hc
  · intro j hj; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hyB₁ j hj

private lemma convex_cfGeneratorCone [DecidableEq I]
    (xData xCF : I → EuclideanSpace ℝ (Fin p))
    (N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (I₀ I₁ J₀ J₁ : Finset I) :
    Convex ℝ (cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁) :=
  fun _ hw₁ _ hw₂ _ _ hc₁ hc₂ _ ↦
    add_mem_cfGeneratorCone (smul_mem_cfGeneratorCone hc₁ hw₁) (smul_mem_cfGeneratorCone hc₂ hw₂)

private lemma mem_cfUncertaintySet_iff_forall_cfGeneratorCone [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁)
    {ab : EuclideanSpace ℝ (Fin p) × ℝ} :
    ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁ ↔
      ∀ w ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁, ⟪ab.1, w.1⟫_ℝ + ab.2 * w.2 ≤ 0 := by
  have hDisjJ : Disjoint J₀ J₁ := hDisj.mono hJ₀ hJ₁
  constructor
  · intro hab w ⟨t, u, v, yA, yB, ht, hu, hwB, hwA, hN₀, hyB₀, hN₁_ineq, hyB₁⟩
    rw [mem_cfUncertaintySet_iff] at hab
    obtain ⟨hI₀, hI₁, hBall₀, hBall₁, hEqCF⟩ := hab
    have htermI₀ : ∑ i ∈ I₀, t i * (⟪ab.1, xData i⟫_ℝ - ab.2) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (ht i) (hI₀ i hi)
    have htermI₁ : ∑ i ∈ I₁, t i * (ab.2 - ⟪ab.1, xData i⟫_ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonneg_of_nonpos (ht i) (by linarith [hI₁ i hi])
    have htermV : ∑ j ∈ J₀ ∪ J₁, v j * (⟪ab.1, xCF j⟫_ℝ - ab.2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hEqCF j hj, mul_zero]
    have htermJ₀ : ∑ j ∈ J₀, (⟪ab.1, yA j⟫_ℝ + ab.2 * yB j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      rcases eq_or_lt_of_le (hu j) with huj0 | huj_pos
      · have hyA0 : yA j = 0 := by
          have hle := hN₀ j hj; rw [← huj0, zero_smul, sub_zero, zero_mul] at hle
          exact hN₁.eq_zero_iff.mp (le_antisymm hle (apply_nonneg N₁ _))
        have hyB0 : yB j = 0 := by have h := hyB₀ j hj; linarith
        simp [hyA0, hyB0]
      · let z : EuclideanSpace ℝ (Fin p) := (u j)⁻¹ • yA j
        have hz_ball : N₁ (z - xData j) ≤ N₁ (xData j - xCF j) := by
          have hsub : z - xData j = (u j)⁻¹ • (yA j - u j • xData j) := by
            dsimp only [z]; rw [smul_sub, inv_smul_smul₀ huj_pos.ne']
          rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr huj_pos)]
          exact (inv_mul_le_iff₀ huj_pos).mpr (hN₀ j hj)
        have hzb := hBall₀ j hj z hz_ball
        have hmul := mul_nonpos_of_nonneg_of_nonpos huj_pos.le hzb
        rw [mul_sub, ← real_inner_smul_right, smul_inv_smul₀ huj_pos.ne'] at hmul
        have hrel : ⟪ab.1, yA j⟫_ℝ + ab.2 * yB j =
            (⟪ab.1, yA j⟫_ℝ - u j * ab.2) + ab.2 * (yB j + u j) := by ring
        rw [hrel, hyB₀ j hj, mul_zero, add_zero]; exact hmul
    have htermJ₁ : ∑ j ∈ J₁, (⟪ab.1, yA j⟫_ℝ + ab.2 * yB j) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      rcases eq_or_lt_of_le (hu j) with huj0 | huj_pos
      · have hyA0 : yA j = 0 := by
          have hle := hN₁_ineq j hj; rw [← huj0, zero_smul, add_zero, zero_mul] at hle
          exact hN₁.eq_zero_iff.mp (le_antisymm hle (apply_nonneg N₁ _))
        have hyB0 : yB j = 0 := by have h := hyB₁ j hj; linarith
        simp [hyA0, hyB0]
      · let z : EuclideanSpace ℝ (Fin p) := -((u j)⁻¹ • yA j)
        have hz_ball : N₁ (z - xData j) ≤ N₁ (xData j - xCF j) := by
          have hsub : z - xData j = -((u j)⁻¹ • (yA j + u j • xData j)) := by
            dsimp only [z]; rw [smul_add, inv_smul_smul₀ huj_pos.ne']; abel
          rw [hsub, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr huj_pos)]
          exact (inv_mul_le_iff₀ huj_pos).mpr (hN₁_ineq j hj)
        have hzb := hBall₁ j hj z hz_ball
        have hmul := mul_nonneg huj_pos.le hzb
        rw [mul_sub, inner_neg_right, mul_neg, ← real_inner_smul_right,
          smul_inv_smul₀ huj_pos.ne'] at hmul
        have hrel : ⟪ab.1, yA j⟫_ℝ + ab.2 * yB j =
            -(-⟪ab.1, yA j⟫_ℝ - u j * ab.2) + ab.2 * (yB j - u j) := by ring
        rw [hrel, hyB₁ j hj, mul_zero, add_zero]; linarith
    have hident : ⟪ab.1, w.1⟫_ℝ + ab.2 * w.2 =
        (∑ i ∈ I₀, t i * (⟪ab.1, xData i⟫_ℝ - ab.2)) +
        (∑ i ∈ I₁, t i * (ab.2 - ⟪ab.1, xData i⟫_ℝ)) +
        (∑ j ∈ J₀, (⟪ab.1, yA j⟫_ℝ + ab.2 * yB j)) +
        (∑ j ∈ J₁, (⟪ab.1, yA j⟫_ℝ + ab.2 * yB j)) +
        (∑ j ∈ J₀ ∪ J₁, v j * (⟪ab.1, xCF j⟫_ℝ - ab.2)) := by
      rw [← hwA, ← hwB]
      simp only [inner_add_right, inner_sub_right, inner_sum, real_inner_smul_right,
        Finset.sum_union hDisjJ, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hident, htermV]; linarith
  · intro hK
    rw [mem_cfUncertaintySet_iff]
    refine ⟨fun i₀ hi₀ ↦ ?_, fun i₁ hi₁ ↦ ?_, fun j₀ hj₀ z hz ↦ ?_, fun j₁ hj₁ z hz ↦ ?_,
      fun j₀ hj₀ ↦ ?_⟩
    · have hw : (xData i₀, (-1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
        refine ⟨fun i ↦ if i = i₀ then 1 else 0, 0, 0, 0, 0,
          fun i ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ le_rfl,
          by simp [hi₀, Finset.disjoint_left.mp hDisj hi₀],
          by simp [hi₀, Finset.disjoint_left.mp hDisj hi₀],
          fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      have hle := hK _ hw; dsimp only at hle; linarith
    · have hw : (-xData i₁, (1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
        refine ⟨fun i ↦ if i = i₁ then 1 else 0, 0, 0, 0, 0,
          fun i ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ le_rfl,
          by simp [hi₁, Finset.disjoint_right.mp hDisj hi₁],
          by simp [hi₁, Finset.disjoint_right.mp hDisj hi₁],
          fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      have hle := hK _ hw; dsimp only at hle; rw [inner_neg_right] at hle; linarith
    · have hw : (z, (-1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
        have hjU : j₀ ∈ J₀ ∪ J₁ := Finset.mem_union_left J₁ hj₀
        refine ⟨0, fun j ↦ if j = j₀ then 1 else 0, 0,
          fun j ↦ if j = j₀ then z else 0, fun j ↦ if j = j₀ then -1 else 0,
          fun _ ↦ le_rfl, fun j ↦ by dsimp only; split_ifs <;> norm_num,
          by simp [hjU], by simp [hjU], ?_, ?_, ?_, ?_⟩
        · intro j _; dsimp only; split_ifs with h <;> simp [h, hz]
        · intro j _; dsimp only; split_ifs <;> norm_num
        · intro j hj₁
          have hne : j ≠ j₀ := ne_of_mem_of_not_mem hj₁ (Finset.disjoint_left.mp hDisjJ hj₀)
          simp [hne]
        · intro j hj₁
          have hne : j ≠ j₀ := ne_of_mem_of_not_mem hj₁ (Finset.disjoint_left.mp hDisjJ hj₀)
          simp [hne]
      have hle := hK _ hw; dsimp only at hle; linarith
    · have hw : (-z, (1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
        have hjU : j₁ ∈ J₀ ∪ J₁ := Finset.mem_union_right J₀ hj₁
        refine ⟨0, fun j ↦ if j = j₁ then 1 else 0, 0,
          fun j ↦ if j = j₁ then -z else 0, fun j ↦ if j = j₁ then 1 else 0,
          fun _ ↦ le_rfl, fun j ↦ by dsimp only; split_ifs <;> norm_num,
          by simp [hjU], by simp [hjU], ?_, ?_, ?_, ?_⟩
        · intro j hj₀
          have hne : j ≠ j₁ := ne_of_mem_of_not_mem hj₀ (Finset.disjoint_right.mp hDisjJ hj₁)
          simp [hne]
        · intro j hj₀
          have hne : j ≠ j₁ := ne_of_mem_of_not_mem hj₀ (Finset.disjoint_right.mp hDisjJ hj₁)
          simp [hne]
        · intro j _; dsimp only; split_ifs with h
          · subst h
            have heq : -z + (1 : ℝ) • xData j = -(z - xData j) := by simp; abel
            rw [heq, map_neg_eq_map, one_mul]; exact hz
          · simp
        · intro j _; dsimp only; split_ifs <;> norm_num
      have hle := hK _ hw; dsimp only at hle; rw [inner_neg_right] at hle; linarith
    · have hw_sig : ∀ s : ℝ, (s • xCF j₀, -s) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ :=
        fun s ↦ ⟨0, 0, fun j ↦ if j = j₀ then s else 0, 0, 0,
          fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp [hj₀],
          by simp [hj₀, Finset.sum_ite_eq' (J₀ ∪ J₁) j₀ (fun j ↦ s • xCF j)],
          fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      have h1 := hK _ (hw_sig 1); simp only [one_smul] at h1
      have h2 := hK _ (hw_sig (-1)); simp only [neg_one_smul, inner_neg_right, neg_neg] at h2
      linarith

private lemma mem_closure_cfGeneratorCone_iff [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁)
    {w₀ : EuclideanSpace ℝ (Fin p) × ℝ} :
    w₀ ∈ closure (cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁) ↔
      ∀ ab ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁, ⟪ab.1, w₀.1⟫_ℝ + ab.2 * w₀.2 ≤ 0 := by
  let K := cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁
  constructor
  · intro hw₀ ab hab
    have hsub : K ⊆ {w : EuclideanSpace ℝ (Fin p) × ℝ | ⟪ab.1, w.1⟫_ℝ + ab.2 * w.2 ≤ 0} :=
      (mem_cfUncertaintySet_iff_forall_cfGeneratorCone hN₁ hDisj hJ₀ hJ₁).mp hab
    have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin p) × ℝ | ⟪ab.1, w.1⟫_ℝ + ab.2 * w.2 ≤ 0} :=
      isClosed_le (((Continuous.inner (𝕜 := ℝ) continuous_const continuous_fst)).add
        (continuous_const.mul continuous_snd)) continuous_const
    exact closure_minimal hsub hclosed hw₀
  · intro hpol
    by_contra hw₀
    obtain ⟨f, u, hfw₀, hfu⟩ := geometric_hahn_banach_point_closed
      (convex_cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁).closure isClosed_closure hw₀
    let g : StrongDual ℝ (EuclideanSpace ℝ (Fin p) × ℝ) := -f
    let c : ℝ := -u
    have hg_lt : ∀ w ∈ closure K, g w < c := fun w hw ↦ by
      change -f w < -u; linarith [hfu w hw]
    have hc_pos : 0 < c := by
      have h0 := hg_lt 0 (subset_closure (zero_mem_cfGeneratorCone _ _ _ _ _ _ _))
      simpa [map_zero] using h0
    have hg_nonpos : ∀ w ∈ K, g w ≤ 0 := fun w hw ↦ by
      by_contra hpos
      have hgw_pos : 0 < g w := lt_of_not_ge hpos
      let r : ℝ := c / g w
      have hr : 0 ≤ r := (div_pos hc_pos hgw_pos).le
      have hrw := hg_lt (r • w) (subset_closure (smul_mem_cfGeneratorCone hr hw))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hgw_pos.ne'] at hrw
      exact lt_irrefl _ hrw
    let g₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) :=
      g.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin p)) ℝ)
    let a : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (fun k : Fin p ↦ g₁ (EuclideanSpace.single k 1))
    let b : ℝ := g (0, 1)
    have hg_eq : ∀ w : EuclideanSpace ℝ (Fin p) × ℝ, g w = ⟪a, w.1⟫_ℝ + b * w.2 := fun w ↦ by
      have hw_pair : w = (w.1, 0) + w.2 • ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)) :=
        Prod.ext (by simp) (by simp)
      have hw1 : w.1 = ∑ k : Fin p, w.1.ofLp k • EuclideanSpace.single k 1 := by
        ext k; simp [Pi.single_apply]
      have hg1 : g (w.1, 0) = ⟪a, w.1⟫_ℝ := by
        change g₁ w.1 = ⟪a, w.1⟫_ℝ
        conv_lhs => rw [hw1]
        rw [map_sum, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, Real.inner_apply]; dsimp only [a]; ring
      conv_lhs => rw [hw_pair]
      rw [map_add, hg1, map_smul, smul_eq_mul]; dsimp only [b]; ring
    have hab : (a, b) ∈ cfUncertaintySet xData xCF N₁ I₀ I₁ J₀ J₁ :=
      (mem_cfUncertaintySet_iff_forall_cfGeneratorCone hN₁ hDisj hJ₀ hJ₁).mpr fun w hw ↦ by
        rw [← hg_eq w]; exact hg_nonpos w hw
    have hpol_w₀ := hpol (a, b) hab
    have hgw₀_pos : c < g w₀ := by change -u < -f w₀; linarith
    rw [hg_eq w₀] at hgw₀_pos
    linarith

/-- Soundness (weak conic duality) for `cfConicNoSet`: every point in `cfConicNoSet` belongs to
`cfNoRegion`. -/
theorem cfConicNoSet_subset_cfNoRegion [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁) :
    cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁ ⊆ cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ := by
  intro x hx ab hab
  have hmem : (x, (-1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := hx
  have hle :=
    (mem_cfUncertaintySet_iff_forall_cfGeneratorCone hN₁ hDisj hJ₀ hJ₁).mp hab _ hmem
  dsimp only at hle; linarith

/-- Soundness (weak conic duality) for `cfConicYesSet`: every point in `cfConicYesSet` belongs to
`cfYesRegion`. -/
theorem cfConicYesSet_subset_cfYesRegion [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁) :
    cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁ ⊆ cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ := by
  intro x hx ab hab
  have hmem : (-x, (1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := hx
  have hle :=
    (mem_cfUncertaintySet_iff_forall_cfGeneratorCone hN₁ hDisj hJ₀ hJ₁).mp hab _ hmem
  dsimp only at hle; rw [inner_neg_right] at hle; linarith

/-- Exact bipolar conic characterization of `cfNoRegion` as the closure of `cfConicNoSet`. -/
theorem cfNoRegion_eq_closure_cfConicNoSet [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁) :
    cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ =
      closure (cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hcl : (x, (-1 : ℝ)) ∈ closure (cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁) := by
      refine (mem_closure_cfGeneratorCone_iff hN₁ hDisj hJ₀ hJ₁).mpr fun ab hab ↦ ?_
      have h := hx ab hab; dsimp only; linarith
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    have hdenom : 0 < 2 * (‖x‖ + 2) := by positivity
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 2)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom)
    obtain ⟨⟨wA, wB⟩, hwK, hdist⟩ := hcl δ hδ_pos
    rw [Prod.dist_eq, max_lt_iff] at hdist
    obtain ⟨hdistA, hdistB⟩ := hdist
    rw [dist_eq_norm] at hdistA
    rw [Real.dist_eq] at hdistB
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hwB_neg : 1 / 2 < -wB := by linarith [(abs_lt.mp hdistB).1]
    have hnwB_pos : 0 < -wB := by linarith
    have hwB_ne : wB ≠ 0 := by linarith
    let c : ℝ := (-wB)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hnwB_pos
    have hc_lt2 : c < 2 := by
      dsimp only [c]; rw [inv_lt_comm₀ hnwB_pos two_pos]; linarith
    have hcw : (c • wA, (-1 : ℝ)) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ := by
      have hsmul := smul_mem_cfGeneratorCone hc_pos.le hwK
      have hcB : c * wB = -1 := by dsimp only [c]; field_simp [hwB_ne]
      simpa [hcB] using hsmul
    refine ⟨c • wA, hcw, ?_⟩
    rw [dist_eq_norm]
    have hsplit : x - c • wA = c • (x - wA) + (1 - c) • x := by module
    have h1mc : |1 - c| = |-1 - wB| * c := by
      have heq : 1 - c = (-1 - wB) * c := by
        dsimp only [c]; field_simp [hwB_ne]; ring
      rw [heq, abs_mul, abs_of_pos hc_pos]
    calc
      ‖x - c • wA‖ ≤ ‖c • (x - wA)‖ + ‖(1 - c) • x‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ = c * ‖x - wA‖ + |-1 - wB| * c * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc_pos, h1mc]
      _ ≤ 2 * δ + δ * 2 * ‖x‖ := by
        refine add_le_add ?_ ?_
        · nlinarith [norm_nonneg (x - wA)]
        · exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (-1 - wB)]) (norm_nonneg x)
      _ < 2 * (‖x‖ + 2) * δ := by nlinarith
      _ ≤ 2 * (‖x‖ + 2) * (ε / (2 * (‖x‖ + 2))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom.le
      _ = ε := mul_div_cancel₀ ε hdenom.ne'
  · exact closure_minimal (cfConicNoSet_subset_cfNoRegion hN₁ hDisj hJ₀ hJ₁)
      (isClosed_cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁)

/-- Exact bipolar conic characterization of `cfYesRegion` as the closure of `cfConicYesSet`. -/
theorem cfYesRegion_eq_closure_cfConicYesSet [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁) :
    cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ =
      closure (cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hcl : (-x, (1 : ℝ)) ∈ closure (cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁) := by
      refine (mem_closure_cfGeneratorCone_iff hN₁ hDisj hJ₀ hJ₁).mpr fun ab hab ↦ ?_
      have h := hx ab hab; dsimp only; rw [inner_neg_right]; linarith
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    have hdenom : 0 < 2 * (‖x‖ + 2) := by positivity
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 2)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom)
    obtain ⟨⟨wA, wB⟩, hwK, hdist⟩ := hcl δ hδ_pos
    rw [Prod.dist_eq, max_lt_iff] at hdist
    obtain ⟨hdistA, hdistB⟩ := hdist
    rw [dist_eq_norm] at hdistA
    rw [Real.dist_eq] at hdistB
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hwB_half : 1 / 2 < wB := by linarith [(abs_lt.mp hdistB).2]
    have hwB_pos : 0 < wB := by linarith
    let c : ℝ := wB⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hwB_pos
    have hc_lt2 : c < 2 := by
      dsimp only [c]; rw [inv_lt_comm₀ hwB_pos two_pos]; linarith
    have hcw : -(c • wA) ∈ cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁ := by
      have hsmul : (c • wA, c * wB) ∈ cfGeneratorCone xData xCF N₁ I₀ I₁ J₀ J₁ :=
        smul_mem_cfGeneratorCone hc_pos.le hwK
      rw [inv_mul_cancel₀ hwB_pos.ne'] at hsmul
      rw [mem_cfConicYesSet_iff, neg_neg]
      exact hsmul
    refine ⟨-(c • wA), hcw, ?_⟩
    rw [dist_eq_norm, sub_neg_eq_add]
    have hsplit : x + c • wA = -(c • (-x - wA) + (1 - c) • (-x)) := by module
    have h1mc : |1 - c| = |1 - wB| * c := by
      have heq : 1 - c = -((1 - wB) * c) := by
        dsimp only [c]; field_simp [hwB_pos.ne']; ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hc_pos]
    calc
      ‖x + c • wA‖ = ‖c • (-x - wA) + (1 - c) • (-x)‖ := by rw [hsplit, norm_neg]
      _ ≤ ‖c • (-x - wA)‖ + ‖(1 - c) • (-x)‖ := norm_add_le _ _
      _ = c * ‖-x - wA‖ + |1 - wB| * c * ‖x‖ := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hc_pos, h1mc]
      _ ≤ 2 * δ + δ * 2 * ‖x‖ := by
        refine add_le_add ?_ ?_
        · nlinarith [norm_nonneg (-x - wA)]
        · exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (1 - wB)]) (norm_nonneg x)
      _ < 2 * (‖x‖ + 2) * δ := by nlinarith
      _ ≤ 2 * (‖x‖ + 2) * (ε / (2 * (‖x‖ + 2))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom.le
      _ = ε := mul_div_cancel₀ ε hdenom.ne'
  · exact closure_minimal (cfConicYesSet_subset_cfYesRegion hN₁ hDisj hJ₀ hJ₁)
      (isClosed_cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁)

/-- When `cfConicNoSet` is closed (for instance under polyhedral norms), `cfNoRegion` equals
`cfConicNoSet` without taking topological closure. -/
theorem cfNoRegion_eq_cfConicNoSet_of_isClosed [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁)
    (hClosed : IsClosed (cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁)) :
    cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ = cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁ := by
  rw [cfNoRegion_eq_closure_cfConicNoSet hN₁ hDisj hJ₀ hJ₁, hClosed.closure_eq]

/-- When `cfConicYesSet` is closed (for instance under polyhedral norms), `cfYesRegion` equals
`cfConicYesSet` without taking topological closure. -/
theorem cfYesRegion_eq_cfConicYesSet_of_isClosed [DecidableEq I]
    {xData xCF : I → EuclideanSpace ℝ (Fin p)}
    {N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))} (hN₁ : N₁.IsNorm)
    {I₀ I₁ J₀ J₁ : Finset I} (hDisj : Disjoint I₀ I₁) (hJ₀ : J₀ ⊆ I₀) (hJ₁ : J₁ ⊆ I₁)
    (hClosed : IsClosed (cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁)) :
    cfYesRegion xData xCF N₁ I₀ I₁ J₀ J₁ = cfConicYesSet xData xCF N₁ I₀ I₁ J₀ J₁ := by
  rw [cfYesRegion_eq_closure_cfConicYesSet hN₁ hDisj hJ₀ hJ₁, hClosed.closure_eq]

/-! ### 5. Planar Counterexamples for Printed Sign and Euclidean Non-Closedness -/

private lemma fin2_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]; ring

private lemma fin2_unit_e0_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq := fin2_norm_sq_eq !₂[(1 : ℝ), 0]
  have h1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [hsq]; norm_num
  nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]

private lemma fin2_benchmark_isOptimalCF :
    IsOptimalCF !₂[(1 : ℝ), 0] 1 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      0 !₂[(1 : ℝ), 0] := by
  have hq : factualQuery !₂[(1 : ℝ), 0] 1 (0 : EuclideanSpace ℝ (Fin 2)) = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, inner_zero_right]; norm_num
  rw [isOptimalCF_iff]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_oppositeClosedRegion_of_neg_one hq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  · have hz0 : 1 ≤ z.ofLp 0 := by
      have h := (mem_oppositeClosedRegion_of_neg_one hq).mp hz
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa [Real.inner_apply] using h
    simp only [sub_zero, coe_normSeminorm, fin2_unit_e0_norm]
    have hsq := fin2_norm_sq_eq z
    nlinarith [sq_nonneg (z.ofLp 1), norm_nonneg z]

/-- Genuine planar counterexample showing that replacing `+ ∑ j ∈ J, yB j` by the printed
`- ∑ j ∈ J, yB j` in the conic `'No'` set admits `!₂[2, 0]` (with strictly positive `u 0 = 1`)
even though the true classifier assigns `factualQuery a b !₂[2, 0] = 1` and
`!₂[2, 0] ∉ cfNoRegion`. -/
theorem counterexample_thm_region_CF_printed_sign :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : ℝ := 1
    let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let xData : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let xCF : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let I₀ : Finset (Fin 1) := {0}
    let I₁ : Finset (Fin 1) := ∅
    let J₀ : Finset (Fin 1) := {0}
    let J₁ : Finset (Fin 1) := ∅
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 0]
    a ≠ 0 ∧ N₁.IsNorm ∧ Disjoint I₀ I₁ ∧ I₀ ∪ I₁ = Finset.univ ∧ J₀ ⊆ I₀ ∧ J₁ ⊆ I₁ ∧
      (∀ i ∈ I₀, factualQuery a b (xData i) = -1) ∧
      (∀ i ∈ I₁, factualQuery a b (xData i) = 1) ∧
      (∀ j ∈ J₀ ∪ J₁, IsOptimalCF a b N₁ (xData j) (xCF j)) ∧
      factualQuery a b x = 1 ∧
      x ∉ cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ ∧
      (∃ (t u v : Fin 1 → ℝ) (yA : Fin 1 → EuclideanSpace ℝ (Fin 2)) (yB : Fin 1 → ℝ),
        (∀ i, 0 ≤ t i) ∧ (∀ j ∈ J₀ ∪ J₁, 0 < u j) ∧
        -∑ i ∈ I₀, t i + ∑ i ∈ I₁, t i -
          ∑ j ∈ J₀ ∪ J₁, yB j - ∑ j ∈ J₀ ∪ J₁, v j = -1 ∧
        ∑ i ∈ I₀, t i • xData i - ∑ i ∈ I₁, t i • xData i +
          ∑ j ∈ J₀ ∪ J₁, yA j + ∑ j ∈ J₀ ∪ J₁, v j • xCF j = x ∧
        (∀ j ∈ J₀, u j * (N₁ ((u j)⁻¹ • yA j - xData j) - N₁ (xData j - xCF j)) ≤ 0) ∧
        (∀ j ∈ J₀, u j * (yB j / u j + 1) = 0) ∧
        (∀ j ∈ J₁, u j * (N₁ ((u j)⁻¹ • yA j + xData j) - N₁ (xData j - xCF j)) ≤ 0) ∧
        (∀ j ∈ J₁, u j * (yB j / u j - 1) = 0)) := by
  dsimp only
  have ha : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at hval
  have hN₁ : (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).IsNorm := Seminorm.isNorm_normSeminorm
  have hq0 : factualQuery !₂[(1 : ℝ), 0] 1 (0 : EuclideanSpace ℝ (Fin 2)) = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, inner_zero_right]; norm_num
  have hqx : factualQuery !₂[(1 : ℝ), 0] 1 !₂[(2 : ℝ), 0] = 1 := by
    rw [factualQuery_apply, linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨ha, hN₁, by decide, by decide, le_rfl, le_rfl,
    fun _ _ ↦ hq0, fun _ hi ↦ by simp at hi,
    fun _ _ ↦ fin2_benchmark_isOptimalCF, hqx, ?_, ?_⟩
  · intro hx
    have hab := mem_cfUncertaintySet_of_isOptimalCF hN₁
      (xData := fun _ : Fin 1 ↦ 0) (xCF := fun _ ↦ !₂[(1 : ℝ), 0])
      (I₀ := {0}) (I₁ := ∅) (J₀ := {0}) (J₁ := ∅) le_rfl le_rfl
      (fun _ _ ↦ hq0) (fun _ hi ↦ by simp at hi)
      (fun _ _ ↦ fin2_benchmark_isOptimalCF)
    have hle := hx _ hab
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hle
    norm_num [Real.inner_apply] at hle
  · refine ⟨0, fun _ ↦ 1, fun _ ↦ 2, 0, fun _ ↦ -1, fun _ ↦ le_rfl, fun _ _ ↦ zero_lt_one,
      by norm_num, ?_, ?_, ?_, fun _ hj ↦ by simp at hj, fun _ hj ↦ by simp at hj⟩
    · ext k; fin_cases k <;> norm_num
    · intro j _; simp [coe_normSeminorm, fin2_unit_e0_norm]
    · intro j _; norm_num

/-- Genuine planar counterexample under the Euclidean `ℓ₂` norm showing that `!₂[1, 1]` belongs
to `cfNoRegion` while `!₂[1, 1] ∉ cfConicNoSet`, so `cfConicNoSet` is not closed and topological
closure is essential in `cfNoRegion = closure cfConicNoSet`. -/
theorem counterexample_thm_region_CF_unclosed_l2 :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let b : ℝ := 1
    let N₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let xData : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let xCF : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let I₀ : Finset (Fin 1) := {0}
    let I₁ : Finset (Fin 1) := ∅
    let J₀ : Finset (Fin 1) := {0}
    let J₁ : Finset (Fin 1) := ∅
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
    a ≠ 0 ∧ N₁.IsNorm ∧ Disjoint I₀ I₁ ∧ I₀ ∪ I₁ = Finset.univ ∧ J₀ ⊆ I₀ ∧ J₁ ⊆ I₁ ∧
      (∀ i ∈ I₀, factualQuery a b (xData i) = -1) ∧
      (∀ i ∈ I₁, factualQuery a b (xData i) = 1) ∧
      (∀ j ∈ J₀ ∪ J₁, IsOptimalCF a b N₁ (xData j) (xCF j)) ∧
      x ∈ cfNoRegion xData xCF N₁ I₀ I₁ J₀ J₁ ∧
      x ∉ cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁ ∧
      ¬ IsClosed (cfConicNoSet xData xCF N₁ I₀ I₁ J₀ J₁) := by
  dsimp only
  have ha : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at hval
  have hN₁ : (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).IsNorm := Seminorm.isNorm_normSeminorm
  have hq0 : factualQuery !₂[(1 : ℝ), 0] 1 (0 : EuclideanSpace ℝ (Fin 2)) = -1 := by
    rw [factualQuery_apply, linearClassifier_eq_neg_one_iff, inner_zero_right]; norm_num
  have hx_no : !₂[(1 : ℝ), 1] ∈ cfNoRegion (fun _ : Fin 1 ↦ 0) (fun _ ↦ !₂[(1 : ℝ), 0])
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) {0} ∅ {0} ∅ := by
    intro ab hab
    rw [mem_cfUncertaintySet_iff] at hab
    obtain ⟨_, _, hBall₀, _, hEqCF⟩ := hab
    have hb_eq : ab.1.ofLp 0 = ab.2 := by
      have h := hEqCF 0 (by simp)
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hball : ∀ z : EuclideanSpace ℝ (Fin 2),
        normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) z ≤ 1 → ⟪ab.1, z⟫_ℝ ≤ ab.2 := by
      intro z hz
      have h := hBall₀ 0 (Finset.mem_singleton_self 0) z
        (by simpa [coe_normSeminorm, fin2_unit_e0_norm] using hz)
      linarith
    have hdual := (hN₁.forall_mem_closedBall_inner_le_iff zero_le_one ab.1 ab.2).mp hball
    rw [Seminorm.dualInner_normSeminorm, one_mul, coe_normSeminorm] at hdual
    have hsq := fin2_norm_sq_eq ab.1
    have hab1_zero : ab.1.ofLp 1 = 0 := by nlinarith [norm_nonneg ab.1, sq_nonneg (ab.1.ofLp 1)]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hab1_zero, hb_eq]
    linarith
  have hx_not_conic : !₂[(1 : ℝ), 1] ∉ cfConicNoSet (fun _ : Fin 1 ↦ 0) (fun _ ↦ !₂[(1 : ℝ), 0])
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) {0} ∅ {0} ∅ := by
    rintro ⟨t, u, v, yA, yB, ht, hu, hwB, hwA, hN₀, hyB₀, _, _⟩
    have hJ : ({0} ∪ ∅ : Finset (Fin 1)) = {0} := rfl
    rw [hJ] at hwB hwA
    simp only [Finset.sum_singleton, Finset.sum_empty, smul_zero, sub_zero, zero_add] at hwB hwA
    have hyB0 := hyB₀ 0 (Finset.mem_singleton_self 0)
    have hA0 := congr_fun (congr_arg WithLp.ofLp hwA) 0
    have hA1 := congr_fun (congr_arg WithLp.ofLp hwA) 1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 hA1
    have hnorm := hN₀ 0 (Finset.mem_singleton_self 0)
    simp only [smul_zero, sub_zero, zero_sub, map_neg_eq_map, coe_normSeminorm,
      fin2_unit_e0_norm, mul_one] at hnorm
    have hsq := fin2_norm_sq_eq (yA 0)
    nlinarith [ht 0, hu 0, norm_nonneg (yA 0)]
  refine ⟨ha, hN₁, by decide, by decide, le_rfl, le_rfl,
    fun _ _ ↦ hq0, fun _ hi ↦ by simp at hi,
    fun _ _ ↦ fin2_benchmark_isOptimalCF, hx_no, hx_not_conic, fun hClosed ↦ ?_⟩
  have heq := cfNoRegion_eq_cfConicNoSet_of_isClosed hN₁ (by decide) le_rfl le_rfl hClosed
  exact hx_not_conic (heq ▸ hx_no)

end Papers.arxiv_2602_09748

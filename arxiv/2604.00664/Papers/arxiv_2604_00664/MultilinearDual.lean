module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Riccardi, Ambrogio Maria Bernardelli,
   Stefano Gualandi, "Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal
   Power Flow", arXiv:2604.00664 (v2), https://arxiv.org/abs/2604.00664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.RikunEnvelope
public import Papers.arxiv_2604_00664.CycleDecomposition

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3.3–3.4: Multilinear Dual Convex Hull, Rikun's Theorem, and Cycle-Polynomial Errata

Formalization of Sections 3.3–3.4 of `arXiv:2604.00664v2` (`main.tex` lines 798–957).

## Main declarations

- **Dual corner formulations**: `multilinEval`, `monomialEval`, `boxCorner`, `boxCorner_mem_Icc`,
  `HasMultilinCornerWeights`, `HasMonomialCornerWeights`,
  `convexHull_boundedGraph_multilinEval_eq_convexHull_corners`,
  `mem_convexHull_boundedGraph_multilinEval_iff_hasMultilinCornerWeights`,
  `isPolytope_convexHull_boundedGraph_multilinEval`,
  `mem_convexHull_boundedGraph_monomialEval_iff_hasMonomialCornerWeights`.
- **Zero-slice inclusion**: `convexHull_zeroSlice_subset_convexHull_boundedGraph_inter`,
  `exists_zeroSlice_ssubset_convexHull_boundedGraph`.
- **Rikun, extended formulation, repairs, and Proposition 4 counterexample**:
  `rikun_simplex_convexEnvelope_sum`, `rikun_simplex_polytope_boundedGraph_hull`,
  `mem_convexHull_boundedGraph_sum_simplex_iff_exists_vertexWeights`,
  `hyperbox_disjoint_convexHull_boundedGraph_sum_eq`,
  `hyperbox_singleShared_convexHull_boundedGraph_sum_eq`,
  `hyperbox_coordDisjoint_convexEnvelopeOf_sum_eq`,
  `hyperbox_coordDisjoint_convexHull_boundedGraph_sum_eq`,
  `exists_hypercube_prop4_counterexample`.
- **Cycle-polynomial splits and errata**: `threeCycleSplitSinVec`, `threeCycleSplitSinMonom`,
  `threeCycleSplitCosVec`, `threeCycleSplitCosMonom`, `fourCycleSplitSinVec`,
  `fourCycleSplitSinMonom`, `fourCycleSplitCosVec`, `fourCycleSplitCosMonom`,
  `threeCyclePolyVec`, `threeCycleMonom`, `fourCyclePolyVec`, `fourCycleMonom`, and their
  decomposition / non-decomposability theorems.

## Source correspondence

Corresponds to `main.tex` lines 798–957 (`\eqref{eq: dual formulation}`, `\eqref{eq: multilinear
dual formulation}`, lines 834–844,
and lines 955–957).

## Formalization Notes

1. Proposition 4 (`\label{prop: multilin convex hull}`, lines 910–915, 931–941) and footnote 1
   (line 908) fail on `P₀ = [0, 1]²` (`exists_hypercube_prop4_counterexample`); repairs hold on a
   simplex, `n₀ = 0`, `n₀ = 1`, or coordinate-disjoint terms.
2. Line 956 claims all four cycle constraints satisfy Proposition 4; the split forms `q¹₃, q²₃,
   q⁴₁, q⁴₂` decompose into monomials, whereas `p₃` on `[0, 1]⁹` and `p₄` on `[0, 1]^{12}` fail
   both convex-envelope additivity and bounded-graph convex-hull decomposition.
-/

public section

namespace Papers.arxiv_2604_00664

/-! ### Section 3.3: Multilinear Functions and Dual Corner Formulations -/

section MultilinearCornerDual

/-- Evaluation of a multilinear function `x ↦ ∑ t, a t * ∏ j ∈ J t, x j`. -/
def multilinEval {V T : Type*} [Fintype T] (a : T → ℝ) (J : T → Finset V) (x : V → ℝ) : ℝ :=
  ∑ t, a t * ∏ j ∈ J t, x j
theorem multilinEval_def {V T : Type*} [Fintype T] (a : T → ℝ) (J : T → Finset V) :
    multilinEval a J = fun x ↦ ∑ t, a t * ∏ j ∈ J t, x j := by rfl
@[simp, grind =] theorem multilinEval_apply {V T : Type*} [Fintype T] (a : T → ℝ)
    (J : T → Finset V) (x : V → ℝ) : multilinEval a J x = ∑ t, a t * ∏ j ∈ J t, x j := by rfl

/-- Evaluation of a single multilinear monomial `x ↦ ∏ j ∈ J, x j`. -/
def monomialEval {V : Type*} (J : Finset V) (x : V → ℝ) : ℝ := ∏ j ∈ J, x j
theorem monomialEval_def {V : Type*} (J : Finset V) :
    monomialEval J = fun x ↦ ∏ j ∈ J, x j := by rfl
@[simp, grind =] theorem monomialEval_apply {V : Type*} (J : Finset V) (x : V → ℝ) :
    monomialEval J x = ∏ j ∈ J, x j := by rfl

/-- Corner of the hyperbox `Set.Icc l u` indexed by `w : V → Bool`. -/
def boxCorner {V : Type*} (l u : V → ℝ) (w : V → Bool) (i : V) : ℝ :=
  if w i then u i else l i
theorem boxCorner_def {V : Type*} (l u : V → ℝ) (w : V → Bool) :
    boxCorner l u w = fun i ↦ if w i then u i else l i := by rfl
@[simp, grind =] theorem boxCorner_apply {V : Type*} (l u : V → ℝ) (w : V → Bool) (i : V) :
    boxCorner l u w i = if w i then u i else l i := by rfl
theorem boxCorner_mem_Icc {V : Type*} {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) (w : V → Bool) :
    boxCorner l u w ∈ Set.Icc l u :=
  ⟨fun i ↦ by cases h : w i <;> simp [h, hlu i], fun i ↦ by cases h : w i <;> simp [h, hlu i]⟩

/-- Dual corner-weight extended formulation for a multilinear function over `Set.Icc l u`. -/
def HasMultilinCornerWeights {V T : Type*} [Fintype T] (a : T → ℝ) (J : T → Finset V)
    (l u : V → ℝ) (x : V → ℝ) (z : ℝ) : Prop :=
  ∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
    (∑ᶠ w, lam w • boxCorner l u w = x) ∧
    (∑ᶠ w, lam w * multilinEval a J (boxCorner l u w) = z)
theorem hasMultilinCornerWeights_def {V T : Type*} [Fintype T] (a : T → ℝ) (J : T → Finset V)
    (l u x : V → ℝ) (z : ℝ) :
    HasMultilinCornerWeights a J l u x z =
      (∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
        (∑ᶠ w, lam w • boxCorner l u w = x) ∧
        (∑ᶠ w, lam w * multilinEval a J (boxCorner l u w) = z)) := by rfl
@[simp, grind =] theorem hasMultilinCornerWeights_iff {V T : Type*} [Fintype T] (a : T → ℝ)
    (J : T → Finset V) (l u x : V → ℝ) (z : ℝ) :
    HasMultilinCornerWeights a J l u x z ↔
      ∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
        (∑ᶠ w, lam w • boxCorner l u w = x) ∧
        (∑ᶠ w, lam w * multilinEval a J (boxCorner l u w) = z) := by rfl

/-- Dual corner-weight formulation for a single multilinear monomial over `Set.Icc l u`. -/
def HasMonomialCornerWeights {V : Type*} (J : Finset V) (l u x : V → ℝ) (z : ℝ) : Prop :=
  ∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
    (∑ᶠ w, lam w • boxCorner l u w = x) ∧
    (∑ᶠ w, lam w * monomialEval J (boxCorner l u w) = z)
theorem hasMonomialCornerWeights_def {V : Type*} (J : Finset V) (l u x : V → ℝ) (z : ℝ) :
    HasMonomialCornerWeights J l u x z =
      (∃ lam : (V → Bool) → ℝ, (∀ w, 0 ≤ lam w) ∧ (∑ᶠ w, lam w = 1) ∧
        (∑ᶠ w, lam w • boxCorner l u w = x) ∧
        (∑ᶠ w, lam w * monomialEval J (boxCorner l u w) = z)) := by rfl
theorem hasMonomialCornerWeights_iff_hasMultilinCornerWeights {V : Type*} (J : Finset V)
    (l u x : V → ℝ) (z : ℝ) : HasMonomialCornerWeights J l u x z ↔
      HasMultilinCornerWeights (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ J) l u x z := by
  simp [HasMonomialCornerWeights, hasMultilinCornerWeights_iff]

private lemma exists_weights_of_mem_convexHull_range {α E : Type*} [Fintype α]
    [AddCommGroup E] [Module ℝ E] (f : α → E) {p : E} (hp : p ∈ convexHull ℝ (Set.range f)) :
    ∃ lam : α → ℝ, (∀ a, 0 ≤ lam a) ∧ (∑ a, lam a = 1) ∧ ∑ a, lam a • f a = p := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hp
  refine ⟨fun a ↦ if a ∈ s then w a else 0,
    fun a ↦ by dsimp only; split_ifs with ha; exacts [hw0 a ha, le_rfl], by simpa using hw1, ?_⟩
  rw [← hcomb, Finset.affineCombination_eq_linear_combination s f w hw1]; simp

private lemma box_theta_props {l u x : ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    let θ := if l = u then 0 else (x - l) / (u - l)
    0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * l + θ * u = x := by
  by_cases h : l = u
  · simp [h, le_antisymm (hxu.trans_eq h.symm) hlx]
  · have hlt : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (hlx.trans hxu) h)
    simp only [h, ↓reduceIte]
    refine ⟨div_nonneg (sub_nonneg.mpr hlx) hlt.le, (div_le_one hlt).mpr (by linarith), ?_⟩
    rw [show (1 - (x - l) / (u - l)) * l + (x - l) / (u - l) * u =
      l + (x - l) / (u - l) * (u - l) by ring, div_mul_cancel₀ _ hlt.ne']; ring

private lemma sum_prod_mul_prod_boxCorner {V : Type*} [Fintype V] [DecidableEq V]
    {l u x : V → ℝ} (hx : x ∈ Set.Icc l u) :
    let θ : V → ℝ := fun i ↦ if l i = u i then 0 else (x i - l i) / (u i - l i)
    let lam : (V → Bool) → ℝ := fun w ↦ ∏ i, (if w i then θ i else 1 - θ i)
    (∀ w, 0 ≤ lam w) ∧
    ∀ S : Finset V, ∑ w : V → Bool, lam w * ∏ j ∈ S, boxCorner l u w j = ∏ j ∈ S, x j := by
  intro θ lam; have hθ := fun i ↦ box_theta_props (hx.1 i) (hx.2 i)
  refine ⟨fun w ↦ Finset.prod_nonneg fun i _ ↦ ?_, fun S ↦ ?_⟩
  · cases h : w i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith [(hθ i).2.1]
    · exact (hθ i).1
  · let g : V → Bool → ℝ := fun i b ↦
      (if b then θ i else 1 - θ i) * (if i ∈ S then (if b then u i else l i) else 1)
    calc ∑ w : V → Bool, lam w * ∏ j ∈ S, boxCorner l u w j
        = ∑ w : V → Bool, ∏ i : V, g i (w i) := Finset.sum_congr rfl fun w _ ↦ by
          rw [show ∏ j ∈ S, boxCorner l u w j =
              ∏ i : V, (if i ∈ S then (if w i then u i else l i) else 1) by
            simp [Finset.prod_ite_mem], ← Finset.prod_mul_distrib]
      _ = ∏ i : V, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
      _ = ∏ i : V, (if i ∈ S then x i else 1) := Finset.prod_congr rfl fun i _ ↦ by
          rw [Fintype.sum_bool]; by_cases hi : i ∈ S <;> [simp [g, hi]; simp [g, hi]]
          linarith [(hθ i).2.2]
      _ = ∏ j ∈ S, x j := by simp [Finset.prod_ite_mem]

/-- The convex hull of the bounded graph of a multilinear function over `[l, u]` (`l ≤ u`)
equals the convex hull of its values at the hyperbox corners. -/
theorem convexHull_boundedGraph_multilinEval_eq_convexHull_corners
    {V T : Type*} [Finite V] [Fintype T] {a : T → ℝ} {J : T → Finset V}
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (multilinEval a J)) =
      convexHull ℝ (Set.range fun w : V → Bool ↦
        (boxCorner l u w, multilinEval a J (boxCorner l u w))) := by
  classical
  let _instF : Fintype V := Fintype.ofFinite V
  let cornerPt : (V → Bool) → (V → ℝ) × ℝ :=
    fun w ↦ (boxCorner l u w, multilinEval a J (boxCorner l u w))
  refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
  · rintro ⟨x, z⟩ hmem
    obtain ⟨hx, hz⟩ := (Convex.mem_boundedGraph_iff).mp hmem
    change x ∈ Set.Icc l u at hx; change z = multilinEval a J x at hz; subst hz
    obtain ⟨hlam_nn, hlam_prod⟩ := sum_prod_mul_prod_boxCorner hx
    have hcomb : ∑ w : V → Bool,
        (∏ i, (if w i then (if l i = u i then 0 else (x i - l i) / (u i - l i))
          else 1 - if l i = u i then 0 else (x i - l i) / (u i - l i))) • cornerPt w =
        (x, multilinEval a J x) := by
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · rw [Prod.fst_sum, Finset.sum_apply]; simpa [cornerPt, smul_eq_mul] using hlam_prod {i}
      · rw [Prod.snd_sum]; simp only [cornerPt, Prod.smul_snd, smul_eq_mul, multilinEval_apply]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [show ∑ w : V → Bool, (∏ i, _) * (a t * ∏ j ∈ J t, boxCorner l u w j) =
              a t * ∑ w : V → Bool, (∏ i, _) * ∏ j ∈ J t, boxCorner l u w j by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring, hlam_prod (J t)]
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun w _ ↦ hlam_nn w) (by simpa using hlam_prod ∅)
      (fun w _ ↦ subset_convexHull ℝ _ ⟨w, rfl⟩)
  · rintro _ ⟨w, rfl⟩; exact (Convex.mem_boundedGraph_iff).mpr ⟨boxCorner_mem_Icc hlu w, rfl⟩

/-- Dual corner-weight characterization of membership in `convexHull ℝ (boundedGraph ...)`. -/
theorem mem_convexHull_boundedGraph_multilinEval_iff_hasMultilinCornerWeights
    {V T : Type*} [Finite V] [Fintype T] {a : T → ℝ} {J : T → Finset V}
    {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) {p : (V → ℝ) × ℝ} :
    p ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (multilinEval a J)) ↔
      HasMultilinCornerWeights a J l u p.1 p.2 := by
  classical
  let _instF : Fintype V := Fintype.ofFinite V
  let cornerPt : (V → Bool) → (V → ℝ) × ℝ :=
    fun w ↦ (boxCorner l u w, multilinEval a J (boxCorner l u w))
  rw [convexHull_boundedGraph_multilinEval_eq_convexHull_corners hlu]
  refine ⟨fun hp ↦ ?_, fun ⟨lam, hlam_nn, hlam_sum, hlam_x, hlam_z⟩ ↦ ?_⟩
  · obtain ⟨lam, hlam_nn, hlam_sum, hlam_comb⟩ :=
      exists_weights_of_mem_convexHull_range cornerPt hp
    exact ⟨lam, hlam_nn, by simpa [finsum_eq_sum_of_fintype] using hlam_sum,
      by rw [finsum_eq_sum_of_fintype]
         simpa [cornerPt, Prod.fst_sum] using congrArg Prod.fst hlam_comb,
      by rw [finsum_eq_sum_of_fintype]
         simpa [cornerPt, Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hlam_comb⟩
  · rw [finsum_eq_sum_of_fintype] at hlam_sum hlam_x hlam_z
    have hcomb : ∑ w : V → Bool, lam w • cornerPt w = p :=
      Prod.ext (by simpa [cornerPt, Prod.fst_sum] using hlam_x)
        (by simpa [cornerPt, Prod.snd_sum, smul_eq_mul] using hlam_z)
    rw [← hcomb]; exact (convex_convexHull ℝ _).sum_mem (fun w _ ↦ hlam_nn w) hlam_sum
      (fun w _ ↦ subset_convexHull ℝ _ ⟨w, rfl⟩)

/-- The convex hull of the bounded graph of a multilinear function over `Set.Icc l u` is a convex
polytope (`Convex.IsPolytope`). -/
theorem isPolytope_convexHull_boundedGraph_multilinEval
    {V T : Type*} [Finite V] [Fintype T] (a : T → ℝ) (J : T → Finset V) (l u : V → ℝ) :
    Convex.IsPolytope (convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (multilinEval a J))) := by
  classical
  let _instF : Fintype V := Fintype.ofFinite V
  by_cases hlu : ∀ i, l i ≤ u i
  · refine ⟨Finset.univ.image (fun w ↦ (boxCorner l u w, multilinEval a J (boxCorner l u w))), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
      ← convexHull_boundedGraph_multilinEval_eq_convexHull_corners hlu]
  · have hgraph : Convex.boundedGraph (Set.Icc l u) (multilinEval a J) = ∅ := by
      ext p; simp only [Convex.mem_boundedGraph_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨hl, hu⟩ _; exact hlu fun i ↦ (hl i).trans (hu i)
    rw [hgraph, convexHull_empty]; exact Convex.isPolytope_empty

/-- Monomial specialization of the dual corner-weight characterization. -/
theorem mem_convexHull_boundedGraph_monomialEval_iff_hasMonomialCornerWeights
    {V : Type*} [Finite V] {J : Finset V} {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i)
    {p : (V → ℝ) × ℝ} : p ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (monomialEval J)) ↔
      HasMonomialCornerWeights J l u p.1 p.2 := by
  rw [show monomialEval J = multilinEval (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ J) from
      funext fun x ↦ by simp,
    mem_convexHull_boundedGraph_multilinEval_iff_hasMultilinCornerWeights hlu,
    hasMonomialCornerWeights_iff_hasMultilinCornerWeights]

end MultilinearCornerDual

/-! ### Section 3.3: Zero-Slice Inclusion vs Solution-Set Convex Hull -/

section ZeroSliceInclusion

/-- Inclusion of the convex hull of the zero-level set into `convexHull ℝ (boundedGraph ...) ∩
{p | p.2 = 0}`. -/
theorem convexHull_zeroSlice_subset_convexHull_boundedGraph_inter
    {V T : Type*} [Fintype T] (a : T → ℝ) (J : T → Finset V) (l u : V → ℝ) :
    convexHull ℝ {p : (V → ℝ) × ℝ | p.1 ∈ Set.Icc l u ∧ multilinEval a J p.1 = 0 ∧ p.2 = 0} ⊆
      convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (multilinEval a J)) ∩ {p | p.2 = 0} := by
  refine Set.subset_inter
    (convexHull_mono fun p hp ↦ (Convex.mem_boundedGraph_iff).mpr ⟨hp.1, hp.2.2.trans hp.2.1.symm⟩)
    (convexHull_min (fun _ hp ↦ hp.2.2) (convex_iff_add_mem.mpr fun p hp q hq c₁ c₂ _ _ _ ↦ ?_))
  simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
  rw [hp, hq, mul_zero, mul_zero, add_zero]

/-- Strict separation counterexample: for `Φ(u) = u₀ u₁ + u₁ u₂ - u₂ u₀` on `[0, 1]³`, the
zero-slice convex-hull inclusion is strict. -/
theorem exists_zeroSlice_ssubset_convexHull_boundedGraph :
    ∃ (a : Fin 3 → ℝ) (J : Fin 3 → Finset (Fin 3)) (l u : Fin 3 → ℝ),
      (∀ i, l i ≤ u i) ∧
      convexHull ℝ {p : (Fin 3 → ℝ) × ℝ |
          p.1 ∈ Set.Icc l u ∧ multilinEval a J p.1 = 0 ∧ p.2 = 0} ⊂
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (multilinEval a J)) ∩
          {p | p.2 = 0} := by
  let a : Fin 3 → ℝ := ![1, 1, -1]; let J : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2, 0}]
  let l : Fin 3 → ℝ := 0; let u : Fin 3 → ℝ := 1
  have hΦ_eq : ∀ x : Fin 3 → ℝ, multilinEval a J x = x 0 * x 1 + x 1 * x 2 - x 2 * x 0 := fun x ↦ by
    simp [multilinEval, Fin.sum_univ_three, a, J]; ring
  let S₀ : Set ((Fin 3 → ℝ) × ℝ) :=
    {p | p.1 ∈ Set.Icc l u ∧ multilinEval a J p.1 = 0 ∧ p.2 = 0}
  refine ⟨a, J, l, u, fun _ ↦ zero_le_one, Set.ssubset_iff_subset_ne.mpr
    ⟨convexHull_zeroSlice_subset_convexHull_boundedGraph_inter a J l u, fun heq ↦ ?_⟩⟩
  let u₁ : Fin 3 → ℝ := ![1, 0, 1]; let u₂ : Fin 3 → ℝ := ![1, 1, 0]
  let p_star : (Fin 3 → ℝ) × ℝ := (fun i : Fin 3 ↦ if i = 0 then 1 else 1 / 2, 0)
  have hp_rhs : p_star ∈
      convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (multilinEval a J)) ∩ {p | p.2 = 0} := by
    refine ⟨?_, rfl⟩
    rw [← show (1 / 2 : ℝ) • (u₁, (-1 : ℝ)) + (1 / 2 : ℝ) • (u₂, (1 : ℝ)) = p_star from
      Prod.ext (funext fun i ↦ by fin_cases i <;> norm_num [u₁, u₂, p_star]) (by norm_num)]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff (S := Set.Icc l u)
        (f := multilinEval a J)).mpr ⟨⟨fun i ↦ by fin_cases i <;> norm_num [l, u₁],
          fun i ↦ by fin_cases i <;> norm_num [u, u₁]⟩, by rw [hΦ_eq]; norm_num [u₁]⟩))
      (subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff (S := Set.Icc l u)
        (f := multilinEval a J)).mpr ⟨⟨fun i ↦ by fin_cases i <;> norm_num [l, u₂],
          fun i ↦ by fin_cases i <;> norm_num [u, u₂]⟩, by rw [hΦ_eq]; norm_num [u₂]⟩))
      (by norm_num) (by norm_num) (by norm_num)
  let H : Set ((Fin 3 → ℝ) × ℝ) := {p | 0 ≤ 9 * (1 - p.1 0) + 4 * p.1 2 + 1 - 9 * p.1 1}
  have hH_conv : Convex ℝ H := fun p hp q hq c₁ c₂ _ _ hsum ↦ by
    change 0 ≤ 9 * (1 - p.1 0) + 4 * p.1 2 + 1 - 9 * p.1 1 at hp
    change 0 ≤ 9 * (1 - q.1 0) + 4 * q.1 2 + 1 - 9 * q.1 1 at hq
    change 0 ≤ 9 * (1 - (c₁ * p.1 0 + c₂ * q.1 0)) + 4 * (c₁ * p.1 2 + c₂ * q.1 2) + 1 -
      9 * (c₁ * p.1 1 + c₂ * q.1 1); nlinarith [hsum.symm]
  have hS₀_sub : S₀ ⊆ H := by
    rintro ⟨x, _⟩ ⟨⟨hx0, hx1⟩, hΦ0, _⟩
    change 0 ≤ 9 * (1 - x 0) + 4 * x 2 + 1 - 9 * x 1
    have h00 : 0 ≤ x 0 := by simpa [l] using hx0 0
    have h01 : x 0 ≤ 1 := by simpa [u] using hx1 0
    have h11 : x 1 ≤ 1 := by simpa [u] using hx1 1
    have h20 : 0 ≤ x 2 := by simpa [l] using hx0 2
    dsimp only at hΦ0; rw [hΦ_eq] at hΦ0
    rcases eq_or_lt_of_le (add_nonneg h00 h20) with hsum0 | hsum_pos
    · have : x 0 = 0 := by linarith
      have : x 2 = 0 := by linarith
      linarith
    · have hid : (x 0 + x 2) * (9 * (1 - x 0) + 4 * x 2 + 1 - 9 * x 1) =
          (2 * x 2 - x 0) ^ 2 + 10 * x 0 * (1 - x 0) + 10 * x 2 * (1 - x 0) := by
        linarith [show (x 0 + x 2) * (9 * (1 - x 0) + 4 * x 2 + 1 - 9 * x 1) -
            ((2 * x 2 - x 0) ^ 2 + 10 * x 0 * (1 - x 0) + 10 * x 2 * (1 - x 0)) =
            -9 * (x 0 * x 1 + x 1 * x 2 - x 2 * x 0) by ring]
      have h1m : 0 ≤ 1 - x 0 := by linarith
      exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hsum_pos
  have hp_in_H : p_star ∈ H := convexHull_min hS₀_sub hH_conv (heq ▸ hp_rhs)
  change 0 ≤ 9 * (1 - p_star.1 0) + 4 * p_star.1 2 + 1 - 9 * p_star.1 1 at hp_in_H
  norm_num [p_star] at hp_in_H

end ZeroSliceInclusion

/-! ### Section 3.4: Rikun's Theorem, Dual Extended Formulation, Repairs, and Erratum -/

section RikunAndProp4

section SimplexDual

variable {E₀ : Type*} {ι : Type*} [Fintype ι] {E : ι → Type*} {m : ℕ}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Rikun's separable convex-envelope theorem on polytope blocks over a simplex. -/
theorem rikun_simplex_convexEnvelope_sum
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)} (hP : ∀ i, Convex.IsPolytope (P i))
    {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    {x₀ : E₀} (hx₀ : x₀ ∈ s.closedInterior) {x : ∀ i, E i} (hx : x ∈ Set.univ.pi P) :
    Convex.convexEnvelopeOf (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i)) (x₀, x) =
      ∑ i, Convex.convexEnvelopeOf (s.closedInterior ×ˢ P i) (ω i) (x₀, x i) :=
  Convex.convexEnvelopeOf_sum_eq_of_simplex_isPolytope s hP hcont hconc hx₀ hx

/-- Bounded-graph convex-hull decomposition over a simplex with polytope blocks. -/
theorem rikun_simplex_polytope_boundedGraph_hull
    (s : Affine.Simplex ℝ E₀ m) {P : ∀ i, Set (E i)} (hP : ∀ i, Convex.IsPolytope (P i))
    {ω : ∀ i, E₀ × E i → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ P i))
    (hconc : ∀ i, ∀ yᵢ ∈ P i, ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    (hconv : ∀ i, ∀ yᵢ ∈ P i, ConvexOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ))) :
    convexHull ℝ (Convex.boundedGraph (s.closedInterior ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i))) =
      {p | p.1.1 ∈ s.closedInterior ∧ p.1.2 ∈ Set.univ.pi P ∧
        ∃ w : ι → ℝ, p.2 = ∑ i, w i ∧
          ∀ i, ((p.1.1, p.1.2 i), w i) ∈
            convexHull ℝ (Convex.boundedGraph (s.closedInterior ×ˢ P i) (ω i))} :=
  Convex.convexHull_boundedGraph_sum_eq_of_simplex_affine s
    (fun i ↦ (hP i).isCompact) (fun i ↦ (hP i).convex) hcont hconc hconv

end SimplexDual

private lemma sum_eq_of_concave_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {f : E → ℝ} (hconc : ConcaveOn ℝ S f) (hconv : ConvexOn ℝ S f)
    {ι : Type*} (t : Finset ι) {w : ι → ℝ} {p : ι → E}
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ S) :
    ∑ i ∈ t, w i * f (p i) = f (∑ i ∈ t, w i • p i) :=
  le_antisymm (by simpa [smul_eq_mul] using hconc.le_map_sum hw hsum hp)
    (by simpa [smul_eq_mul] using hconv.map_sum_le hw hsum hp)

private lemma sum_prod_boxCorner_eval_eq_of_coordAffine {V : Type*} [Fintype V] [DecidableEq V]
    {l u x : V → ℝ} (hx : x ∈ Set.Icc l u) {g : (V → ℝ) → ℝ}
    (hg : ∀ y₀ ∈ Set.Icc l u, ∀ y₁ ∈ Set.Icc l u, (∃ j : V, ∀ k, k ≠ j → y₀ k = y₁ k) →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ g ((1 - t) • y₀ + t • y₁)) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ g ((1 - t) • y₀ + t • y₁))) :
    let θ : V → ℝ := fun i ↦ if l i = u i then 0 else (x i - l i) / (u i - l i)
    let ν : (V → Bool) → ℝ := fun w ↦ ∏ i, (if w i then θ i else 1 - θ i)
    ∑ w : V → Bool, ν w * g (boxCorner l u w) = g x := by
  intro θ ν
  have hθ := fun i ↦ box_theta_props (hx.1 i) (hx.2 i)
  have hlu : ∀ i, l i ≤ u i := fun i ↦ (hx.1 i).trans (hx.2 i)
  have hstep : ∀ S : Finset V,
      ∑ w : V → Bool, ν w * g (fun i ↦ if i ∈ S then boxCorner l u w i else x i) = g x := by
    intro S; induction S using Finset.induction with
    | empty =>
      have hν : ∑ w : V → Bool, ν w = 1 := by simpa using (sum_prod_mul_prod_boxCorner hx).2 ∅
      simp [← Finset.sum_mul, hν]
    | @insert j S hj ih =>
      let e : (V → Bool) ≃ Bool × ({i : V // i ≠ j} → Bool) :=
        { toFun := fun w ↦ (w j, fun i ↦ w i.1)
          invFun := fun bw i ↦ if h : i = j then bw.1 else bw.2 ⟨i, h⟩
          left_inv := fun w ↦ funext fun i ↦ by by_cases h : i = j <;> simp [h]
          right_inv := fun ⟨b, w'⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
      let base : ({i : V // i ≠ j} → Bool) → (V → ℝ) := fun w' i ↦
        if i ∈ S then (if h : i = j then x i else if w' ⟨i, h⟩ then u i else l i) else x i
      have hbase_mem (w' : {i : V // i ≠ j} → Bool) : base w' ∈ Set.Icc l u :=
        ⟨fun i ↦ by dsimp [base]; split_ifs <;> first | exact hx.1 i | exact hlu i | exact le_rfl,
         fun i ↦ by dsimp [base]; split_ifs <;> first | exact hx.2 i | exact hlu i | exact le_rfl⟩
      let ν' : ({i : V // i ≠ j} → Bool) → ℝ := fun w' ↦
        ∏ i ∈ Finset.univ.erase j, if h : i = j then 1 else (if w' ⟨i, h⟩ then θ i else 1 - θ i)
      have hν_split (b : Bool) (w' : {i : V // i ≠ j} → Bool) :
          ν (e.symm (b, w')) = (if b then θ j else 1 - θ j) * ν' w' := by
        dsimp only [ν]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact congrArg₂ (· * ·) (by simp [e])
          (Finset.prod_congr rfl fun i hi ↦ by simp [e, Finset.ne_of_mem_erase hi])
      have haff (w' : {i : V // i ≠ j} → Bool) :
          (1 - θ j) * g (Function.update (base w') j (l j)) +
            θ j * g (Function.update (base w') j (u j)) = g (base w') := by
        let y₀ := Function.update (base w') j (l j)
        let y₁ := Function.update (base w') j (u j)
        have hseg := hg y₀
          ⟨fun i ↦ by by_cases h : i = j <;> simp [y₀, h, (hbase_mem w').1 i],
           fun i ↦ by by_cases h : i = j <;> simp [y₀, h, hlu j, (hbase_mem w').2 i]⟩
          y₁ ⟨fun i ↦ by by_cases h : i = j <;> simp [y₁, h, hlu j, (hbase_mem w').1 i],
              fun i ↦ by by_cases h : i = j <;> simp [y₁, h, (hbase_mem w').2 i]⟩
          ⟨j, fun k hk ↦ by simp [y₀, y₁, hk]⟩
        have hcomb : (1 - θ j) • y₀ + θ j • y₁ = base w' := funext fun k ↦ by
          by_cases hk : k = j
          · rw [hk]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀, y₁,
              Function.update_self, base, hj, ↓reduceIte]; exact (hθ j).2.2
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀, y₁,
              Function.update_of_ne hk]; ring
        simpa [Fin.sum_univ_two, hcomb] using sum_eq_of_concave_convex hseg.1 hseg.2 Finset.univ
          (w := ![1 - θ j, θ j]) (p := ![0, 1])
          (fun r _ ↦ by fin_cases r <;> [exact sub_nonneg.mpr (hθ j).2.1; exact (hθ j).1])
          (by simp [Fin.sum_univ_two]) (fun r _ ↦ by fin_cases r <;> simp)
      have hupd (w' b) :
          (fun i ↦ if i ∈ insert j S then boxCorner l u (e.symm (b, w')) i else x i) =
            Function.update (base w') j (if b then u j else l j) := by
        ext i; by_cases hij : i = j <;> simp [e, hij, base]
      have hbase_eq (w' b) :
          (fun i ↦ if i ∈ S then boxCorner l u (e.symm (b, w')) i else x i) = base w' := by
        ext i; by_cases hi : i ∈ S
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [e, hi, hij, base]
        · simp [hi, base]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      trans ∑ w' : {i : V // i ≠ j} → Bool, ν' w' * g (base w')
      · refine Finset.sum_congr rfl fun w' _ ↦ ?_
        simp only [Fintype.sum_bool, hν_split, hupd, ↓reduceIte, Bool.false_eq_true]
        rw [← haff w']; ring
      · rw [← ih, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ ↦ ?_
        simp only [Fintype.sum_bool, hν_split, hbase_eq, ↓reduceIte, Bool.false_eq_true]; ring
  simpa only [Finset.mem_univ, ↓reduceIte] using hstep Finset.univ

private lemma mem_convexHull_boundedGraph_simplex_box_iff
    {E₀ V : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [Fintype V] [DecidableEq V] {m : ℕ} (s : Affine.Simplex ℝ E₀ m)
    {l u : V → ℝ} (hlu : ∀ j, l j ≤ u j) {ω : E₀ × (V → ℝ) → ℝ}
    (hconc₀ : ∀ y ∈ Set.Icc l u, ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω (x₀, y)))
    (hconv₀ : ∀ y ∈ Set.Icc l u, ConvexOn ℝ s.closedInterior (fun x₀ ↦ ω (x₀, y)))
    (haff_y : ∀ x₀ ∈ s.closedInterior, ∀ y₀ ∈ Set.Icc l u, ∀ y₁ ∈ Set.Icc l u,
      (∃ j : V, ∀ k, k ≠ j → y₀ k = y₁ k) →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ ω (x₀, (1 - t) • y₀ + t • y₁)) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ ω (x₀, (1 - t) • y₀ + t • y₁)))
    {x₀ : E₀} {y : V → ℝ} {w : ℝ} :
    ((x₀, y), w) ∈
        convexHull ℝ (Convex.boundedGraph (s.closedInterior ×ˢ Set.Icc l u) ω) ↔
      x₀ ∈ s.closedInterior ∧ y ∈ Set.Icc l u ∧
      ∃ lam : Fin (m + 1) × (V → Bool) → ℝ,
        (∀ rv, 0 ≤ lam rv) ∧ (∑ rv, lam rv = 1) ∧
        (∑ rv, lam rv • s.points rv.1 = x₀) ∧
        (∑ rv, lam rv • boxCorner l u rv.2 = y) ∧
        (∑ rv, lam rv * ω (s.points rv.1, boxCorner l u rv.2) = w) := by
  let vPt : Fin (m + 1) × (V → Bool) → (E₀ × (V → ℝ)) × ℝ := fun rv ↦
    ((s.points rv.1, boxCorner l u rv.2), ω (s.points rv.1, boxCorner l u rv.2))
  have hhull_eq : convexHull ℝ (Convex.boundedGraph (s.closedInterior ×ˢ Set.Icc l u) ω) =
      convexHull ℝ (Set.range vPt) := by
    refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · rintro ⟨⟨u₀, y₀⟩, val⟩ hmem
      obtain ⟨⟨hu₀, hy₀⟩, hval⟩ := (Convex.mem_boundedGraph_iff).mp hmem
      change u₀ ∈ s.closedInterior at hu₀; change y₀ ∈ Set.Icc l u at hy₀
      change val = ω (u₀, y₀) at hval; subst hval
      obtain ⟨μ, ⟨hμ_nn, hμ_sum, hμ_comb⟩, _⟩ :=
        Convex.existsUnique_barycentric_closedInterior s hu₀
      let θ : V → ℝ := fun j ↦ if l j = u j then 0 else (y₀ j - l j) / (u j - l j)
      let ν : (V → Bool) → ℝ := fun v ↦ ∏ j, (if v j then θ j else 1 - θ j)
      obtain ⟨hν_nn, hν_prod⟩ := sum_prod_mul_prod_boxCorner hy₀
      have hν_sum : ∑ v : V → Bool, ν v = 1 := by simpa using hν_prod ∅
      have hν_y : ∑ v : V → Bool, ν v • boxCorner l u v = y₀ := by
        ext j; rw [Finset.sum_apply]; simpa [smul_eq_mul] using hν_prod {j}
      let lam : Fin (m + 1) × (V → Bool) → ℝ := fun rv ↦ μ rv.1 * ν rv.2
      have hlam_sum : ∑ rv, lam rv = 1 := by
        rw [Fintype.sum_prod_type]; simp_rw [lam, ← Finset.mul_sum, hν_sum, mul_one, hμ_sum]
      have hlam_u₀ : ∑ rv, lam rv • s.points rv.1 = u₀ := by
        rw [Fintype.sum_prod_type]
        simp_rw [lam, mul_comm (μ _) (ν _), mul_smul, ← Finset.sum_smul, hν_sum, one_smul]
        exact hμ_comb
      have hlam_y : ∑ rv, lam rv • boxCorner l u rv.2 = y₀ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [lam, mul_smul, ← Finset.sum_smul, hμ_sum, one_smul]; exact hν_y
      have hlam_val : ∑ rv, lam rv * ω (s.points rv.1, boxCorner l u rv.2) = ω (u₀, y₀) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hstep₁ (v : V → Bool) :
            ∑ r : Fin (m + 1), lam (r, v) * ω (s.points r, boxCorner l u v) =
              ν v * ω (u₀, boxCorner l u v) := by
          have hsum_r := sum_eq_of_concave_convex
            (hconc₀ (boxCorner l u v) (boxCorner_mem_Icc hlu v))
            (hconv₀ (boxCorner l u v) (boxCorner_mem_Icc hlu v))
            Finset.univ (fun r _ ↦ hμ_nn r) hμ_sum (fun r _ ↦ s.point_mem_closedInterior r)
          rw [hμ_comb] at hsum_r; rw [← hsum_r, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by dsimp [lam]; ring
        simp_rw [hstep₁]
        exact sum_prod_boxCorner_eval_eq_of_coordAffine (g := fun y ↦ ω (u₀, y)) hy₀ (haff_y u₀ hu₀)
      have hcomb : ∑ rv, lam rv • vPt rv = ((u₀, y₀), ω (u₀, y₀)) :=
        Prod.ext (Prod.ext (by rw [Prod.fst_sum, Prod.fst_sum]; simpa [vPt] using hlam_u₀)
          (by rw [Prod.fst_sum, Prod.snd_sum]; simpa [vPt] using hlam_y))
          (by rw [Prod.snd_sum]; simpa [vPt, smul_eq_mul] using hlam_val)
      rw [← hcomb]; exact (convex_convexHull ℝ _).sum_mem
        (fun rv _ ↦ mul_nonneg (hμ_nn rv.1) (hν_nn rv.2)) hlam_sum
        (fun rv _ ↦ subset_convexHull ℝ _ ⟨rv, rfl⟩)
    · rintro _ ⟨rv, rfl⟩; exact (Convex.mem_boundedGraph_iff).mpr
        ⟨⟨s.point_mem_closedInterior rv.1, boxCorner_mem_Icc hlu rv.2⟩, rfl⟩
  refine ⟨fun hp ↦ ?_, fun ⟨_, _, lam, hlam_nn, hlam_sum, hlam_x₀, hlam_y, hlam_w⟩ ↦ ?_⟩
  · have hmem : (x₀, y) ∈ s.closedInterior ×ˢ Set.Icc l u := convexHull_min
      (fun (p : (E₀ × (V → ℝ)) × ℝ) h ↦
        ((Convex.mem_boundedGraph_iff (S := s.closedInterior ×ˢ Set.Icc l u)
          (f := ω)).mp h).1)
      (((Convex.convex_closedInterior s).prod (convex_Icc l u)).linear_preimage
        (LinearMap.fst ℝ (E₀ × (V → ℝ)) ℝ)) hp
    obtain ⟨lam, hlam_nn, hlam_sum, hlam_comb⟩ :=
      exists_weights_of_mem_convexHull_range vPt (hhull_eq ▸ hp)
    exact ⟨hmem.1, hmem.2, lam, hlam_nn, hlam_sum,
      by simpa [vPt, Prod.fst_sum] using congrArg (fun p ↦ p.1.1) hlam_comb,
      by simpa [vPt, Prod.fst_sum, Prod.snd_sum] using congrArg (fun p ↦ p.1.2) hlam_comb,
      by simpa [vPt, Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hlam_comb⟩
  · rw [hhull_eq]
    have hcomb : ∑ rv, lam rv • vPt rv = ((x₀, y), w) :=
      Prod.ext (Prod.ext (by rw [Prod.fst_sum, Prod.fst_sum]; simpa [vPt] using hlam_x₀)
        (by rw [Prod.fst_sum, Prod.snd_sum]; simpa [vPt] using hlam_y))
        (by rw [Prod.snd_sum]; simpa [vPt, smul_eq_mul] using hlam_w)
    rw [← hcomb]; exact (convex_convexHull ℝ _).sum_mem (fun rv _ ↦ hlam_nn rv) hlam_sum
      (fun rv _ ↦ subset_convexHull ℝ _ ⟨rv, rfl⟩)

/-- Extended vertex-weight dual formulation over a simplex with hyperbox blocks. -/
theorem mem_convexHull_boundedGraph_sum_simplex_iff_exists_vertexWeights
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {m : ℕ} (s : Affine.Simplex ℝ E₀ m)
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    {l u : ∀ i, V i → ℝ} (hlu : ∀ i j, l i j ≤ u i j)
    {ω : ∀ i, E₀ × (V i → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (s.closedInterior ×ˢ Set.Icc (l i) (u i)))
    (hconc₀ : ∀ i, ∀ yᵢ ∈ Set.Icc (l i) (u i),
      ConcaveOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    (hconv₀ : ∀ i, ∀ yᵢ ∈ Set.Icc (l i) (u i),
      ConvexOn ℝ s.closedInterior (fun x₀ ↦ ω i (x₀, yᵢ)))
    (haff_y : ∀ i, ∀ x₀ ∈ s.closedInterior, ∀ y₀ ∈ Set.Icc (l i) (u i),
      ∀ y₁ ∈ Set.Icc (l i) (u i), (∃ j : V i, ∀ k, k ≠ j → y₀ k = y₁ k) →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ ω i (x₀, (1 - t) • y₀ + t • y₁)) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ ω i (x₀, (1 - t) • y₀ + t • y₁)))
    {x₀ : E₀} {x : ∀ i, V i → ℝ} {z : ℝ} :
    ((x₀, x), z) ∈
        convexHull ℝ (Convex.boundedGraph
          (s.closedInterior ×ˢ Set.univ.pi (fun i ↦ Set.Icc (l i) (u i)))
          (fun p ↦ ∑ i, ω i (p.1, p.2 i))) ↔
      x₀ ∈ s.closedInterior ∧ ∃ w : ι → ℝ, z = ∑ i, w i ∧
        ∀ i, ∃ lam : Fin (m + 1) × (V i → Bool) → ℝ,
          (∀ rv, 0 ≤ lam rv) ∧ (∑ᶠ rv, lam rv = 1) ∧
          (∑ᶠ rv, lam rv • s.points rv.1 = x₀) ∧
          (∑ᶠ rv, lam rv • boxCorner (l i) (u i) rv.2 = x i) ∧
          (∑ᶠ rv, lam rv * ω i (s.points rv.1, boxCorner (l i) (u i) rv.2) = w i) := by
  classical
  let _instF : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  have hrik := Convex.convexHull_boundedGraph_sum_eq_of_simplex_affine s
    (fun _ ↦ isCompact_Icc) (fun _ ↦ convex_Icc _ _) hcont hconc₀ hconv₀
  rw [Set.ext_iff.mp hrik ((x₀, x), z)]; simp only [Set.mem_ofPred_eq]
  have hblk (i : ι) (wi : ℝ) := mem_convexHull_boundedGraph_simplex_box_iff s (hlu i)
    (hconc₀ i) (hconv₀ i) (haff_y i) (x₀ := x₀) (y := x i) (w := wi)
  refine ⟨fun ⟨hx₀, _, w, hzw, hw⟩ ↦ ⟨hx₀, w, hzw, fun i ↦ ?_⟩,
    fun ⟨hx₀, w, hzw, hlam⟩ ↦ ?_⟩
  · obtain ⟨_, _, lam, h0, h1, hx0, hxi, hwi⟩ := (hblk i (w i)).mp (hw i)
    exact ⟨lam, h0, by simpa [finsum_eq_sum_of_fintype] using h1,
      by simpa [finsum_eq_sum_of_fintype] using hx0,
      by simpa [finsum_eq_sum_of_fintype] using hxi,
      by simpa [finsum_eq_sum_of_fintype] using hwi⟩
  · have hx : x ∈ Set.univ.pi (fun i ↦ Set.Icc (l i) (u i)) := fun i _ ↦ by
      obtain ⟨lam, h0, h1, _, hxi, _⟩ := hlam i
      rw [finsum_eq_sum_of_fintype] at h1 hxi; rw [← hxi]
      exact (convex_Icc (l i) (u i)).sum_mem (fun rv _ ↦ h0 rv) h1
        (fun rv _ ↦ boxCorner_mem_Icc (hlu i) rv.2)
    refine ⟨hx₀, hx, w, hzw, fun i ↦ (hblk i (w i)).mpr ⟨hx₀, hx i (Set.mem_univ i), ?_⟩⟩
    obtain ⟨lam, h0, h1, hx0, hxi, hwi⟩ := hlam i
    simp only [finsum_eq_sum_of_fintype] at h1 hx0 hxi hwi
    exact ⟨lam, h0, h1, hx0, hxi, hwi⟩

/-! #### Repairs and Literal Counterexample to Proposition 4 -/

section Prop4RepairsAndCounterexample

/-- Disjoint-block (`n₀ = 0`) repair of graph-hull additivity on a hyperbox. -/
theorem hyperbox_disjoint_convexHull_boundedGraph_sum_eq
    {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    (l u : ∀ i, V i → ℝ) {f : ∀ i, (V i → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (f i) (Set.Icc (l i) (u i))) :
    convexHull ℝ (Convex.boundedGraph (Set.univ.pi (fun i ↦ Set.Icc (l i) (u i)))
        (fun x ↦ ∑ i, f i (x i))) =
      {p | p.1 ∈ Set.univ.pi (fun i ↦ Set.Icc (l i) (u i)) ∧
        ∃ w : ι → ℝ, p.2 = ∑ i, w i ∧
          ∀ i, (p.1 i, w i) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc (l i) (u i)) (f i))} :=
  let _instF : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  Convex.convexHull_boundedGraph_sum_eq_of_pi (fun _ ↦ isCompact_Icc) (fun _ ↦ convex_Icc _ _) hcont

/-- Single-shared-variable (`n₀ = 1`) repair of graph-hull additivity on a hyperbox. -/
theorem hyperbox_singleShared_convexHull_boundedGraph_sum_eq
    {l₀ u₀ : ℝ} (hl₀ : l₀ ≤ u₀) {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Finite (V i)] (l u : ∀ i, V i → ℝ)
    {ω : ∀ i, ℝ × (V i → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (ω i) (Set.Icc l₀ u₀ ×ˢ Set.Icc (l i) (u i)))
    (hconc : ∀ i, ∀ yᵢ ∈ Set.Icc (l i) (u i), ConcaveOn ℝ (Set.Icc l₀ u₀) (fun x₀ ↦ ω i (x₀, yᵢ)))
    (hconv : ∀ i, ∀ yᵢ ∈ Set.Icc (l i) (u i), ConvexOn ℝ (Set.Icc l₀ u₀) (fun x₀ ↦ ω i (x₀, yᵢ))) :
    convexHull ℝ (Convex.boundedGraph
        (Set.Icc l₀ u₀ ×ˢ Set.univ.pi (fun i ↦ Set.Icc (l i) (u i)))
        (fun z ↦ ∑ i, ω i (z.1, z.2 i))) =
      {p | p.1.1 ∈ Set.Icc l₀ u₀ ∧ p.1.2 ∈ Set.univ.pi (fun i ↦ Set.Icc (l i) (u i)) ∧
        ∃ w : ι → ℝ, p.2 = ∑ i, w i ∧
          ∀ i, ((p.1.1, p.1.2 i), w i) ∈
            convexHull ℝ (Convex.boundedGraph (Set.Icc l₀ u₀ ×ˢ Set.Icc (l i) (u i)) (ω i))} :=
  let _instF : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  Convex.convexHull_boundedGraph_sum_eq_of_Icc_affine hl₀
    (fun _ ↦ isCompact_Icc) (fun _ ↦ convex_Icc _ _) hcont hconc hconv

private lemma convexEnvelopeOf_comp_linearEquiv {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (S : Set E₂) (g : E₂ → ℝ) (z : E₁) :
    Convex.convexEnvelopeOf (e ⁻¹' S) (g ∘ e) z = Convex.convexEnvelopeOf S g (e z) := by
  have himg : e.toLinearMap '' (e ⁻¹' S) = S := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simp [hy], by simp⟩⟩
  have hpre_hull : convexHull ℝ (e ⁻¹' S) = e ⁻¹' convexHull ℝ S := by
    have himg_hull : e.toLinearMap '' convexHull ℝ (e ⁻¹' S) = convexHull ℝ S := by
      rw [LinearMap.image_convexHull, himg]
    ext x; rw [Set.mem_preimage, ← himg_hull]; simp
  have hpre_symm : e.symm ⁻¹' convexHull ℝ (e ⁻¹' S) = convexHull ℝ S := by
    rw [hpre_hull]; ext y; simp
  have hs_eq : {y : ℝ | ∃ k, Convex.IsConvexMinorantOf (e ⁻¹' S) (g ∘ e) k ∧ k z = y} =
      {y : ℝ | ∃ h, Convex.IsConvexMinorantOf S g h ∧ h (e z) = y} := by
    ext y; constructor
    · rintro ⟨k, ⟨hk_conv, hk_le⟩, hkz⟩
      exact ⟨k ∘ e.symm, ⟨hpre_symm ▸ hk_conv.comp_linearMap e.symm.toLinearMap,
        fun w hw ↦ (hk_le (e.symm w) (by simp [hw])).trans_eq (by simp)⟩, by simpa using hkz⟩
    · rintro ⟨h, ⟨hh_conv, hh_le⟩, hhz⟩
      exact ⟨h ∘ e, ⟨hpre_hull ▸ hh_conv.comp_linearMap e.toLinearMap, fun x hx ↦ hh_le (e x) hx⟩,
        hhz⟩
  rw [Convex.convexEnvelopeOf_def, Convex.convexEnvelopeOf_def, hs_eq]

private noncomputable def coordPairEquiv {ι : Type*} (E : ι → Type*)
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] :
    ((ι → ℝ) × (∀ j, E j)) ≃ₗ[ℝ] (∀ j, ℝ × E j) where
  toFun p j := (p.1 j, p.2 j)
  invFun q := (fun j ↦ (q j).1, fun j ↦ (q j).2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv _ := rfl

private lemma coordPairEquiv_preimage {ι : Type*} {E : ι → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] (l₀ u₀ : ι → ℝ) (P : ∀ j, Set (E j)) :
    (coordPairEquiv E) ⁻¹' Set.univ.pi (fun j ↦ Set.Icc (l₀ j) (u₀ j) ×ˢ P j) =
      Set.Icc l₀ u₀ ×ˢ Set.univ.pi P := by
  ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_prod, Set.mem_Icc, coordPairEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun h ↦ ⟨⟨fun j ↦ (h j).1.1, fun j ↦ (h j).1.2⟩, fun j ↦ (h j).2⟩,
    fun ⟨⟨h1, h2⟩, hv⟩ j ↦ ⟨⟨h1 j, h2 j⟩, hv j⟩⟩

/-- Coordinate-disjoint hypercube repair for convex envelopes. -/
theorem hyperbox_coordDisjoint_convexEnvelopeOf_sum_eq
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
    (l₀ u₀ : ι → ℝ) {P : ∀ j, Set (E j)}
    (hP_comp : ∀ j, IsCompact (P j)) (hP_conv : ∀ j, Convex ℝ (P j))
    {ω : ∀ j, ℝ × E j → ℝ} (hcont : ∀ j, ContinuousOn (ω j) (Set.Icc (l₀ j) (u₀ j) ×ˢ P j))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Set.Icc l₀ u₀) {y : ∀ j, E j} (hy : y ∈ Set.univ.pi P) :
    Convex.convexEnvelopeOf (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ j, ω j (z.1 j, z.2 j)) (x₀, y) =
      ∑ j, Convex.convexEnvelopeOf (Set.Icc (l₀ j) (u₀ j) ×ˢ P j) (ω j) (x₀ j, y j) := by
  let e := coordPairEquiv E
  let Q : ∀ j, Set (ℝ × E j) := fun j ↦ Set.Icc (l₀ j) (u₀ j) ×ˢ P j
  have hpre := coordPairEquiv_preimage l₀ u₀ P
  have he_mem : e (x₀, y) ∈ Set.univ.pi Q := by rw [← Set.mem_preimage, hpre]; exact ⟨hx₀, hy⟩
  rw [← hpre]; change Convex.convexEnvelopeOf (e ⁻¹' Set.univ.pi Q)
      ((fun q : ∀ j, ℝ × E j ↦ ∑ j, ω j (q j)) ∘ e) (x₀, y) = _
  rw [convexEnvelopeOf_comp_linearEquiv e (Set.univ.pi Q) _ (x₀, y)]
  exact Convex.convexEnvelopeOf_sum_eq_of_pi
    (fun j ↦ isCompact_Icc.prod (hP_comp j)) (fun j ↦ (convex_Icc _ _).prod (hP_conv j))
    hcont he_mem

/-- Coordinate-disjoint hypercube repair for bounded-graph convex hulls. -/
theorem hyperbox_coordDisjoint_convexHull_boundedGraph_sum_eq
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
    (l₀ u₀ : ι → ℝ) {P : ∀ j, Set (E j)}
    (hP_comp : ∀ j, IsCompact (P j)) (hP_conv : ∀ j, Convex ℝ (P j))
    {ω : ∀ j, ℝ × E j → ℝ} (hcont : ∀ j, ContinuousOn (ω j) (Set.Icc (l₀ j) (u₀ j) ×ˢ P j)) :
    convexHull ℝ (Convex.boundedGraph (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ j, ω j (z.1 j, z.2 j))) =
      {p | p.1.1 ∈ Set.Icc l₀ u₀ ∧ p.1.2 ∈ Set.univ.pi P ∧
        ∃ w : ι → ℝ, p.2 = ∑ j, w j ∧
          ∀ j, ((p.1.1 j, p.1.2 j), w j) ∈
            convexHull ℝ (Convex.boundedGraph (Set.Icc (l₀ j) (u₀ j) ×ˢ P j) (ω j))} := by
  let e := coordPairEquiv E; let eP := e.prodCongr (LinearEquiv.refl ℝ ℝ)
  have hpre := coordPairEquiv_preimage l₀ u₀ P
  have himg : eP.toLinearMap '' Convex.boundedGraph (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
      (fun z ↦ ∑ j, ω j (z.1 j, z.2 j)) =
      Convex.boundedGraph (Set.univ.pi fun j ↦ Set.Icc (l₀ j) (u₀ j) ×ˢ P j)
        (fun q ↦ ∑ j, ω j (q j)) := by
    ext ⟨q, t⟩; constructor
    · rintro ⟨⟨z, s⟩, hzs, hzs_eq⟩
      rw [← hzs_eq, Convex.mem_boundedGraph_iff]; rw [Convex.mem_boundedGraph_iff] at hzs
      exact ⟨by change e z ∈ _; rw [← Set.mem_preimage, hpre]; exact hzs.1, hzs.2⟩
    · intro hq; rw [Convex.mem_boundedGraph_iff] at hq
      refine ⟨(e.symm q, t), (Convex.mem_boundedGraph_iff).mpr
        ⟨by rw [← hpre]; simpa [e, coordPairEquiv] using hq.1,
         by simpa [e, coordPairEquiv] using hq.2⟩, by simp [eP]⟩
  have hhull_img : eP.toLinearMap '' convexHull ℝ (Convex.boundedGraph
      (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P) (fun z ↦ ∑ j, ω j (z.1 j, z.2 j))) =
      convexHull ℝ (Convex.boundedGraph (Set.univ.pi fun j ↦ Set.Icc (l₀ j) (u₀ j) ×ˢ P j)
        (fun q ↦ ∑ j, ω j (q j))) := by rw [LinearMap.image_convexHull, himg]
  ext p
  have heq : p ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc l₀ u₀ ×ˢ Set.univ.pi P)
      (fun z ↦ ∑ j, ω j (z.1 j, z.2 j))) ↔
      eP p ∈ convexHull ℝ (Convex.boundedGraph (Set.univ.pi fun j ↦ Set.Icc (l₀ j) (u₀ j) ×ˢ P j)
        (fun q ↦ ∑ j, ω j (q j))) := by
    rw [← hhull_img]; exact ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ eP.injective hqp ▸ hq⟩
  rw [heq, Convex.convexHull_boundedGraph_sum_eq_of_pi
    (fun j ↦ isCompact_Icc.prod (hP_comp j)) (fun j ↦ (convex_Icc _ _).prod (hP_conv j)) hcont]
  simp only [Set.mem_ofPred_eq, eP, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  rw [← Set.mem_preimage (f := e), hpre, Set.mem_prod]
  simp only [e, coordPairEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, and_assoc]

private lemma isPolytope_Icc {V : Type*} [Finite V] {l u : V → ℝ} (hlu : ∀ i, l i ≤ u i) :
    Convex.IsPolytope (Set.Icc l u) := by
  classical
  let _instF : Fintype V := Fintype.ofFinite V
  refine ⟨Finset.univ.image (boxCorner l u), le_antisymm
    (convexHull_min (fun _ h ↦ let ⟨w, _, hw⟩ := Finset.mem_image.mp h
      hw ▸ boxCorner_mem_Icc hlu w) (convex_Icc l u)) fun x hx ↦ ?_⟩
  obtain ⟨hnn, hprod⟩ := sum_prod_mul_prod_boxCorner hx
  have hcomb : ∑ w : V → Bool,
      (∏ i, (if w i then (if l i = u i then 0 else (x i - l i) / (u i - l i))
        else 1 - if l i = u i then 0 else (x i - l i) / (u i - l i))) • boxCorner l u w = x :=
    funext fun i ↦ by rw [Finset.sum_apply]; simpa [smul_eq_mul] using hprod {i}
  rw [← hcomb]; exact (convex_convexHull ℝ _).sum_mem (fun w _ ↦ hnn w) (by simpa using hprod ∅)
    fun w _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ w)))

/-- Hypercube counterexample to bounded-graph hull additivity: on `[0, 1]²`, `ω₀(u, t) =
(u₀ + u₁) t` and `ω₁(u, t) = (u₀ - u₁) t` fail graph-hull additivity at `((1/2, 1/2), (1/2, 1/2),
-1/2)`. -/
theorem exists_hypercube_prop4_counterexample :
    let P₀ : Set (Fin 2 → ℝ) := Set.Icc 0 1
    let P : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
    ∃ (ω : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ)
      (a : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → Fin 2 → Finset (Fin 3))
      (x₀ : Fin 2 → ℝ) (y : Fin 2 → ℝ) (w : Fin 2 → ℝ),
      Convex.IsPolytope P₀ ∧ (∀ i, ContinuousOn (ω i) (P₀ ×ˢ P i)) ∧
      (∀ i t, IsLinearMap ℝ (fun u ↦ ω i (u, t))) ∧
      (∀ i u t, ω i (u, t) = multilinEval (a i) (J i) ![u 0, u 1, t]) ∧
      x₀ ∈ P₀ ∧ y ∈ Set.univ.pi P ∧
      (∀ i, ((x₀, y i), w i) ∈ convexHull ℝ (Convex.boundedGraph (P₀ ×ˢ P i) (ω i))) ∧
      ((x₀, y), ∑ i, w i) ∉
        convexHull ℝ (Convex.boundedGraph (P₀ ×ˢ Set.univ.pi P)
          (fun z ↦ ∑ i, ω i (z.1, z.2 i))) := by
  dsimp only
  let P₀ : Set (Fin 2 → ℝ) := Set.Icc 0 1; let P : Fin 2 → Set ℝ := fun _ ↦ Set.Icc 0 1
  let ω : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ :=
    fun i z ↦ if i = 0 then (z.1 0 + z.1 1) * z.2 else (z.1 0 - z.1 1) * z.2
  let a : Fin 2 → Fin 2 → ℝ := ![ ![1, 1], ![1, -1] ]
  let J : Fin 2 → Fin 2 → Finset (Fin 3) := fun _ ↦ ![{0, 2}, {1, 2}]
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2; let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let w : Fin 2 → ℝ := ![0, -1 / 2]
  have hmem_P₀ : ∀ u : Fin 2 → ℝ, u ∈ P₀ ↔ (0 ≤ u 0 ∧ u 0 ≤ 1) ∧ (0 ≤ u 1 ∧ u 1 ≤ 1) :=
    fun u ↦ by simp only [P₀, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
      Fin.forall_fin_two]; tauto
  have hmid (i : Fin 2) (u₀ u₁ : Fin 2 → ℝ) (t₀ t₁ v₀ v₁ : ℝ)
      (hu₀ : (0 ≤ u₀ 0 ∧ u₀ 0 ≤ 1) ∧ (0 ≤ u₀ 1 ∧ u₀ 1 ≤ 1))
      (hu₁ : (0 ≤ u₁ 0 ∧ u₁ 0 ≤ 1) ∧ (0 ≤ u₁ 1 ∧ u₁ 1 ≤ 1))
      (ht₀ : t₀ ∈ P i) (ht₁ : t₁ ∈ P i) (hv₀ : ω i (u₀, t₀) = v₀) (hv₁ : ω i (u₁, t₁) = v₁)
      (hcomb : (1 / 2 : ℝ) • ((u₀, t₀), v₀) + (1 / 2 : ℝ) • ((u₁, t₁), v₁) = ((x₀, y i), w i)) :
      ((x₀, y i), w i) ∈ convexHull ℝ (Convex.boundedGraph (P₀ ×ˢ P i) (ω i)) :=
    hcomb ▸ (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff (S := P₀ ×ˢ P i)
        (f := ω i)).mpr ⟨⟨(hmem_P₀ _).mpr hu₀, ht₀⟩, hv₀.symm⟩))
      (subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff (S := P₀ ×ˢ P i)
        (f := ω i)).mpr ⟨⟨(hmem_P₀ _).mpr hu₁, ht₁⟩, hv₁.symm⟩))
      (by norm_num) (by norm_num) (by norm_num)
  have hfac : ∀ i, ((x₀, y i), w i) ∈ convexHull ℝ (Convex.boundedGraph (P₀ ×ˢ P i) (ω i)) :=
    fun i ↦ by
      fin_cases i
      · exact hmid 0 ![0, 0] ![1, 1] 1 0 0 0 (by norm_num) (by norm_num) (by simp [P])
          (by simp [P]) (by simp [ω]) (by simp [ω]) (Prod.ext (Prod.ext (funext fun k ↦ by
            fin_cases k <;> norm_num [x₀]) (by norm_num [y])) (by norm_num [w]))
      · exact hmid 1 ![0, 1] ![1, 0] 1 0 (-1) 0 (by norm_num) (by norm_num) (by simp [P])
          (by simp [P]) (by simp [ω]) (by simp [ω]) (Prod.ext (Prod.ext (funext fun k ↦ by
            fin_cases k <;> norm_num [x₀]) (by norm_num [y])) (by norm_num [w]))
  have hnot : ((x₀, y), ∑ i, w i) ∉
      convexHull ℝ (Convex.boundedGraph (P₀ ×ˢ Set.univ.pi P)
        (fun z ↦ ∑ i, ω i (z.1, z.2 i))) := by
    let H : Set (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) := {p | p.1.1 0 + p.1.2 0 - 1 ≤ p.2}
    have hH_conv : Convex ℝ H := fun p hp q hq c₁ c₂ _ _ hsum ↦ by
      change p.1.1 0 + p.1.2 0 - 1 ≤ p.2 at hp; change q.1.1 0 + q.1.2 0 - 1 ≤ q.2 at hq
      change (c₁ * p.1.1 0 + c₂ * q.1.1 0) + (c₁ * p.1.2 0 + c₂ * q.1.2 0) - 1 ≤
        c₁ * p.2 + c₂ * q.2; nlinarith [hsum.symm]
    have hsub : Convex.boundedGraph (P₀ ×ˢ Set.univ.pi P) (fun z ↦ ∑ i, ω i (z.1, z.2 i)) ⊆ H := by
      rintro ⟨z, t⟩ hmem
      obtain ⟨hz, ht⟩ := (Convex.mem_boundedGraph_iff).mp hmem
      change z ∈ P₀ ×ˢ Set.univ.pi P at hz; change t = ∑ i, ω i (z.1, z.2 i) at ht; subst ht
      change z.1 0 + z.2 0 - 1 ≤ ∑ i, ω i (z.1, z.2 i)
      obtain ⟨⟨hu00, hu01⟩, ⟨hu10, hu11⟩⟩ := (hmem_P₀ z.1).mp hz.1
      obtain ⟨hy00, hy01⟩ := hz.2 0 (Set.mem_univ 0); obtain ⟨hy10, hy11⟩ := hz.2 1 (Set.mem_univ 1)
      have hid : (∑ i : Fin 2, ω i (z.1, z.2 i)) - (z.1 0 + z.2 0 - 1) =
          (1 - z.1 0) * ((1 - z.1 1) * (1 - z.2 0) + z.1 1 * (1 - z.2 1)) +
            z.1 0 * ((1 - z.1 1) * z.2 1 + z.1 1 * z.2 0) := by
        simp only [Fin.sum_univ_two, ω, ↓reduceIte, Fin.isValue, one_ne_zero]; ring
      have h1 := sub_nonneg.mpr hu01; have h2 := sub_nonneg.mpr hu11
      have h3 := sub_nonneg.mpr hy01; have h4 := sub_nonneg.mpr hy11
      linarith [show 0 ≤ (1 - z.1 0) * ((1 - z.1 1) * (1 - z.2 0) + z.1 1 * (1 - z.2 1)) +
        z.1 0 * ((1 - z.1 1) * z.2 1 + z.1 1 * z.2 0) by positivity]
    intro hmem; have hmemH := convexHull_min hsub hH_conv hmem
    change x₀ 0 + y 0 - 1 ≤ ∑ i, w i at hmemH; norm_num [x₀, y, w, Fin.sum_univ_two] at hmemH
  exact ⟨ω, a, J, x₀, y, w, isPolytope_Icc (fun _ ↦ zero_le_one),
    fun i ↦ Continuous.continuousOn (by fin_cases i <;> dsimp [ω] <;> fun_prop),
    fun i t ↦ ⟨fun u v ↦ by fin_cases i <;> simp [ω] <;> ring,
      fun c u ↦ by fin_cases i <;> simp [ω] <;> ring⟩,
    fun i u t ↦ by fin_cases i <;> simp [ω, a, J, multilinEval, Fin.sum_univ_two] <;> ring,
    (hmem_P₀ x₀).mpr (by norm_num [x₀]), fun _ _ ↦ by simp [y]; norm_num, hfac, hnot⟩

end Prop4RepairsAndCounterexample

end RikunAndProp4

/-! ### Section 3.4: ACOPF Cycle-Polynomial Decompositions and Errata -/

section CyclePolynomialApplications

private lemma convexEnvelopeOf_zero_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x : E} (hx : x ∈ S) : Convex.convexEnvelopeOf S (fun _ ↦ (0 : ℝ)) x = 0 :=
  le_antisymm (Convex.convexEnvelopeOf_le_of_mem ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ hx)
    (Convex.le_convexEnvelopeOf_of_mem (Convex.IsConvexMinorantOf.const fun _ _ ↦ le_rfl)
      (subset_convexHull ℝ S hx))

private def linearEquivOfPerm {N K : ℕ} (σ : Fin N ≃ Fin K × Bool) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin K → ℝ × ℝ) where
  toFun x k := (x (σ.symm (k, false)), x (σ.symm (k, true)))
  invFun y i := if (σ i).2 then (y (σ i).1).2 else (y (σ i).1).1
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := funext fun i ↦ by
    cases h : (σ i).2
    · simp [h, show ((σ i).1, false) = σ i from Prod.ext rfl h.symm]
    · simp [h, show ((σ i).1, true) = σ i from Prod.ext rfl h.symm]
  right_inv y := funext fun k ↦ Prod.ext (by simp) (by simp)

private lemma linearEquivOfPerm_box {N K : ℕ} (σ : Fin N ≃ Fin K × Bool) (l u : Fin N → ℝ) :
    let e := linearEquivOfPerm σ
    ∃ P : Fin K → Set (ℝ × ℝ),
      (∀ k, IsCompact (P k)) ∧ (∀ k, Convex ℝ (P k)) ∧ e ⁻¹' Set.univ.pi P = Set.Icc l u := by
  let P : Fin K → Set (ℝ × ℝ) := fun k ↦
    Set.Icc (l (σ.symm (k, false))) (u (σ.symm (k, false))) ×ˢ
      Set.Icc (l (σ.symm (k, true))) (u (σ.symm (k, true)))
  refine ⟨P, fun _ ↦ isCompact_Icc.prod isCompact_Icc,
    fun _ ↦ (convex_Icc _ _).prod (convex_Icc _ _), ?_⟩
  ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
    Set.mem_Icc, P, linearEquivOfPerm, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hl, hu⟩ k ↦ ⟨⟨hl _, hu _⟩, ⟨hl _, hu _⟩⟩⟩ <;>
    have hk := h (σ i).1 <;> cases hb : (σ i).2
  · have hσ : ((σ i).1, false) = σ i := Prod.ext rfl hb.symm
    rw [hσ, σ.symm_apply_apply] at hk; exact hk.1.1
  · have hσ : ((σ i).1, true) = σ i := Prod.ext rfl hb.symm
    rw [hσ, σ.symm_apply_apply] at hk; exact hk.2.1
  · have hσ : ((σ i).1, false) = σ i := Prod.ext rfl hb.symm
    rw [hσ, σ.symm_apply_apply] at hk; exact hk.1.2
  · have hσ : ((σ i).1, true) = σ i := Prod.ext rfl hb.symm
    rw [hσ, σ.symm_apply_apply] at hk; exact hk.2.2

private lemma exists_sum_eq_of_mem_Icc_sum {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) {t : ℝ} (hlo : ∑ i, a i ≤ t) (hhi : t ≤ ∑ i, b i) :
    ∃ w : ι → ℝ, t = ∑ i, w i ∧ ∀ i, a i ≤ w i ∧ w i ≤ b i := by
  set A := ∑ i, a i; set B := ∑ i, b i
  rcases eq_or_lt_of_le (hlo.trans hhi) with hAB | hAB
  · exact ⟨a, (le_antisymm hlo (hhi.trans_eq hAB.symm)).symm, fun i ↦ ⟨le_rfl, hab i⟩⟩
  · let θ : ℝ := (t - A) / (B - A); have hBA : 0 < B - A := sub_pos.mpr hAB
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hBA.le
    have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hBA]; linarith
    refine ⟨fun i ↦ (1 - θ) * a i + θ * b i, ?_,
      fun i ↦ ⟨by nlinarith [hab i], by nlinarith [hab i]⟩⟩
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; change t = (1 - θ) * A + θ * B
    rw [show t = A + θ * (B - A) by rw [div_mul_cancel₀ _ hBA.ne']; ring]; ring

private lemma continuous_sum_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma splitBilinear_decompositions {N K : ℕ} (σ : Fin N ≃ Fin K × Bool)
    (c : Fin K → ℝ) (l u : Fin N → ℝ) (F : (Fin N → ℝ) → ℝ) (M : Fin K → (Fin N → ℝ) → ℝ)
    (hF : F = fun z ↦ ∑ k, c k * z (σ.symm (k, false)) * z (σ.symm (k, true)))
    (hM : ∀ k, M k = fun z ↦ c k * z (σ.symm (k, false)) * z (σ.symm (k, true))) :
    (∀ {x : Fin N → ℝ}, x ∈ Set.Icc l u →
      Convex.convexEnvelopeOf (Set.Icc l u) F x =
        ∑ k, Convex.convexEnvelopeOf (Set.Icc l u) (M k) x) ∧
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) F) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin K → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (M k))} := by
  classical
  let e := linearEquivOfPerm σ
  obtain ⟨P, hP_comp, hP_conv, hpre⟩ := linearEquivOfPerm_box σ l u
  have hpi : ∀ (g : Fin K → ℝ × ℝ → ℝ), (∀ k, Continuous (g k)) → ∀ {x : Fin N → ℝ},
      x ∈ Set.Icc l u → Convex.convexEnvelopeOf (Set.Icc l u) (fun z ↦ ∑ k, g k (e z k)) x =
        ∑ k, Convex.convexEnvelopeOf (P k) (g k) (e x k) := by
    intro g hg x hx
    have hex : e x ∈ Set.univ.pi P := by rw [← Set.mem_preimage, hpre]; exact hx
    rw [← hpre]; change Convex.convexEnvelopeOf (e ⁻¹' Set.univ.pi P)
      ((fun q : Fin K → ℝ × ℝ ↦ ∑ k, g k (q k)) ∘ e) x = _
    rw [convexEnvelopeOf_comp_linearEquiv e (Set.univ.pi P) _ x]
    exact Convex.convexEnvelopeOf_sum_eq_of_pi hP_comp hP_conv (fun k ↦ (hg k).continuousOn) hex
  have henv : ∀ (c' : Fin K → ℝ) {x : Fin N → ℝ}, x ∈ Set.Icc l u →
      Convex.convexEnvelopeOf (Set.Icc l u)
          (fun z ↦ ∑ k, c' k * z (σ.symm (k, false)) * z (σ.symm (k, true))) x =
        ∑ k, Convex.convexEnvelopeOf (Set.Icc l u)
          (fun z ↦ c' k * z (σ.symm (k, false)) * z (σ.symm (k, true))) x := by
    intro c' x hx
    have hex : e x ∈ Set.univ.pi P := by rw [← Set.mem_preimage, hpre]; exact hx
    have hmain := hpi (fun k p ↦ c' k * p.1 * p.2) (fun k ↦ by fun_prop) hx
    have hsingle (k₀ : Fin K) :
        Convex.convexEnvelopeOf (Set.Icc l u)
            (fun z ↦ c' k₀ * z (σ.symm (k₀, false)) * z (σ.symm (k₀, true))) x =
          Convex.convexEnvelopeOf (P k₀) (fun p ↦ c' k₀ * p.1 * p.2) (e x k₀) := by
      let g : Fin K → ℝ × ℝ → ℝ := fun k p ↦ if k = k₀ then c' k₀ * p.1 * p.2 else 0
      rw [show (fun z : Fin N → ℝ ↦ c' k₀ * z (σ.symm (k₀, false)) * z (σ.symm (k₀, true))) =
          fun z ↦ ∑ k, g k (e z k) from funext fun z ↦ by simp [g, e, linearEquivOfPerm],
        hpi g (fun k ↦ by dsimp [g]; split_ifs <;> fun_prop) hx, Finset.sum_eq_single k₀]
      · simp [g]
      · intro k _ hk; simp only [g, hk, ↓reduceIte]
        exact convexEnvelopeOf_zero_of_mem (hex k (Set.mem_univ k))
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    rw [show (fun z : Fin N → ℝ ↦ ∑ k, c' k * z (σ.symm (k, false)) * z (σ.symm (k, true))) =
        fun z ↦ ∑ k, c' k * (e z k).1 * (e z k).2 from rfl, hmain]
    exact Finset.sum_congr rfl fun k _ ↦ (hsingle k).symm
  subst hF; have hMeq : M = fun k z ↦ c k * z (σ.symm (k, false)) * z (σ.symm (k, true)) :=
    funext hM; subst hMeq; refine ⟨fun hx ↦ henv c hx, ?_⟩
  let tm : Fin K → (Fin N → ℝ) → ℝ :=
    fun k z ↦ c k * z (σ.symm (k, false)) * z (σ.symm (k, true))
  have htm_cont : ∀ k, Continuous (tm k) := fun k ↦ by dsimp [tm]; fun_prop
  have hF_cont : Continuous (fun z ↦ ∑ k, tm k z) :=
    continuous_sum_finset Finset.univ fun k _ ↦ htm_cont k
  have hconc_eq : ∀ {x : Fin N → ℝ}, x ∈ Set.Icc l u →
      Convex.concaveEnvelopeOf (Set.Icc l u) (fun z ↦ ∑ k, tm k z) x =
        ∑ k, Convex.concaveEnvelopeOf (Set.Icc l u) (tm k) x := fun hx ↦ by
    have hneg : -(fun z : Fin N → ℝ ↦ ∑ k, tm k z) =
        fun z ↦ ∑ k, (-c k) * z (σ.symm (k, false)) * z (σ.symm (k, true)) := by
      ext z; simp [tm, Finset.sum_neg_distrib]
    rw [Convex.concaveEnvelopeOf_apply, hneg, henv (fun k ↦ -c k) hx, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Convex.concaveEnvelopeOf_apply]; congr 2; ext z; simp [tm]
  ext ⟨x, t⟩
  rw [Convex.mem_convexHull_boundedGraph_iff_of_convex (convex_Icc l u) isCompact_Icc
    hF_cont.continuousOn]; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx, hlo, hhi⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, w, hw_eq, hw_mem⟩ ↦ ⟨hx, ?_, ?_⟩⟩
  · rw [henv c hx] at hlo; rw [hconc_eq hx] at hhi
    have hab (k) : Convex.convexEnvelopeOf (Set.Icc l u) (tm k) x ≤
        Convex.concaveEnvelopeOf (Set.Icc l u) (tm k) x :=
      have himg := isCompact_Icc.image_of_continuousOn (htm_cont k).continuousOn
      Convex.convexEnvelopeOf_le_concaveEnvelopeOf himg.bddBelow himg.bddAbove
        (subset_convexHull ℝ _ hx)
    obtain ⟨w, htw, hwIcc⟩ := exists_sum_eq_of_mem_Icc_sum hab hlo hhi
    exact ⟨w, htw, fun k ↦ (Convex.mem_convexHull_boundedGraph_iff_of_convex (convex_Icc l u)
      isCompact_Icc (htm_cont k).continuousOn).mpr ⟨hx, (hwIcc k).1, (hwIcc k).2⟩⟩
  · rw [henv c hx, hw_eq]; exact Finset.sum_le_sum fun k _ ↦
      ((Convex.mem_convexHull_boundedGraph_iff_of_convex (convex_Icc l u) isCompact_Icc
        (htm_cont k).continuousOn).mp (hw_mem k)).2.1
  · rw [hconc_eq hx, hw_eq]; exact Finset.sum_le_sum fun k _ ↦
      ((Convex.mem_convexHull_boundedGraph_iff_of_convex (convex_Icc l u) isCompact_Icc
        (htm_cont k).continuousOn).mp (hw_mem k)).2.2

/-- Vectorized 3-cycle sine bilinear split `q¹₃` on `Fin 6 → ℝ`. -/
def threeCycleSplitSinVec (x : Fin 6 → ℝ) : ℝ :=
  threeCycleSplitSin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
theorem threeCycleSplitSinVec_def : threeCycleSplitSinVec = fun x ↦
    threeCycleSplitSin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by rfl
@[simp, grind =] theorem threeCycleSplitSinVec_apply (x : Fin 6 → ℝ) :
    threeCycleSplitSinVec x = threeCycleSplitSin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by rfl

/-- Monomial summand `k` of `threeCycleSplitSinVec`. -/
def threeCycleSplitSinMonom (k : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  match k with | 0 => x 3 * x 0 | 1 => x 1 * x 5 | 2 => x 4 * x 2
theorem threeCycleSplitSinMonom_def (k : Fin 3) : threeCycleSplitSinMonom k = fun x ↦
    match k with | 0 => x 3 * x 0 | 1 => x 1 * x 5 | 2 => x 4 * x 2 := by rfl
@[simp, grind =] theorem threeCycleSplitSinMonom_apply (k : Fin 3) (x : Fin 6 → ℝ) :
    threeCycleSplitSinMonom k x =
      match k with | 0 => x 3 * x 0 | 1 => x 1 * x 5 | 2 => x 4 * x 2 := by rfl

private lemma threeCycleSplitSin_decomps (l u : Fin 6 → ℝ) :
    (∀ {x : Fin 6 → ℝ}, x ∈ Set.Icc l u →
      Convex.convexEnvelopeOf (Set.Icc l u) threeCycleSplitSinVec x =
        ∑ k : Fin 3, Convex.convexEnvelopeOf (Set.Icc l u) (threeCycleSplitSinMonom k) x) ∧
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) threeCycleSplitSinVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 3 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (threeCycleSplitSinMonom k))} :=
  let σ : Fin 6 ≃ Fin 3 × Bool :=
    { toFun := ![(0, true), (1, false), (2, true), (0, false), (2, false), (1, true)]
      invFun := fun | (0, false) => 3 | (0, true) => 0 | (1, false) => 1
                    | (1, true) => 5 | (2, false) => 4 | (2, true) => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨k, b⟩ ↦ by fin_cases k <;> cases b <;> rfl }
  splitBilinear_decompositions σ 1 l u threeCycleSplitSinVec threeCycleSplitSinMonom
    (funext fun z ↦ by simp [threeCycleSplitSinVec, threeCycleSplitSin_def, Fin.sum_univ_three, σ])
    fun k ↦ funext fun z ↦ by fin_cases k <;> simp [threeCycleSplitSinMonom, σ]

theorem threeCycleSplitSin_convexEnvelope_eq_sum_monomials (l u : Fin 6 → ℝ)
    {x : Fin 6 → ℝ} (hx : x ∈ Set.Icc l u) :
    Convex.convexEnvelopeOf (Set.Icc l u) threeCycleSplitSinVec x =
      ∑ k : Fin 3, Convex.convexEnvelopeOf (Set.Icc l u) (threeCycleSplitSinMonom k) x :=
  (threeCycleSplitSin_decomps l u).1 hx
theorem threeCycleSplitSin_boundedGraph_eq_sum_monomials (l u : Fin 6 → ℝ) :
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) threeCycleSplitSinVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 3 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (threeCycleSplitSinMonom k))} :=
  (threeCycleSplitSin_decomps l u).2

/-- Vectorized 3-cycle cosine bilinear split `q²₃` on `Fin 6 → ℝ`. -/
def threeCycleSplitCosVec (x : Fin 6 → ℝ) : ℝ :=
  threeCycleSplitCos (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
theorem threeCycleSplitCosVec_def : threeCycleSplitCosVec = fun x ↦
    threeCycleSplitCos (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by rfl
@[simp, grind =] theorem threeCycleSplitCosVec_apply (x : Fin 6 → ℝ) :
    threeCycleSplitCosVec x = threeCycleSplitCos (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by rfl

/-- Monomial summand `k` of `threeCycleSplitCosVec`. -/
def threeCycleSplitCosMonom (k : Fin 3) (x : Fin 6 → ℝ) : ℝ :=
  match k with | 0 => x 1 * x 0 | 1 => -(x 2 * x 3) | 2 => x 4 * x 5
theorem threeCycleSplitCosMonom_def (k : Fin 3) : threeCycleSplitCosMonom k = fun x ↦
    match k with | 0 => x 1 * x 0 | 1 => -(x 2 * x 3) | 2 => x 4 * x 5 := by rfl
@[simp, grind =] theorem threeCycleSplitCosMonom_apply (k : Fin 3) (x : Fin 6 → ℝ) :
    threeCycleSplitCosMonom k x =
      match k with | 0 => x 1 * x 0 | 1 => -(x 2 * x 3) | 2 => x 4 * x 5 := by rfl

private lemma threeCycleSplitCos_decomps (l u : Fin 6 → ℝ) :
    (∀ {x : Fin 6 → ℝ}, x ∈ Set.Icc l u →
      Convex.convexEnvelopeOf (Set.Icc l u) threeCycleSplitCosVec x =
        ∑ k : Fin 3, Convex.convexEnvelopeOf (Set.Icc l u) (threeCycleSplitCosMonom k) x) ∧
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) threeCycleSplitCosVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 3 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (threeCycleSplitCosMonom k))} :=
  let σ : Fin 6 ≃ Fin 3 × Bool :=
    { toFun := ![(0, true), (0, false), (1, false), (1, true), (2, false), (2, true)]
      invFun := fun | (0, false) => 1 | (0, true) => 0 | (1, false) => 2
                    | (1, true) => 3 | (2, false) => 4 | (2, true) => 5
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨k, b⟩ ↦ by fin_cases k <;> cases b <;> rfl }
  splitBilinear_decompositions σ ![1, -1, 1] l u threeCycleSplitCosVec threeCycleSplitCosMonom
    (funext fun z ↦ by
      simp [threeCycleSplitCosVec, threeCycleSplitCos_def, Fin.sum_univ_three, σ]; ring)
    fun k ↦ funext fun z ↦ by fin_cases k <;> simp [threeCycleSplitCosMonom, σ]

theorem threeCycleSplitCos_convexEnvelope_eq_sum_monomials (l u : Fin 6 → ℝ)
    {x : Fin 6 → ℝ} (hx : x ∈ Set.Icc l u) :
    Convex.convexEnvelopeOf (Set.Icc l u) threeCycleSplitCosVec x =
      ∑ k : Fin 3, Convex.convexEnvelopeOf (Set.Icc l u) (threeCycleSplitCosMonom k) x :=
  (threeCycleSplitCos_decomps l u).1 hx
theorem threeCycleSplitCos_boundedGraph_eq_sum_monomials (l u : Fin 6 → ℝ) :
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) threeCycleSplitCosVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 3 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (threeCycleSplitCosMonom k))} :=
  (threeCycleSplitCos_decomps l u).2

/-- Vectorized 4-cycle sine bilinear split `q⁴₁` on `Fin 8 → ℝ`. -/
def fourCycleSplitSinVec (x : Fin 8 → ℝ) : ℝ :=
  fourCycleSplitSin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
theorem fourCycleSplitSinVec_def : fourCycleSplitSinVec = fun x ↦
    fourCycleSplitSin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by rfl
@[simp, grind =] theorem fourCycleSplitSinVec_apply (x : Fin 8 → ℝ) : fourCycleSplitSinVec x =
    fourCycleSplitSin (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by rfl

/-- Monomial summand `k` of `fourCycleSplitSinVec`. -/
def fourCycleSplitSinMonom (k : Fin 4) (x : Fin 8 → ℝ) : ℝ :=
  match k with | 0 => x 4 * x 2 | 1 => x 0 * x 6 | 2 => x 5 * x 3 | 3 => x 1 * x 7
theorem fourCycleSplitSinMonom_def (k : Fin 4) : fourCycleSplitSinMonom k = fun x ↦
    match k with | 0 => x 4 * x 2 | 1 => x 0 * x 6 | 2 => x 5 * x 3 | 3 => x 1 * x 7 := by rfl
@[simp, grind =] theorem fourCycleSplitSinMonom_apply (k : Fin 4) (x : Fin 8 → ℝ) :
    fourCycleSplitSinMonom k x =
      match k with | 0 => x 4 * x 2 | 1 => x 0 * x 6 | 2 => x 5 * x 3 | 3 => x 1 * x 7 := by rfl

private lemma fourCycleSplitSin_decomps (l u : Fin 8 → ℝ) :
    (∀ {x : Fin 8 → ℝ}, x ∈ Set.Icc l u →
      Convex.convexEnvelopeOf (Set.Icc l u) fourCycleSplitSinVec x =
        ∑ k : Fin 4, Convex.convexEnvelopeOf (Set.Icc l u) (fourCycleSplitSinMonom k) x) ∧
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) fourCycleSplitSinVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 4 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (fourCycleSplitSinMonom k))} :=
  let σ : Fin 8 ≃ Fin 4 × Bool :=
    { toFun := ![(1, false), (3, false), (0, true), (2, true),
                 (0, false), (2, false), (1, true), (3, true)]
      invFun := fun | (0, false) => 4 | (0, true) => 2 | (1, false) => 0 | (1, true) => 6
                    | (2, false) => 5 | (2, true) => 3 | (3, false) => 1 | (3, true) => 7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨k, b⟩ ↦ by fin_cases k <;> cases b <;> rfl }
  splitBilinear_decompositions σ 1 l u fourCycleSplitSinVec fourCycleSplitSinMonom
    (funext fun z ↦ by simp [fourCycleSplitSinVec, fourCycleSplitSin_def, Fin.sum_univ_four, σ])
    fun k ↦ funext fun z ↦ by fin_cases k <;> simp [fourCycleSplitSinMonom, σ]

theorem fourCycleSplitSin_convexEnvelope_eq_sum_monomials (l u : Fin 8 → ℝ)
    {x : Fin 8 → ℝ} (hx : x ∈ Set.Icc l u) :
    Convex.convexEnvelopeOf (Set.Icc l u) fourCycleSplitSinVec x =
      ∑ k : Fin 4, Convex.convexEnvelopeOf (Set.Icc l u) (fourCycleSplitSinMonom k) x :=
  (fourCycleSplitSin_decomps l u).1 hx
theorem fourCycleSplitSin_boundedGraph_eq_sum_monomials (l u : Fin 8 → ℝ) :
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) fourCycleSplitSinVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 4 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (fourCycleSplitSinMonom k))} :=
  (fourCycleSplitSin_decomps l u).2

/-- Vectorized 4-cycle cosine bilinear split `q⁴₂` on `Fin 8 → ℝ`. -/
def fourCycleSplitCosVec (x : Fin 8 → ℝ) : ℝ :=
  fourCycleSplitCos (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
theorem fourCycleSplitCosVec_def : fourCycleSplitCosVec = fun x ↦
    fourCycleSplitCos (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by rfl
@[simp, grind =] theorem fourCycleSplitCosVec_apply (x : Fin 8 → ℝ) : fourCycleSplitCosVec x =
    fourCycleSplitCos (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by rfl

/-- Monomial summand `k` of `fourCycleSplitCosVec`. -/
def fourCycleSplitCosMonom (k : Fin 4) (x : Fin 8 → ℝ) : ℝ :=
  match k with | 0 => x 0 * x 2 | 1 => -(x 4 * x 6) | 2 => -(x 1 * x 3) | 3 => x 5 * x 7
theorem fourCycleSplitCosMonom_def (k : Fin 4) : fourCycleSplitCosMonom k = fun x ↦
    match k with | 0 => x 0 * x 2 | 1 => -(x 4 * x 6) | 2 => -(x 1 * x 3) | 3 => x 5 * x 7 := by
  rfl
@[simp, grind =] theorem fourCycleSplitCosMonom_apply (k : Fin 4) (x : Fin 8 → ℝ) :
    fourCycleSplitCosMonom k x = match k with
      | 0 => x 0 * x 2 | 1 => -(x 4 * x 6) | 2 => -(x 1 * x 3) | 3 => x 5 * x 7 := by rfl

private lemma fourCycleSplitCos_decomps (l u : Fin 8 → ℝ) :
    (∀ {x : Fin 8 → ℝ}, x ∈ Set.Icc l u →
      Convex.convexEnvelopeOf (Set.Icc l u) fourCycleSplitCosVec x =
        ∑ k : Fin 4, Convex.convexEnvelopeOf (Set.Icc l u) (fourCycleSplitCosMonom k) x) ∧
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) fourCycleSplitCosVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 4 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (fourCycleSplitCosMonom k))} :=
  let σ : Fin 8 ≃ Fin 4 × Bool :=
    { toFun := ![(0, false), (2, false), (0, true), (2, true),
                 (1, false), (3, false), (1, true), (3, true)]
      invFun := fun | (0, false) => 0 | (0, true) => 2 | (1, false) => 4 | (1, true) => 6
                    | (2, false) => 1 | (2, true) => 3 | (3, false) => 5 | (3, true) => 7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨k, b⟩ ↦ by fin_cases k <;> cases b <;> rfl }
  splitBilinear_decompositions σ ![1, -1, -1, 1] l u fourCycleSplitCosVec fourCycleSplitCosMonom
    (funext fun z ↦ by
      simp [fourCycleSplitCosVec, fourCycleSplitCos_def, Fin.sum_univ_four, σ]; ring)
    fun k ↦ funext fun z ↦ by fin_cases k <;> simp [fourCycleSplitCosMonom, σ]

theorem fourCycleSplitCos_convexEnvelope_eq_sum_monomials (l u : Fin 8 → ℝ)
    {x : Fin 8 → ℝ} (hx : x ∈ Set.Icc l u) :
    Convex.convexEnvelopeOf (Set.Icc l u) fourCycleSplitCosVec x =
      ∑ k : Fin 4, Convex.convexEnvelopeOf (Set.Icc l u) (fourCycleSplitCosMonom k) x :=
  (fourCycleSplitCos_decomps l u).1 hx
theorem fourCycleSplitCos_boundedGraph_eq_sum_monomials (l u : Fin 8 → ℝ) :
    convexHull ℝ (Convex.boundedGraph (Set.Icc l u) fourCycleSplitCosVec) =
      {p | p.1 ∈ Set.Icc l u ∧ ∃ w : Fin 4 → ℝ, p.2 = ∑ k, w k ∧ ∀ k, (p.1, w k) ∈
        convexHull ℝ (Convex.boundedGraph (Set.Icc l u) (fourCycleSplitCosMonom k))} :=
  (fourCycleSplitCos_decomps l u).2

/-! #### Negative Errata for `threeCyclePoly` (`p₃`) and `fourCyclePoly` (`p₄`) -/

private lemma unitBox_midpoint_mem_hull {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    {x : Fin N → ℝ} {w : ℝ} (p₀ p₁ : Fin N → ℝ) (v₀ v₁ : ℝ)
    (hp₀ : ∀ i, 0 ≤ p₀ i ∧ p₀ i ≤ 1 := by intro i; fin_cases i <;> norm_num)
    (hp₁ : ∀ i, 0 ≤ p₁ i ∧ p₁ i ≤ 1 := by intro i; fin_cases i <;> norm_num)
    (hv₀ : f p₀ = v₀) (hv₁ : f p₁ = v₁)
    (hx : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ = x)
    (hw : (1 / 2 : ℝ) * v₀ + (1 / 2 : ℝ) * v₁ = w) :
    (x, w) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) f) := by
  have hcomb : (1 / 2 : ℝ) • (p₀, v₀) + (1 / 2 : ℝ) • (p₁, v₁) = (x, w) :=
    Prod.ext hx (by simpa [smul_eq_mul] using hw)
  rw [← hcomb]; exact (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff (S := Set.Icc (0 : Fin N → ℝ) 1)
      (f := f)).mpr ⟨⟨fun i ↦ (hp₀ i).1, fun i ↦ (hp₀ i).2⟩, hv₀.symm⟩))
    (subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff (S := Set.Icc (0 : Fin N → ℝ) 1)
      (f := f)).mpr ⟨⟨fun i ↦ (hp₁ i).1, fun i ↦ (hp₁ i).2⟩, hv₁.symm⟩))
    (by norm_num) (by norm_num) (by norm_num)

private lemma unitBox_witness_fail {N K : ℕ} (F : (Fin N → ℝ) → ℝ)
    (M : Fin K → (Fin N → ℝ) → ℝ) (hF : Continuous F) (hM : ∀ k, Continuous (M k))
    {x : Fin N → ℝ} (hx : x ∈ Set.Icc (0 : Fin N → ℝ) 1) {w : Fin K → ℝ}
    (hfac : ∀ k, (x, w k) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (M k)))
    (ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (hmin : ∀ y ∈ Set.Icc (0 : Fin N → ℝ) 1, ℓ y ≤ F y)
    (hlt : ∑ k, w k < ℓ x) :
    (x, ∑ k, w k) ∉ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) F) ∧
    Convex.convexEnvelopeOf (Set.Icc 0 1) F x ≠
      ∑ k, Convex.convexEnvelopeOf (Set.Icc 0 1) (M k) x := by
  have hle : ℓ x ≤ Convex.convexEnvelopeOf (Set.Icc 0 1) F x := by
    have hm : Convex.IsConvexMinorantOf (Set.Icc (0 : Fin N → ℝ) 1) F
        (fun y ↦ ℓ.toContinuousLinearMap y + 0) :=
      Convex.isConvexMinorantOf_affine fun y hy ↦ by simpa using hmin y hy
    simpa using Convex.le_convexEnvelopeOf_of_mem hm (subset_convexHull ℝ _ hx)
  have hsum : ∑ k, Convex.convexEnvelopeOf (Set.Icc 0 1) (M k) x ≤ ∑ k, w k :=
    Finset.sum_le_sum fun k _ ↦ ((Convex.mem_convexHull_boundedGraph_iff_of_convex (convex_Icc _ _)
      isCompact_Icc (hM k).continuousOn).mp (hfac k)).2.1
  refine ⟨fun hmem ↦ ?_, by linarith⟩
  rw [Convex.mem_convexHull_boundedGraph_iff_of_convex (convex_Icc _ _) isCompact_Icc
    hF.continuousOn] at hmem; linarith [hmem.2.1]

/-- Vectorized 3-cycle polynomial `p₃` on `Fin 9 → ℝ`. -/
def threeCyclePolyVec (x : Fin 9 → ℝ) : ℝ :=
  threeCyclePoly (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
theorem threeCyclePolyVec_def : threeCyclePolyVec = fun x ↦
    threeCyclePoly (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) := by rfl
@[simp, grind =] theorem threeCyclePolyVec_apply (x : Fin 9 → ℝ) : threeCyclePolyVec x =
    threeCyclePoly (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) := by rfl

/-- Monomial summand `k` of `threeCyclePolyVec`. -/
def threeCycleMonom (k : Fin 5) (x : Fin 9 → ℝ) : ℝ := match k with
  | 0 => x 3 * x 4 * x 5 | 1 => -(x 3 * x 7 * x 8) | 2 => -(x 6 * x 7 * x 5)
  | 3 => -(x 6 * x 4 * x 8) | 4 => -(x 0 * x 1 * x 2)
theorem threeCycleMonom_def (k : Fin 5) : threeCycleMonom k = fun x ↦ match k with
    | 0 => x 3 * x 4 * x 5 | 1 => -(x 3 * x 7 * x 8) | 2 => -(x 6 * x 7 * x 5)
    | 3 => -(x 6 * x 4 * x 8) | 4 => -(x 0 * x 1 * x 2) := by rfl
@[simp, grind =] theorem threeCycleMonom_apply (k : Fin 5) (x : Fin 9 → ℝ) :
    threeCycleMonom k x = match k with
      | 0 => x 3 * x 4 * x 5 | 1 => -(x 3 * x 7 * x 8) | 2 => -(x 6 * x 7 * x 5)
      | 3 => -(x 6 * x 4 * x 8) | 4 => -(x 0 * x 1 * x 2) := by rfl

theorem threeCyclePolyVec_eq_sum_monomials (x : Fin 9 → ℝ) :
    threeCyclePolyVec x = ∑ k : Fin 5, threeCycleMonom k x := by
  simp [threeCyclePolyVec, threeCyclePoly_def, Fin.sum_univ_five, threeCycleMonom]; ring

private lemma threeCyclePoly_lower_bound {c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ : ℝ}
    (hc₁₁ : c₁₁ ∈ Set.Icc (0 : ℝ) 1) (hc₂₂ : c₂₂ ∈ Set.Icc (0 : ℝ) 1)
    (hc₃₃ : c₃₃ ∈ Set.Icc (0 : ℝ) 1) (hc₁₂ : c₁₂ ∈ Set.Icc (0 : ℝ) 1)
    (hc₂₃ : c₂₃ ∈ Set.Icc (0 : ℝ) 1) (hc₃₁ : c₃₁ ∈ Set.Icc (0 : ℝ) 1)
    (hs₁₂ : s₁₂ ∈ Set.Icc (0 : ℝ) 1) (hs₂₃ : s₂₃ ∈ Set.Icc (0 : ℝ) 1)
    (hs₃₁ : s₃₁ ∈ Set.Icc (0 : ℝ) 1) :
    -(s₂₃ + s₃₁) - c₁₁ ≤ threeCyclePoly c₁₁ c₂₂ c₃₃ c₁₂ c₂₃ c₃₁ s₁₂ s₂₃ s₃₁ := by
  rw [threeCyclePoly_def]
  have hid :
      c₁₂ * (c₂₃ * c₃₁ - s₂₃ * s₃₁) - s₁₂ * (s₂₃ * c₃₁ + c₂₃ * s₃₁) -
          c₁₁ * c₂₂ * c₃₃ + (s₂₃ + s₃₁ + c₁₁) =
        (1 - s₁₂) * (c₁₂ * c₂₃ * c₃₁ + s₂₃ * (1 - c₁₂ * s₃₁) + s₃₁) +
          s₁₂ * ((1 - c₁₂) * (s₂₃ * (1 - c₃₁) + s₃₁ * (1 - c₂₃)) +
            c₁₂ * ((1 - c₂₃) * (1 - c₃₁) * s₂₃ * s₃₁ + c₂₃ * c₃₁ * (1 - s₂₃ * s₃₁) +
              s₂₃ * (1 - s₃₁) * (1 - c₃₁) + (1 - s₂₃) * s₃₁ * (1 - c₂₃))) +
          c₁₁ * (1 - c₂₂ * c₃₃) := by ring
  have h1 := sub_nonneg.mpr hs₁₂.2; have h2 := sub_nonneg.mpr hc₁₂.2
  have h3 := sub_nonneg.mpr hc₂₃.2; have h4 := sub_nonneg.mpr hc₃₁.2
  have h5 := sub_nonneg.mpr hs₂₃.2; have h6 := sub_nonneg.mpr hs₃₁.2
  have h7 : 0 ≤ 1 - c₁₂ * s₃₁ := by nlinarith [hc₁₂.1, hc₁₂.2, hs₃₁.1, hs₃₁.2]
  have h8 : 0 ≤ 1 - s₂₃ * s₃₁ := by nlinarith [hs₂₃.1, hs₂₃.2, hs₃₁.1, hs₃₁.2]
  have h9 : 0 ≤ 1 - c₂₂ * c₃₃ := by nlinarith [hc₂₂.1, hc₂₂.2, hc₃₃.1, hc₃₃.2]
  have hnn : 0 ≤ c₁₂ * (c₂₃ * c₃₁ - s₂₃ * s₃₁) - s₁₂ * (s₂₃ * c₃₁ + c₂₃ * s₃₁) -
      c₁₁ * c₂₂ * c₃₃ + (s₂₃ + s₃₁ + c₁₁) := by
    rw [hid]; have := hc₁₁.1; have := hc₁₂.1; have := hc₂₃.1; have := hc₃₁.1
    have := hs₁₂.1; have := hs₂₃.1; have := hs₃₁.1; positivity
  linarith

private lemma threeCycle_witness :
    ∃ x ∈ Set.Icc (0 : Fin 9 → ℝ) 1, ∃ w : Fin 5 → ℝ,
      (∀ k, (x, w k) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (threeCycleMonom k))) ∧
      (x, ∑ k, w k) ∉ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) threeCyclePolyVec) ∧
      Convex.convexEnvelopeOf (Set.Icc 0 1) threeCyclePolyVec x ≠
        ∑ k : Fin 5, Convex.convexEnvelopeOf (Set.Icc 0 1) (threeCycleMonom k) x := by
  let x : Fin 9 → ℝ := ![0, 0, 0, 1, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2]
  let w : Fin 5 → ℝ := ![0, -1 / 2, -1 / 2, -1 / 2, 0]
  have hx_mem : x ∈ Set.Icc (0 : Fin 9 → ℝ) 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], fun i ↦ by fin_cases i <;> norm_num [x]⟩
  have hfac : ∀ k, (x, w k) ∈
      convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (threeCycleMonom k)) := fun k ↦ by
    fin_cases k
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 1, 0, 1, 1, 1 / 2, 1 / 2]
        ![0, 0, 0, 1, 1, 0, 1, 1 / 2, 1 / 2] 0 0 (hv₀ := by norm_num [threeCycleMonom])
        (hv₁ := by norm_num [threeCycleMonom])
        (hx := funext fun i ↦ by fin_cases i <;> norm_num [x]) (hw := by norm_num [w])
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 1, 1 / 2, 1 / 2, 1, 0, 0]
        ![0, 0, 0, 1, 1 / 2, 1 / 2, 1, 1, 1] 0 (-1) (hv₀ := by norm_num [threeCycleMonom])
        (hv₁ := by norm_num [threeCycleMonom])
        (hx := funext fun i ↦ by fin_cases i <;> norm_num [x]) (hw := by norm_num [w])
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 1, 1 / 2, 0, 1, 0, 1 / 2]
        ![0, 0, 0, 1, 1 / 2, 1, 1, 1, 1 / 2] 0 (-1) (hv₀ := by norm_num [threeCycleMonom])
        (hv₁ := by norm_num [threeCycleMonom])
        (hx := funext fun i ↦ by fin_cases i <;> norm_num [x]) (hw := by norm_num [w])
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 1, 0, 1 / 2, 1, 1 / 2, 0]
        ![0, 0, 0, 1, 1, 1 / 2, 1, 1 / 2, 1] 0 (-1) (hv₀ := by norm_num [threeCycleMonom])
        (hv₁ := by norm_num [threeCycleMonom])
        (hx := funext fun i ↦ by fin_cases i <;> norm_num [x]) (hw := by norm_num [w])
    · exact subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff).mpr
        ⟨hx_mem, by norm_num [threeCycleMonom, x, w]⟩)
  let p : Fin 9 → (Fin 9 → ℝ) →ₗ[ℝ] ℝ := fun k ↦ LinearMap.proj k
  let ℓ : (Fin 9 → ℝ) →ₗ[ℝ] ℝ := -(p 7 + p 8 + p 0)
  have hfail := unitBox_witness_fail threeCyclePolyVec threeCycleMonom
    (by simp only [threeCyclePolyVec_def, threeCyclePoly_def]; fun_prop)
    (fun k ↦ by simp only [threeCycleMonom_def]; fin_cases k <;> fun_prop)
    hx_mem hfac ℓ (fun y hy ↦ by
      have hc : ∀ i : Fin 9, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨hy.1 i, hy.2 i⟩
      have hlb := threeCyclePoly_lower_bound (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        (hc 6) (hc 7) (hc 8)
      simp only [ℓ, p, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.proj_apply,
        threeCyclePolyVec_apply]; linarith)
    (by simp [w, ℓ, p, x, Fin.sum_univ_five]; norm_num)
  exact ⟨x, hx_mem, w, hfac, hfail.1, hfail.2⟩

/-- Failure of convex-envelope additivity for `threeCyclePoly` over `[0, 1]⁹`. -/
theorem threeCyclePoly_convexEnvelope_ne_sum_monomials :
    ∃ x ∈ Set.Icc (0 : Fin 9 → ℝ) 1,
      Convex.convexEnvelopeOf (Set.Icc 0 1) threeCyclePolyVec x ≠
        ∑ k : Fin 5, Convex.convexEnvelopeOf (Set.Icc 0 1) (threeCycleMonom k) x :=
  let ⟨x, hx, _, _, _, hne⟩ := threeCycle_witness; ⟨x, hx, hne⟩

/-- Failure of bounded-graph convex-hull additivity for `threeCyclePoly` over `[0, 1]⁹`. -/
theorem threeCyclePoly_boundedGraph_not_sum_monomials :
    ∃ x ∈ Set.Icc (0 : Fin 9 → ℝ) 1, ∃ w : Fin 5 → ℝ,
      (∀ k, (x, w k) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (threeCycleMonom k))) ∧
      (x, ∑ k, w k) ∉ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) threeCyclePolyVec) :=
  let ⟨x, hx, w, hfac, hnot, _⟩ := threeCycle_witness; ⟨x, hx, w, hfac, hnot⟩

/-- Vectorized 4-cycle polynomial `p₄` on `Fin 12 → ℝ`. -/
def fourCyclePolyVec (x : Fin 12 → ℝ) : ℝ :=
  fourCyclePoly (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11)
theorem fourCyclePolyVec_def : fourCyclePolyVec = fun x ↦
    fourCyclePoly (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
      (x 8) (x 9) (x 10) (x 11) := by rfl
@[simp, grind =] theorem fourCyclePolyVec_apply (x : Fin 12 → ℝ) : fourCyclePolyVec x =
    fourCyclePoly (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
      (x 8) (x 9) (x 10) (x 11) := by rfl

/-- Monomial summand `k` of `fourCyclePolyVec`. -/
def fourCycleMonom (k : Fin 9) (x : Fin 12 → ℝ) : ℝ := match k with
  | 0 => x 4 * x 6 * x 5 * x 7 | 1 => -(x 4 * x 6 * x 9 * x 11)
  | 2 => -(x 8 * x 10 * x 5 * x 7) | 3 => x 8 * x 10 * x 9 * x 11
  | 4 => -(x 8 * x 6 * x 9 * x 7) | 5 => -(x 8 * x 6 * x 5 * x 11)
  | 6 => -(x 4 * x 10 * x 9 * x 7) | 7 => -(x 4 * x 10 * x 5 * x 11)
  | 8 => -(x 0 * x 1 * x 2 * x 3)
theorem fourCycleMonom_def (k : Fin 9) : fourCycleMonom k = fun x ↦ match k with
    | 0 => x 4 * x 6 * x 5 * x 7 | 1 => -(x 4 * x 6 * x 9 * x 11)
    | 2 => -(x 8 * x 10 * x 5 * x 7) | 3 => x 8 * x 10 * x 9 * x 11
    | 4 => -(x 8 * x 6 * x 9 * x 7) | 5 => -(x 8 * x 6 * x 5 * x 11)
    | 6 => -(x 4 * x 10 * x 9 * x 7) | 7 => -(x 4 * x 10 * x 5 * x 11)
    | 8 => -(x 0 * x 1 * x 2 * x 3) := by rfl
@[simp, grind =] theorem fourCycleMonom_apply (k : Fin 9) (x : Fin 12 → ℝ) :
    fourCycleMonom k x = match k with
      | 0 => x 4 * x 6 * x 5 * x 7 | 1 => -(x 4 * x 6 * x 9 * x 11)
      | 2 => -(x 8 * x 10 * x 5 * x 7) | 3 => x 8 * x 10 * x 9 * x 11
      | 4 => -(x 8 * x 6 * x 9 * x 7) | 5 => -(x 8 * x 6 * x 5 * x 11)
      | 6 => -(x 4 * x 10 * x 9 * x 7) | 7 => -(x 4 * x 10 * x 5 * x 11)
      | 8 => -(x 0 * x 1 * x 2 * x 3) := by rfl

theorem fourCyclePolyVec_eq_sum_monomials (x : Fin 12 → ℝ) :
    fourCyclePolyVec x = ∑ k : Fin 9, fourCycleMonom k x := by
  simp [fourCyclePolyVec, fourCyclePoly_def, Fin.sum_univ_succ, fourCycleMonom]; ring

private lemma fourCyclePoly_lower_bound
    {c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ : ℝ}
    (hc₁₁ : c₁₁ ∈ Set.Icc (0 : ℝ) 1) (hc₂₂ : c₂₂ ∈ Set.Icc (0 : ℝ) 1)
    (hc₃₃ : c₃₃ ∈ Set.Icc (0 : ℝ) 1) (hc₄₄ : c₄₄ ∈ Set.Icc (0 : ℝ) 1)
    (hc₁₂ : c₁₂ ∈ Set.Icc (0 : ℝ) 1) (hc₂₃ : c₂₃ ∈ Set.Icc (0 : ℝ) 1)
    (hc₃₄ : c₃₄ ∈ Set.Icc (0 : ℝ) 1) (hc₄₁ : c₄₁ ∈ Set.Icc (0 : ℝ) 1)
    (hs₁₂ : s₁₂ ∈ Set.Icc (0 : ℝ) 1) (hs₂₃ : s₂₃ ∈ Set.Icc (0 : ℝ) 1)
    (hs₃₄ : s₃₄ ∈ Set.Icc (0 : ℝ) 1) (hs₄₁ : s₄₁ ∈ Set.Icc (0 : ℝ) 1) :
    -(s₂₃ + s₄₁ + 2 * s₃₄) - c₁₁ ≤
      fourCyclePoly c₁₁ c₂₂ c₃₃ c₄₄ c₁₂ c₂₃ c₃₄ c₄₁ s₁₂ s₂₃ s₃₄ s₄₁ := by
  rw [fourCyclePoly_def]
  set A := c₁₂ * (c₂₃ * c₄₁ - s₂₃ * s₄₁) - s₁₂ * (s₂₃ * c₄₁ + c₂₃ * s₄₁)
  set B := s₁₂ * (c₂₃ * c₄₁ - s₂₃ * s₄₁) + c₁₂ * (s₂₃ * c₄₁ + c₂₃ * s₄₁)
  have hA_lo : -(s₂₃ + s₄₁) ≤ A := by
    have h3 := threeCyclePoly_lower_bound (c₁₁ := 0) (c₂₂ := 0) (c₃₃ := 0)
      ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
      hc₁₂ hc₂₃ hc₄₁ hs₁₂ hs₂₃ hs₄₁
    rw [threeCyclePoly_def] at h3; simpa [A] using h3
  have hB_hi : B ≤ 2 := by
    have hsum_le : c₂₃ * c₄₁ - s₂₃ * s₄₁ + (s₂₃ * c₄₁ + c₂₃ * s₄₁) ≤ 2 := by
      rw [show c₂₃ * c₄₁ - s₂₃ * s₄₁ + (s₂₃ * c₄₁ + c₂₃ * s₄₁) =
          c₄₁ * (c₂₃ + s₂₃) + s₄₁ * (c₂₃ - s₂₃) by ring]
      rcases le_or_gt s₂₃ c₂₃ with _ | _ <;>
        nlinarith [hc₂₃.1, hc₂₃.2, hc₄₁.1, hc₄₁.2, hs₂₃.1, hs₂₃.2, hs₄₁.1, hs₄₁.2]
    have hnn : 0 ≤ s₂₃ * c₄₁ + c₂₃ * s₄₁ :=
      add_nonneg (mul_nonneg hs₂₃.1 hc₄₁.1) (mul_nonneg hc₂₃.1 hs₄₁.1)
    rcases le_or_gt 0 (c₂₃ * c₄₁ - s₂₃ * s₄₁) with _ | hneg
    · nlinarith [hs₁₂.2, hc₁₂.2]
    · have h1 : s₁₂ * (c₂₃ * c₄₁ - s₂₃ * s₄₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs₁₂.1 hneg.le
      have h2 : s₂₃ * c₄₁ + c₂₃ * s₄₁ ≤ 2 := by
        nlinarith [hs₂₃.1, hs₂₃.2, hc₄₁.1, hc₄₁.2, hc₂₃.1, hc₂₃.2, hs₄₁.1, hs₄₁.2]
      nlinarith [hc₁₂.1, hc₁₂.2]
  have hcA : -(s₂₃ + s₄₁) ≤ c₃₄ * A := by
    have : 0 ≤ c₃₄ * (A + (s₂₃ + s₄₁)) := mul_nonneg hc₃₄.1 (by linarith)
    have : 0 ≤ (1 - c₃₄) * (s₂₃ + s₄₁) :=
      mul_nonneg (sub_nonneg.mpr hc₃₄.2) (add_nonneg hs₂₃.1 hs₄₁.1); linarith
  have hsB : -2 * s₃₄ ≤ -(s₃₄ * B) := by linarith [mul_le_mul_of_nonneg_left hB_hi hs₃₄.1]
  have hdiag : -c₁₁ ≤ -(c₁₁ * c₂₂ * c₃₃ * c₄₄) := by
    have h23 : c₂₂ * c₃₃ ≤ 1 := by nlinarith [hc₂₂.1, hc₂₂.2, hc₃₃.1, hc₃₃.2]
    have h234 : c₂₂ * c₃₃ * c₄₄ ≤ 1 := by nlinarith [mul_nonneg hc₂₂.1 hc₃₃.1, hc₄₄.1, hc₄₄.2]
    nlinarith [hc₁₁.1]
  rw [show (c₁₂ * c₃₄ - s₁₂ * s₃₄) * (c₂₃ * c₄₁ - s₂₃ * s₄₁) -
      (s₁₂ * c₃₄ + c₁₂ * s₃₄) * (s₂₃ * c₄₁ + c₂₃ * s₄₁) - c₁₁ * c₂₂ * c₃₃ * c₄₄ =
    c₃₄ * A - s₃₄ * B - c₁₁ * c₂₂ * c₃₃ * c₄₄ by dsimp [A, B]; ring]; linarith

private lemma fourCycle_witness :
    ∃ x ∈ Set.Icc (0 : Fin 12 → ℝ) 1, ∃ w : Fin 9 → ℝ,
      (∀ k, (x, w k) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (fourCycleMonom k))) ∧
      (x, ∑ k, w k) ∉ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) fourCyclePolyVec) ∧
      Convex.convexEnvelopeOf (Set.Icc 0 1) fourCyclePolyVec x ≠
        ∑ k : Fin 9, Convex.convexEnvelopeOf (Set.Icc 0 1) (fourCycleMonom k) x := by
  let x : Fin 12 → ℝ := ![0, 0, 0, 0, 1, 1 / 2, 1, 1 / 2, 1, 1 / 2, 0, 1 / 2]
  let w : Fin 9 → ℝ := ![0, -1 / 2, 0, 0, -1 / 2, -1 / 2, 0, 0, 0]
  have hx_mem : x ∈ Set.Icc (0 : Fin 12 → ℝ) 1 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [x], fun i ↦ by fin_cases i <;> norm_num [x]⟩
  have hfac : ∀ k, (x, w k) ∈
      convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (fourCycleMonom k)) := fun k ↦ by
    fin_cases k
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 0, 1, 0, 1, 1, 1, 1 / 2, 0, 1 / 2]
        ![0, 0, 0, 0, 1, 1, 1, 0, 1, 1 / 2, 0, 1 / 2] 0 0 (hv₀ := by norm_num [fourCycleMonom])
        (hv₁ := by norm_num [fourCycleMonom]) (hx := funext fun i ↦ by fin_cases i <;> norm_num [x])
        (hw := by norm_num [w])
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 0, 1, 1 / 2, 1, 1 / 2, 1, 0, 0, 0]
        ![0, 0, 0, 0, 1, 1 / 2, 1, 1 / 2, 1, 1, 0, 1] 0 (-1) (hv₀ := by norm_num [fourCycleMonom])
        (hv₁ := by norm_num [fourCycleMonom]) (hx := funext fun i ↦ by fin_cases i <;> norm_num [x])
        (hw := by norm_num [w])
    · exact subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff).mpr
        ⟨hx_mem, by norm_num [fourCycleMonom, x, w]⟩)
    · exact subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff).mpr
        ⟨hx_mem, by norm_num [fourCycleMonom, x, w]⟩)
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 0, 1, 1 / 2, 1, 0, 1, 0, 0, 1 / 2]
        ![0, 0, 0, 0, 1, 1 / 2, 1, 1, 1, 1, 0, 1 / 2] 0 (-1) (hv₀ := by norm_num [fourCycleMonom])
        (hv₁ := by norm_num [fourCycleMonom]) (hx := funext fun i ↦ by fin_cases i <;> norm_num [x])
        (hw := by norm_num [w])
    · exact unitBox_midpoint_mem_hull ![0, 0, 0, 0, 1, 0, 1, 1 / 2, 1, 1 / 2, 0, 0]
        ![0, 0, 0, 0, 1, 1, 1, 1 / 2, 1, 1 / 2, 0, 1] 0 (-1) (hv₀ := by norm_num [fourCycleMonom])
        (hv₁ := by norm_num [fourCycleMonom]) (hx := funext fun i ↦ by fin_cases i <;> norm_num [x])
        (hw := by norm_num [w])
    · exact subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff).mpr
        ⟨hx_mem, by norm_num [fourCycleMonom, x, w]⟩)
    · exact subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff).mpr
        ⟨hx_mem, by norm_num [fourCycleMonom, x, w]⟩)
    · exact subset_convexHull ℝ _ ((Convex.mem_boundedGraph_iff).mpr
        ⟨hx_mem, by norm_num [fourCycleMonom, x, w]⟩)
  let p : Fin 12 → (Fin 12 → ℝ) →ₗ[ℝ] ℝ := fun k ↦ LinearMap.proj k
  let ℓ : (Fin 12 → ℝ) →ₗ[ℝ] ℝ := -(p 9 + p 11 + (2 : ℝ) • p 10 + p 0)
  have hfail := unitBox_witness_fail fourCyclePolyVec fourCycleMonom
    (by simp only [fourCyclePolyVec_def, fourCyclePoly_def]; fun_prop)
    (fun k ↦ by simp only [fourCycleMonom_def]; fin_cases k <;> fun_prop)
    hx_mem hfac ℓ (fun y hy ↦ by
      have hc : ∀ i : Fin 12, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨hy.1 i, hy.2 i⟩
      have hlb := fourCyclePoly_lower_bound (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        (hc 6) (hc 7) (hc 8) (hc 9) (hc 10) (hc 11)
      simp only [ℓ, p, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, fourCyclePolyVec_apply]; linarith)
    (by simp [w, ℓ, p, x, Fin.sum_univ_succ]; norm_num)
  exact ⟨x, hx_mem, w, hfac, hfail.1, hfail.2⟩

/-- Failure of convex-envelope additivity for `fourCyclePoly` over `[0, 1]¹²`. -/
theorem fourCyclePoly_convexEnvelope_ne_sum_monomials :
    ∃ x ∈ Set.Icc (0 : Fin 12 → ℝ) 1,
      Convex.convexEnvelopeOf (Set.Icc 0 1) fourCyclePolyVec x ≠
        ∑ k : Fin 9, Convex.convexEnvelopeOf (Set.Icc 0 1) (fourCycleMonom k) x :=
  let ⟨x, hx, _, _, _, hne⟩ := fourCycle_witness; ⟨x, hx, hne⟩

/-- Failure of bounded-graph convex-hull additivity for `fourCyclePoly` over `[0, 1]¹²`. -/
theorem fourCyclePoly_boundedGraph_not_sum_monomials :
    ∃ x ∈ Set.Icc (0 : Fin 12 → ℝ) 1, ∃ w : Fin 9 → ℝ,
      (∀ k, (x, w k) ∈ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) (fourCycleMonom k))) ∧
      (x, ∑ k, w k) ∉ convexHull ℝ (Convex.boundedGraph (Set.Icc 0 1) fourCyclePolyVec) :=
  let ⟨x, hx, w, hfac, hnot, _⟩ := fourCycle_witness; ⟨x, hx, w, hfac, hnot⟩

end CyclePolynomialApplications

end Papers.arxiv_2604_00664

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2606_05871.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segment Balance and the Linear Pooling Commutative Monoid

Formalization of Section 2 (`sec:balance`) and the corresponding extended proofs in Appendix
`app:proofs` of *Compositional Boundaries for Density Fusion*: characterization of
segment-balancing points for norm-induced dissimilarities, the additive coordinate
representation $\eta$, the commutative monoid structure on $\widehat{\mathcal{P}}$ (and on
convex subclasses), and tree-independent finite aggregation.

## Main declarations

- `normDist`: norm-induced dissimilarity $\Delta(p, q) = \|p - q\|$ valued in $\mathbb{R}_{\ge 0}
  \cup \{\infty\}$.
- `norm_segmentBalancing_iff`, `thm_norm_characterization_ne`, `thm_norm_characterization_eq`:
  uniqueness of $t^* = w_b / (w_a + w_b)$ for distinct endpoints and density uniqueness for
  coincident endpoints (`thm:norm-characterization`).
- `linearPoolRep_op`, `linearPoolOp_comm`, `linearPoolOp_assoc`, `linearPoolOp_mem_convex`:
  additive representation and monoid axioms for normalized weighted linear pooling
  (`prop:monoid`).
- `commMonoid_weightedState`, `commMonoid_weightedState_convex`: `CommMonoid` structures on
  $\widehat{\mathcal{P}}$ and on convex density subclasses.
- `AggTree.map`, `prop_monoid_tree_eval`, `prop_monoid_tree_eval_perm`: evaluation of arbitrary
  binary aggregation trees to $(\sum w_i, (\sum w_i)^{-1} \sum w_i p_i)$ and permutation/shape
  invariance (`prop:monoid`).

## Source correspondence

- `main.tex`, Section 2 (`sec:balance`): Theorem `\ref{thm:norm-characterization}`
  (Equations `(eq:norm-solution)`), Proposition `\ref{prop:monoid}` (Equations
  `(eq:additive-representation)` and `(eq:finite-fusion)`).
- `main.tex`, Appendix `app:proofs`: Extended proofs of Theorem `\ref{thm:norm-characterization}`
  and Proposition `\ref{prop:monoid}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

open scoped ENNReal

section NormCharacterization

/-- Norm-induced dissimilarity $\Delta(p, q) = \|p - q\|$ valued in $\mathbb{R}_{\ge 0} \cup
\{\infty\}$. -/
noncomputable def normDist {E : Type*} [SeminormedAddCommGroup E] (p q : E) : ℝ≥0∞ :=
  ENNReal.ofReal ‖p - q‖

/-- Definitional expansion of `normDist`. -/
theorem normDist_def {E : Type*} [SeminormedAddCommGroup E] (p q : E) :
    normDist p q = ENNReal.ofReal ‖p - q‖ := by
  simp [normDist]

/-- Norm-induced dissimilarity is always finite. -/
@[simp]
theorem normDist_ne_top {E : Type*} [SeminormedAddCommGroup E] (p q : E) :
    normDist p q ≠ ⊤ := by
  rw [normDist_def]
  exact ENNReal.ofReal_ne_top

/-- Norm-induced dissimilarity vanishes on identical points. -/
@[simp]
theorem normDist_self {E : Type*} [SeminormedAddCommGroup E] (p : E) :
    normDist p p = 0 := by
  simp [normDist_def]

/-- Distance from `pa` to `[pa, pb]_t` is `|t| * ‖pb - pa‖`. -/
theorem normDist_left_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (pa pb : E) (t : ℝ) :
    normDist pa (segment pa pb t) = ENNReal.ofReal (|t| * ‖pb - pa‖) := by
  rw [normDist_def, ← norm_sub_rev, segment_sub_left, norm_smul, Real.norm_eq_abs]

/-- Distance from `pb` to `[pa, pb]_t` is `|1 - t| * ‖pb - pa‖`. -/
theorem normDist_right_segment {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (pa pb : E) (t : ℝ) :
    normDist pb (segment pa pb t) = ENNReal.ofReal (|1 - t| * ‖pb - pa‖) := by
  rw [normDist_def, ← norm_sub_rev, segment_sub_right, norm_smul, Real.norm_eq_abs,
    norm_sub_rev]

/-- Segment-balancing characterization for a seminormed space when `‖pa - pb‖ ≠ 0`. -/
theorem norm_segmentBalancing_iff_of_norm_ne_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) {pa pb : E}
    (hne : ‖pa - pb‖ ≠ 0) (t : ℝ) :
    IsSegmentBalancing normDist wa wb pa pb t ↔ t = wb / (wa + wb) := by
  have hnorm_pos : 0 < ‖pb - pa‖ := by
    rw [norm_sub_rev]
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hwab_pos : 0 < wa + wb := add_pos hwa hwb
  constructor
  · rw [isSegmentBalancing_iff]
    rintro ⟨⟨ht0, ht1⟩, _, _, hbal⟩
    rw [normDist_left_segment, normDist_right_segment,
      abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1),
      ← ENNReal.ofReal_mul hwa.le, ← ENNReal.ofReal_mul hwb.le] at hbal
    have hreal : wa * (t * ‖pb - pa‖) = wb * ((1 - t) * ‖pb - pa‖) :=
      (ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg hwa.le (mul_nonneg ht0 hnorm_pos.le))
        (mul_nonneg hwb.le (mul_nonneg (sub_nonneg.mpr ht1) hnorm_pos.le))).mp hbal
    have hlin : wa * t = wb * (1 - t) := by
      have hmul : (wa * t) * ‖pb - pa‖ = (wb * (1 - t)) * ‖pb - pa‖ := by linarith
      exact mul_right_cancel₀ hnorm_pos.ne' hmul
    rw [eq_div_iff hwab_pos.ne']
    linarith
  · rintro rfl
    have ht0 : 0 ≤ wb / (wa + wb) := div_nonneg hwb.le hwab_pos.le
    have ht1 : wb / (wa + wb) ≤ 1 := (div_le_one hwab_pos).mpr (by linarith)
    rw [isSegmentBalancing_iff]
    refine ⟨⟨ht0, ht1⟩, normDist_ne_top _ _, normDist_ne_top _ _, ?_⟩
    rw [normDist_left_segment, normDist_right_segment,
      abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1),
      ← ENNReal.ofReal_mul hwa.le, ← ENNReal.ofReal_mul hwb.le]
    congr 1
    field_simp [hwab_pos.ne']
    ring

/-- Full segment-balancing characterization for norm-induced dissimilarities
(`thm:norm-characterization`). -/
theorem norm_segmentBalancing_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) (pa pb : E) (t : ℝ) :
    IsSegmentBalancing normDist wa wb pa pb t ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ (pa ≠ pb → t = wb / (wa + wb)) := by
  by_cases hp : pa = pb
  · subst hp
    simp [isSegmentBalancing_iff]
  · have hne : ‖pa - pb‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
    rw [norm_segmentBalancing_iff_of_norm_ne_zero hwa hwb hne]
    have hwab_pos : 0 < wa + wb := add_pos hwa hwb
    constructor
    · rintro rfl
      exact ⟨⟨div_nonneg hwb.le hwab_pos.le, (div_le_one hwab_pos).mpr (by linarith)⟩, fun _ ↦ rfl⟩
    · rintro ⟨_, h⟩
      exact h hp

/-- Distinct-endpoint branch of `thm:norm-characterization`: when `pa ≠ pb`, `t^* = wb / (wa + wb)`
is the unique segment-balancing point, and the fused density is the normalized weighted average. -/
theorem thm_norm_characterization_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) {pa pb : E} (hp : pa ≠ pb) (t : ℝ) :
    (IsSegmentBalancing normDist wa wb pa pb t ↔ t = wb / (wa + wb)) ∧
      segment pa pb (wb / (wa + wb)) = (wa / (wa + wb)) • pa + (wb / (wa + wb)) • pb := by
  have hwab_pos : 0 < wa + wb := add_pos hwa hwb
  have hwab_ne : wa + wb ≠ 0 := hwab_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [norm_segmentBalancing_iff hwa hwb pa pb t]
    constructor
    · rintro ⟨_, h⟩
      exact h hp
    · rintro rfl
      exact ⟨⟨div_nonneg hwb.le hwab_pos.le, (div_le_one hwab_pos).mpr (by linarith)⟩, fun _ ↦ rfl⟩
  · rw [segment_def]
    have h1 : 1 - wb / (wa + wb) = wa / (wa + wb) := by
      field_simp [hwab_ne]
      ring
    rw [h1]

/-- Coincident-endpoint branch of `thm:norm-characterization`: when `pa = pb`, every `t ∈ [0, 1]`
(in particular both `0` and `1`) is a segment-balancing point, and every segment-balancing point
yields the unique fused density `pa`. -/
theorem thm_norm_characterization_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {wa wb : ℝ} {pa pb : E} (hp : pa = pb) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSegmentBalancing normDist wa wb pa pb t) ∧
      IsSegmentBalancing normDist wa wb pa pb 0 ∧
      IsSegmentBalancing normDist wa wb pa pb 1 ∧
      (∀ t, IsSegmentBalancing normDist wa wb pa pb t → segment pa pb t = pa) := by
  subst hp
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSegmentBalancing normDist wa wb pa pa t := by
    intro t ht
    simp [isSegmentBalancing_iff, ht.1, ht.2]
  refine ⟨hmem, hmem 0 ⟨le_rfl, zero_le_one⟩, hmem 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro t _
  simp

end NormCharacterization

section LinearPoolingMonoid

/-- Additive coordinate representation homomorphism property (`prop:monoid`, Eq.
`(eq:additive-representation)`): $\eta(x \oplus y) = \eta(x) + \eta(y)$. -/
theorem linearPoolRep_op {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : WeightedState E) :
    linearPoolRep (linearPoolOp x y) = linearPoolRep x + linearPoolRep y := by
  cases x with
  | identity => simp
  | state wa hwa pa =>
    cases y with
    | identity => simp
    | state wb hwb pb =>
      have hwab : wa + wb ≠ 0 := (add_pos hwa hwb).ne'
      simp only [linearPoolOp_state_state, linearPoolRep_state, Prod.mk_add_mk, Prod.mk.injEq,
        true_and]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwab, mul_div_cancel₀ _ hwab]

/-- Injectivity of the additive coordinate representation $\eta$. -/
theorem linearPoolRep_injective {E : Type*} [AddCommGroup E] [Module ℝ E] :
    Function.Injective (linearPoolRep : WeightedState E → ℝ × E) := by
  intro x y hxy
  cases x with
  | identity =>
    cases y with
    | identity => rfl
    | state wb hwb pb =>
      simp only [linearPoolRep_identity, linearPoolRep_state, Prod.mk.injEq] at hxy
      exact absurd hxy.1 hwb.ne
  | state wa hwa pa =>
    cases y with
    | identity =>
      simp only [linearPoolRep_state, linearPoolRep_identity, Prod.mk.injEq] at hxy
      exact absurd hxy.1 hwa.ne'
    | state wb hwb pb =>
      simp only [linearPoolRep_state, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, hsmul⟩
      rw [WeightedState.state_inj]
      refine ⟨rfl, ?_⟩
      have hinv := congrArg (fun v : E ↦ wa⁻¹ • v) hsmul
      simpa [smul_smul, hwa.ne'] using hinv

/-- Commutativity of normalized weighted linear pooling (`prop:monoid`). -/
theorem linearPoolOp_comm {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : WeightedState E) :
    linearPoolOp x y = linearPoolOp y x := by
  apply linearPoolRep_injective
  rw [linearPoolRep_op, linearPoolRep_op, add_comm]

/-- Associativity of normalized weighted linear pooling (`prop:monoid`). -/
theorem linearPoolOp_assoc {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : WeightedState E) :
    linearPoolOp (linearPoolOp x y) z = linearPoolOp x (linearPoolOp y z) := by
  apply linearPoolRep_injective
  simp only [linearPoolRep_op, add_assoc]

/-- Closure of a convex density class `S` under normalized weighted linear pooling
(`prop:monoid`). -/
theorem linearPoolOp_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {x y : WeightedState E}
    (hx : ∀ w hw p, x = .state w hw p → p ∈ S)
    (hy : ∀ w hw p, y = .state w hw p → p ∈ S) :
    ∀ w hw p, linearPoolOp x y = .state w hw p → p ∈ S := by
  cases x with
  | identity =>
    simpa using hy
  | state wa hwa pa =>
    cases y with
    | identity =>
      simpa using hx
    | state wb hwb pb =>
      intro w hw p hEq
      rw [linearPoolOp_state_state, WeightedState.state_inj] at hEq
      rcases hEq with ⟨_, rfl⟩
      have hwab : 0 < wa + wb := add_pos hwa hwb
      have hpa : pa ∈ S := hx wa hwa pa rfl
      have hpb : pb ∈ S := hy wb hwb pb rfl
      have hsum : wa / (wa + wb) + wb / (wa + wb) = 1 := by
        field_simp [hwab.ne']
      exact hS hpa hpb (div_nonneg hwa.le hwab.le) (div_nonneg hwb.le hwab.le) hsum

/-- Commutative monoid structure $(\widehat{\mathcal{P}}, \oplus, \mathbf{e})$ induced by
normalized weighted linear pooling (`prop:monoid`). -/
@[expose, instance_reducible]
noncomputable def commMonoid_weightedState (E : Type*) [AddCommGroup E] [Module ℝ E] :
    CommMonoid (WeightedState E) where
  mul := linearPoolOp
  mul_assoc := linearPoolOp_assoc
  one := .identity
  one_mul := linearPoolOp_identity_left
  mul_one := linearPoolOp_identity_right
  mul_comm := linearPoolOp_comm

/-- Multiplication in `commMonoid_weightedState` is `linearPoolOp`. -/
@[simp]
theorem commMonoid_weightedState_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : WeightedState E) :
    @HMul.hMul _ _ _ (@instHMul _ (commMonoid_weightedState E).toMul) x y = linearPoolOp x y :=
  rfl

/-- Identity element in `commMonoid_weightedState` is `WeightedState.identity`. -/
@[simp]
theorem commMonoid_weightedState_one {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @OfNat.ofNat (WeightedState E) 1
      (@One.toOfNat1 _ (commMonoid_weightedState E).toOne) = .identity :=
  rfl

/-- Commutative monoid structure on the subtype of extended weighted states whose densities lie
in a convex set `S` (`prop:monoid`). -/
@[expose, instance_reducible]
noncomputable def commMonoid_weightedState_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    CommMonoid {x : WeightedState E // ∀ w hw p, x = .state w hw p → p ∈ S} where
  mul x y := ⟨linearPoolOp x.1 y.1, linearPoolOp_mem_convex hS x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (linearPoolOp_assoc x.1 y.1 z.1)
  one := ⟨.identity, fun _ _ _ h ↦ nomatch h⟩
  one_mul x := Subtype.ext (linearPoolOp_identity_left x.1)
  mul_one x := Subtype.ext (linearPoolOp_identity_right x.1)
  mul_comm x y := Subtype.ext (linearPoolOp_comm x.1 y.1)

/-- Map a function across all leaf labels of a binary aggregation tree. -/
def AggTree.map {α β : Type*} (f : α → β) : AggTree α → AggTree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

/-- Mapping over a single leaf. -/
@[simp]
theorem AggTree.map_leaf {α β : Type*} (f : α → β) (a : α) :
    (AggTree.leaf a).map f = .leaf (f a) := by
  simp [AggTree.map]

/-- Mapping over an internal node. -/
@[simp]
theorem AggTree.map_node {α β : Type*} (f : α → β) (l r : AggTree α) :
    (AggTree.node l r).map f = .node (l.map f) (r.map f) := by
  simp [AggTree.map]

/-- Leaf list of a mapped tree. -/
@[simp]
theorem AggTree.leaves_map {α β : Type*} (f : α → β) (t : AggTree α) :
    (t.map f).leaves = t.leaves.map f := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr => simp [ihl, ihr]

private theorem linearPoolRep_tree_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : AggTree ({w : ℝ // 0 < w} × E)) :
    linearPoolRep ((T.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval linearPoolOp) =
      ((T.leaves.map (fun x ↦ x.1.1)).sum, (T.leaves.map (fun x ↦ x.1.1 • x.2)).sum) := by
  induction T with
  | leaf x => simp
  | node l r ihl ihr =>
    rw [AggTree.map_node, AggTree.eval_node, linearPoolRep_op, ihl, ihr, Prod.mk_add_mk,
      AggTree.leaves_node, List.map_append, List.map_append, List.sum_append, List.sum_append]

private theorem sum_pos_of_mem_pos {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 < f x) :
    ∀ (l : List α), l ≠ [] → 0 < (l.map f).sum
  | [], h => False.elim (h rfl)
  | [a], _ => by simpa using hf a
  | a :: b :: rest, _ => by
    have hrest : 0 < ((b :: rest).map f).sum :=
      sum_pos_of_mem_pos f hf (b :: rest) (List.cons_ne_nil b rest)
    simpa using add_pos (hf a) hrest

/-- Total leaf weight of any non-empty aggregation tree of positive weighted states is positive. -/
theorem totalWeight_pos {E : Type*} (T : AggTree ({w : ℝ // 0 < w} × E)) :
    0 < (T.leaves.map (fun x ↦ x.1.1)).sum :=
  sum_pos_of_mem_pos (fun x ↦ x.1.1) (fun x ↦ x.1.2) T.leaves T.leaves_ne_nil

/-- Closed-form evaluation of an arbitrary binary aggregation tree of positive weighted states
under normalized weighted linear pooling (`prop:monoid`, Eq. `(eq:finite-fusion)`). -/
theorem prop_monoid_tree_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : AggTree ({w : ℝ // 0 < w} × E)) :
    (T.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval linearPoolOp =
      .state (T.leaves.map (fun x ↦ x.1.1)).sum (totalWeight_pos T)
        (((T.leaves.map (fun x ↦ x.1.1)).sum)⁻¹ •
          (T.leaves.map (fun x ↦ x.1.1 • x.2)).sum) := by
  apply linearPoolRep_injective
  have hW : (T.leaves.map (fun x ↦ x.1.1)).sum ≠ 0 := (totalWeight_pos T).ne'
  rw [linearPoolRep_tree_eval, linearPoolRep_state, smul_smul, mul_inv_cancel₀ hW, one_smul]

/-- Order and parenthesization invariance (`prop:monoid`): any two binary aggregation trees with
permuted leaf lists evaluate to the exact same weighted state under `linearPoolOp`. -/
theorem prop_monoid_tree_eval_perm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T₁ T₂ : AggTree ({w : ℝ // 0 < w} × E)} (hperm : T₁.leaves.Perm T₂.leaves) :
    (T₁.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval linearPoolOp =
      (T₂.map (fun x ↦ WeightedState.state x.1.1 x.1.2 x.2)).eval linearPoolOp := by
  rw [prop_monoid_tree_eval T₁, prop_monoid_tree_eval T₂, WeightedState.state_inj]
  have hW : (T₁.leaves.map (fun x ↦ x.1.1)).sum = (T₂.leaves.map (fun x ↦ x.1.1)).sum :=
    (hperm.map _).sum_eq
  have hS : (T₁.leaves.map (fun x ↦ x.1.1 • x.2)).sum =
      (T₂.leaves.map (fun x ↦ x.1.1 • x.2)).sum :=
    (hperm.map _).sum_eq
  exact ⟨hW, by rw [hW, hS]⟩

/-- Additive representation of any binary aggregation tree in $\widehat{\mathcal{P}}$ (including
formal identity elements $\mathbf{e}$). -/
theorem linearPoolRep_tree_eval_any {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : AggTree (WeightedState E)) :
    linearPoolRep (T.eval linearPoolOp) =
      ((T.leaves.map (fun x ↦ (linearPoolRep x).1)).sum,
        (T.leaves.map (fun x ↦ (linearPoolRep x).2)).sum) := by
  induction T with
  | leaf x => simp
  | node l r ihl ihr =>
    rw [AggTree.eval_node, linearPoolRep_op, ihl, ihr, Prod.mk_add_mk,
      AggTree.leaves_node, List.map_append, List.map_append, List.sum_append, List.sum_append]

/-- Squared-norm dissimilarity $\Delta(p, q) = \|p - q\|^2$ (`main.tex`, Section 2, line 277). -/
noncomputable def sqNormDist {E : Type*} [SeminormedAddCommGroup E] (p q : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖p - q‖ ^ 2)

/-- Definitional expansion of `sqNormDist`. -/
theorem sqNormDist_def {E : Type*} [SeminormedAddCommGroup E] (p q : E) :
    sqNormDist p q = ENNReal.ofReal (‖p - q‖ ^ 2) := by
  simp [sqNormDist]

/-- Squared-norm segment balancing (`main.tex`, Section 2, line 277): for $\Delta(p, q) =
\|p - q\|^2$ and $p_a \ne p_b$, the unique segment-balancing point is
$t^* = \sqrt{w_b} / (\sqrt{w_a} + \sqrt{w_b})$. -/
theorem sqNorm_segmentBalancing_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {wa wb : ℝ} (hwa : 0 < wa) (hwb : 0 < wb) {pa pb : E} (hp : pa ≠ pb) (t : ℝ) :
    IsSegmentBalancing sqNormDist wa wb pa pb t ↔
      t = Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb) := by
  have hnorm_pos : 0 < ‖pb - pa‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have hnorm_sq_pos : 0 < ‖pb - pa‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsa : 0 < Real.sqrt wa := Real.sqrt_pos.mpr hwa
  have hsb : 0 < Real.sqrt wb := Real.sqrt_pos.mpr hwb
  have hsab_pos : 0 < Real.sqrt wa + Real.sqrt wb := add_pos hsa hsb
  have htStar_bounds : 0 ≤ Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb) ∧
      Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb) ≤ 1 :=
    ⟨div_nonneg hsb.le hsab_pos.le,
      (div_le_one hsab_pos).mpr (le_add_of_nonneg_left hsa.le)⟩
  constructor
  · rw [isSegmentBalancing_iff]
    rintro ⟨⟨ht0, ht1⟩, _, _, hbal⟩
    rw [sqNormDist_def, sqNormDist_def, norm_sub_rev pa, norm_sub_rev pb] at hbal
    simp only [segment_sub_left, segment_sub_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1), mul_pow] at hbal
    rw [norm_sub_rev pa pb, ← ENNReal.ofReal_mul hwa.le, ← ENNReal.ofReal_mul hwb.le] at hbal
    have hreal : wa * (t ^ 2 * ‖pb - pa‖ ^ 2) = wb * ((1 - t) ^ 2 * ‖pb - pa‖ ^ 2) :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hbal
    have hquad : wa * t ^ 2 = wb * (1 - t) ^ 2 := by
      have hmul : (wa * t ^ 2) * ‖pb - pa‖ ^ 2 = (wb * (1 - t) ^ 2) * ‖pb - pa‖ ^ 2 := by
        linarith
      exact mul_right_cancel₀ hnorm_sq_pos.ne' hmul
    have hsq_eq : (Real.sqrt wa * t) ^ 2 = (Real.sqrt wb * (1 - t)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hwa.le, Real.sq_sqrt hwb.le]
      exact hquad
    have hlin : Real.sqrt wa * t = Real.sqrt wb * (1 - t) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact hpos
      · have h1 : 0 ≤ Real.sqrt wa * t := mul_nonneg hsa.le ht0
        have h2 : 0 ≤ Real.sqrt wb * (1 - t) := mul_nonneg hsb.le (sub_nonneg.mpr ht1)
        linarith
    rw [eq_div_iff hsab_pos.ne']
    linarith
  · rintro rfl
    rw [isSegmentBalancing_iff]
    refine ⟨htStar_bounds, ?_, ?_, ?_⟩
    · rw [sqNormDist_def]; exact ENNReal.ofReal_ne_top
    · rw [sqNormDist_def]; exact ENNReal.ofReal_ne_top
    · rw [sqNormDist_def, sqNormDist_def, norm_sub_rev pa, norm_sub_rev pb]
      simp only [segment_sub_left, segment_sub_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg htStar_bounds.1, abs_of_nonneg (sub_nonneg.mpr htStar_bounds.2), mul_pow]
      rw [norm_sub_rev pa pb, ← ENNReal.ofReal_mul hwa.le, ← ENNReal.ofReal_mul hwb.le]
      congr 1
      have h1 : 1 - Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb) =
          Real.sqrt wa / (Real.sqrt wa + Real.sqrt wb) := by
        field_simp [hsab_pos.ne']
        ring
      rw [h1]
      have hwa_sq : wa = (Real.sqrt wa) ^ 2 := (Real.sq_sqrt hwa.le).symm
      have hwb_sq : wb = (Real.sqrt wb) ^ 2 := (Real.sq_sqrt hwb.le).symm
      calc wa * ((Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb)) ^ 2 * ‖pb - pa‖ ^ 2)
          = (Real.sqrt wa) ^ 2 *
              ((Real.sqrt wb / (Real.sqrt wa + Real.sqrt wb)) ^ 2 * ‖pb - pa‖ ^ 2) := by
            conv_lhs => arg 1; rw [hwa_sq]
        _ = (Real.sqrt wb) ^ 2 *
              ((Real.sqrt wa / (Real.sqrt wa + Real.sqrt wb)) ^ 2 * ‖pb - pa‖ ^ 2) := by
            field_simp [hsab_pos.ne']
        _ = wb * ((Real.sqrt wa / (Real.sqrt wa + Real.sqrt wb)) ^ 2 * ‖pb - pa‖ ^ 2) := by
            conv_rhs => arg 1; rw [hwb_sq]

end LinearPoolingMonoid

end Papers.arxiv_2606_05871

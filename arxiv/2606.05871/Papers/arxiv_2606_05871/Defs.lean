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

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Density

/-!
# Compositional Density Fusion: Core Definitions and Canonical Carriers

Core definitions for weighted probability density states, mixture segments, segment-balancing
dissimilarities, binary aggregation trees, normalized weighted linear pooling, and
transformed-weight pooling rules.

## Main declarations

- `AggTree`, `AggTree.eval`, `AggTree.leaves`: non-empty binary aggregation trees and bottom-up
  evaluation along a binary fusion rule.
- `WeightedState`: extended weighted density state space $\widehat{\mathcal{P}} =
  (\mathbb{R}_{>0} \times \mathcal{P}) \cup \{\mathbf{e}\}$.
- `segment`: convex mixture segment $[p, q]_t = (1 - t)p + tq$.
- `IsPDF`, `IsPosPDF`, `densityMeasure`: probability density predicates and induced measures.
- `IsSegmentBalancing`: endpoint-to-candidate segment-balancing condition
  $w_a \Delta(p_a, [p_a, p_b]_{t^*}) = w_b \Delta(p_b, [p_a, p_b]_{t^*})$.
- `linearPoolOp`, `linearPoolRep`, `transformedPoolOp`: additive-weight linear pooling $\oplus$,
  its linear coordinate representation $\eta$, and transformed-weight pooling $\oplus_g$.

## Source correspondence

- `main.tex`, Section 2 (`sec:balance`), Equations `(eq:segment)`, `(eq:oplus)`, and Definition
  `\ref{def:segment-balance}` (`eq:balance`).
- `main.tex`, Section 3 (`sec:algebra`), Equation `(eq:effective-weight-rule)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

open MeasureTheory
open scoped ENNReal

section AggTree

/-- A non-empty binary aggregation tree with leaf labels in `α`. -/
inductive AggTree (α : Type*) where
  | leaf (val : α) : AggTree α
  | node (left right : AggTree α) : AggTree α
  deriving DecidableEq

/-- Bottom-up evaluation of a binary aggregation tree under a binary operation `op`. -/
def AggTree.eval {α : Type*} (op : α → α → α) : AggTree α → α
  | .leaf a => a
  | .node l r => op (l.eval op) (r.eval op)

/-- Unfolding formula for `AggTree.eval`. -/
theorem AggTree.eval_def {α : Type*} (op : α → α → α) (t : AggTree α) :
    t.eval op = match t with
      | .leaf a => a
      | .node l r => op (l.eval op) (r.eval op) := by
  cases t <;> simp [AggTree.eval]

/-- Evaluating a single leaf returns its label. -/
@[simp]
theorem AggTree.eval_leaf {α : Type*} (op : α → α → α) (a : α) :
    (AggTree.leaf a).eval op = a := by
  simp [AggTree.eval]

/-- Evaluating an internal node applies `op` to the evaluations of its two children. -/
@[simp]
theorem AggTree.eval_node {α : Type*} (op : α → α → α) (l r : AggTree α) :
    (AggTree.node l r).eval op = op (l.eval op) (r.eval op) := by
  simp [AggTree.eval]

/-- Left-to-right list of leaf labels of a binary aggregation tree. -/
def AggTree.leaves {α : Type*} : AggTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Leaf list of a single leaf. -/
@[simp]
theorem AggTree.leaves_leaf {α : Type*} (a : α) :
    (AggTree.leaf a).leaves = [a] := by
  simp [AggTree.leaves]

/-- Leaf list of an internal node is the concatenation of child leaf lists. -/
@[simp]
theorem AggTree.leaves_node {α : Type*} (l r : AggTree α) :
    (AggTree.node l r).leaves = l.leaves ++ r.leaves := by
  simp [AggTree.leaves]

/-- Every binary aggregation tree has a non-empty list of leaves. -/
theorem AggTree.leaves_ne_nil {α : Type*} (t : AggTree α) : t.leaves ≠ [] := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    simp [ihl]

/-- Fold a non-empty list left-to-right using `op`. -/
def foldNonempty {α : Type*} (op : α → α → α) : (l : List α) → l ≠ [] → α
  | [], h => False.elim (h rfl)
  | [a], _ => a
  | a :: b :: rest, _ => op a (foldNonempty op (b :: rest) (List.cons_ne_nil b rest))

/-- Unfolding lemma for `foldNonempty` on a singleton list. -/
@[simp]
theorem foldNonempty_singleton {α : Type*} (op : α → α → α) (a : α) :
    foldNonempty op [a] (List.cons_ne_nil a []) = a := by
  simp [foldNonempty]

/-- Unfolding lemma for `foldNonempty` on a list of length at least two. -/
@[simp]
theorem foldNonempty_cons_cons {α : Type*} (op : α → α → α) (a b : α) (rest : List α) :
    foldNonempty op (a :: b :: rest) (List.cons_ne_nil a _) =
      op a (foldNonempty op (b :: rest) (List.cons_ne_nil b rest)) := by
  simp [foldNonempty]

/-- For an associative binary operation, `foldNonempty` distributes over list append. -/
theorem foldNonempty_append_of_assoc {α : Type*} {op : α → α → α}
    (hop : ∀ x y z, op (op x y) z = op x (op y z)) :
    ∀ (l₁ l₂ : List α) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      foldNonempty op (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
        op (foldNonempty op l₁ h₁) (foldNonempty op l₂ h₂)
  | [], _, h₁, _ => False.elim (h₁ rfl)
  | [a], b :: rest, _, _ => by
    simp [foldNonempty]
  | a :: c :: rest₁, l₂, _, h₂ => by
    have hne : (c :: rest₁) ++ l₂ ≠ [] := by simp
    have ih := foldNonempty_append_of_assoc hop (c :: rest₁) l₂ (List.cons_ne_nil c rest₁) h₂
    calc
      foldNonempty op ((a :: c :: rest₁) ++ l₂) _
          = op a (foldNonempty op ((c :: rest₁) ++ l₂) hne) := by simp
      _ = op a (op (foldNonempty op (c :: rest₁) (List.cons_ne_nil c rest₁))
            (foldNonempty op l₂ h₂)) := by rw [ih]
      _ = op (op a (foldNonempty op (c :: rest₁) (List.cons_ne_nil c rest₁)))
            (foldNonempty op l₂ h₂) := (hop _ _ _).symm

/-- For an associative operation, evaluating any binary aggregation tree depends only on its
ordered list of leaves. -/
theorem AggTree.eval_eq_foldNonempty_of_assoc {α : Type*} {op : α → α → α}
    (hop : ∀ x y z, op (op x y) z = op x (op y z)) (t : AggTree α) :
    t.eval op = foldNonempty op t.leaves t.leaves_ne_nil := by
  induction t with
  | leaf a => simp
  | node l r ihl ihr =>
    rw [AggTree.eval_node, ihl, ihr,
      ← foldNonempty_append_of_assoc hop l.leaves r.leaves l.leaves_ne_nil r.leaves_ne_nil]
    simp

end AggTree

section WeightedStates

/-- Extended weighted density state space $\widehat{\mathcal{P}} =
$(\mathbb{R}_{>0} \times \mathcal{P}) \cup \{\mathbf{e}\}$. -/
inductive WeightedState (P : Type*) where
  | identity : WeightedState P
  | state (weight : ℝ) (hweight : 0 < weight) (pdf : P) : WeightedState P

/-- Two positive weighted states are equal iff their weights and densities coincide. -/
theorem WeightedState.state_inj {P : Type*} {w₁ w₂ : ℝ} {hw₁ : 0 < w₁} {hw₂ : 0 < w₂}
    {p₁ p₂ : P} :
    WeightedState.state w₁ hw₁ p₁ = WeightedState.state w₂ hw₂ p₂ ↔ w₁ = w₂ ∧ p₁ = p₂ := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The formal identity element is distinct from every positive weighted state. -/
@[simp]
theorem WeightedState.identity_ne_state {P : Type*} (w : ℝ) (hw : 0 < w) (p : P) :
    (WeightedState.identity : WeightedState P) ≠ WeightedState.state w hw p := by
  intro h
  cases h

/-- Every positive weighted state is distinct from the formal identity element. -/
@[simp]
theorem WeightedState.state_ne_identity {P : Type*} (w : ℝ) (hw : 0 < w) (p : P) :
    WeightedState.state w hw p ≠ (WeightedState.identity : WeightedState P) := by
  intro h
  cases h

end WeightedStates

section SegmentAndMeasures

/-- Mixture segment $[p, q]_t = (1 - t)p + tq$ in a real vector space. -/
def segment {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) (t : ℝ) : E :=
  (1 - t) • p + t • q

/-- Definitional expansion of `segment`. -/
theorem segment_def {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) (t : ℝ) :
    segment p q t = (1 - t) • p + t • q := by
  simp [segment]

/-- At `t = 0`, the segment point is the left endpoint `p`. -/
@[simp]
theorem segment_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) :
    segment p q 0 = p := by
  simp [segment_def]

/-- At `t = 1`, the segment point is the right endpoint `q`. -/
@[simp]
theorem segment_one {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) :
    segment p q 1 = q := by
  simp [segment_def]

/-- A degenerate segment with equal endpoints is constant. -/
@[simp]
theorem segment_self {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E) (t : ℝ) :
    segment p p t = p := by
  rw [segment_def, ← add_smul]
  simp

/-- Displacement from the left endpoint: $[p, q]_t - p = t (q - p)$. -/
theorem segment_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) (t : ℝ) :
    segment p q t - p = t • (q - p) := by
  rw [segment_def, sub_smul, one_smul, smul_sub]
  abel

/-- Displacement from the right endpoint: $[p, q]_t - q = (1 - t) (p - q)$. -/
theorem segment_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E) (t : ℝ) :
    segment p q t - q = (1 - t) • (p - q) := by
  simp only [segment_def, sub_smul, one_smul, smul_sub]
  abel

/-- Convex sets are closed under mixture segments for $t \in [0, 1]$. -/
theorem segment_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segment p q t ∈ S :=
  hS hp hq (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- A probability density function on `(Ω, μ)`: `μ`-a.e. strongly measurable, `μ`-a.e.
non-negative, and integrating to `1`. -/
def IsPDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) : Prop :=
  AEStronglyMeasurable p μ ∧ (∀ᵐ x ∂μ, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1

/-- Definitional characterization of `IsPDF`. -/
theorem isPDF_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    IsPDF μ p ↔ AEStronglyMeasurable p μ ∧ (∀ᵐ x ∂μ, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1 :=
  Iff.rfl

/-- A strictly positive `μ`-a.e. probability density function on `(Ω, μ)`. -/
def IsPosPDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) : Prop :=
  AEStronglyMeasurable p μ ∧ (∀ᵐ x ∂μ, 0 < p x) ∧ ∫ x, p x ∂μ = 1

/-- Definitional characterization of `IsPosPDF`. -/
theorem isPosPDF_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    IsPosPDF μ p ↔ AEStronglyMeasurable p μ ∧ (∀ᵐ x ∂μ, 0 < p x) ∧ ∫ x, p x ∂μ = 1 :=
  Iff.rfl

/-- Every `μ`-a.e. positive PDF is a PDF. -/
theorem IsPosPDF.isPDF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    (hp : IsPosPDF μ p) : IsPDF μ p :=
  ⟨hp.1, hp.2.1.mono fun _ hx ↦ hx.le, hp.2.2⟩

/-- A PDF is Bochner integrable with respect to `μ`. -/
theorem IsPDF.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → ℝ}
    (hp : IsPDF μ p) : Integrable p μ :=
  integrable_of_integral_eq_one hp.2.2

/-- The measure `p • μ = μ.withDensity (fun x ↦ ENNReal.ofReal (p x))` induced by a density `p`. -/
noncomputable def densityMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    Measure Ω :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (p x))

/-- Definitional expansion of `densityMeasure`. -/
theorem densityMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) :
    densityMeasure μ p = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  simp [densityMeasure]

/-- A density measure is absolutely continuous with respect to the base measure `μ`. -/
theorem densityMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → ℝ) :
    densityMeasure μ p ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- If `p` is a PDF on `(Ω, μ)`, then `densityMeasure μ p` is a probability measure. -/
theorem IsPDF.isProbabilityMeasure_densityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ℝ} (hp : IsPDF μ p) :
    IsProbabilityMeasure (densityMeasure μ p) where
  measure_univ := by
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrable hp.2.1, hp.2.2, ENNReal.ofReal_one]

/-- If `q` is `μ`-a.e. measurable and strictly positive, then
`densityMeasure μ p ≪ densityMeasure μ q`. -/
theorem densityMeasure_absolutelyContinuous_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : Ω → ℝ} (hq_meas : AEMeasurable q μ) (hq : ∀ᵐ x ∂μ, 0 < q x) :
    densityMeasure μ p ≪ densityMeasure μ q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
  rw [densityMeasure_def, withDensity_apply _ hs] at hqs ⊢
  have hae : ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (q x) = 0 :=
    (setLIntegral_eq_zero_iff' hs (ENNReal.measurable_ofReal.comp_aemeasurable hq_meas.restrict)).mp
      hqs
  have hmem : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [hq, hae] with x hqx hx0 hxs
    exact absurd (ENNReal.ofReal_eq_zero.mp (hx0 hxs)) (not_le.mpr hqx)
  have hzero : μ s = 0 := by simpa [ae_iff] using hmem
  exact setLIntegral_measure_zero s _ hzero

/-- Endpoint-to-candidate segment-balancing condition (`def:segment-balance`): `t ∈ [0, 1]` has
finite endpoint dissimilarities and satisfies $w_a \Delta(p_a, [p_a, p_b]_t) =
w_b \Delta(p_b, [p_a, p_b]_t)$. -/
def IsSegmentBalancing {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : E → E → ℝ≥0∞) (wa wb : ℝ) (pa pb : E) (t : ℝ) : Prop :=
  (0 ≤ t ∧ t ≤ 1) ∧
    Δ pa (segment pa pb t) ≠ ⊤ ∧
    Δ pb (segment pa pb t) ≠ ⊤ ∧
    ENNReal.ofReal wa * Δ pa (segment pa pb t) = ENNReal.ofReal wb * Δ pb (segment pa pb t)

/-- Definitional characterization of `IsSegmentBalancing`. -/
theorem isSegmentBalancing_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : E → E → ℝ≥0∞) (wa wb : ℝ) (pa pb : E) (t : ℝ) :
    IsSegmentBalancing Δ wa wb pa pb t ↔
      (0 ≤ t ∧ t ≤ 1) ∧
      Δ pa (segment pa pb t) ≠ ⊤ ∧
      Δ pb (segment pa pb t) ≠ ⊤ ∧
      ENNReal.ofReal wa * Δ pa (segment pa pb t) =
        ENNReal.ofReal wb * Δ pb (segment pa pb t) :=
  Iff.rfl

end SegmentAndMeasures

section PoolingOperations

/-- Normalized weighted linear pooling $\oplus$ on $\widehat{\mathcal{P}}$. -/
noncomputable def linearPoolOp {E : Type*} [AddCommGroup E] [Module ℝ E] :
    WeightedState E → WeightedState E → WeightedState E
  | .identity, x => x
  | x, .identity => x
  | .state wa hwa pa, .state wb hwb pb =>
    .state (wa + wb) (add_pos hwa hwb)
      ((wa / (wa + wb)) • pa + (wb / (wa + wb)) • pb)

/-- Left identity law for `linearPoolOp`. -/
@[simp]
theorem linearPoolOp_identity_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : WeightedState E) :
    linearPoolOp .identity x = x := by
  simp [linearPoolOp]

/-- Right identity law for `linearPoolOp`. -/
@[simp]
theorem linearPoolOp_identity_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : WeightedState E) :
    linearPoolOp x .identity = x := by
  cases x <;> simp [linearPoolOp]

/-- Evaluation of `linearPoolOp` on two positive weighted states. -/
@[simp]
theorem linearPoolOp_state_state {E : Type*} [AddCommGroup E] [Module ℝ E]
    (wa wb : ℝ) (hwa : 0 < wa) (hwb : 0 < wb) (pa pb : E) :
    linearPoolOp (.state wa hwa pa) (.state wb hwb pb) =
      .state (wa + wb) (add_pos hwa hwb)
        ((wa / (wa + wb)) • pa + (wb / (wa + wb)) • pb) := by
  simp [linearPoolOp]

/-- Additive coordinate representation $\eta(\mathbf{e}) = (0, 0)$, $\eta(w, p) = (w, wp)$. -/
def linearPoolRep {E : Type*} [AddCommGroup E] [Module ℝ E] :
    WeightedState E → ℝ × E
  | .identity => (0, 0)
  | .state w _ p => (w, w • p)

/-- Value of `linearPoolRep` on the formal identity element. -/
@[simp]
theorem linearPoolRep_identity {E : Type*} [AddCommGroup E] [Module ℝ E] :
    (linearPoolRep (.identity : WeightedState E)) = (0, 0) := by
  simp [linearPoolRep]

/-- Value of `linearPoolRep` on a positive weighted state. -/
@[simp]
theorem linearPoolRep_state {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℝ) (hw : 0 < w) (p : E) :
    linearPoolRep (.state w hw p) = (w, w • p) := by
  simp [linearPoolRep]

/-- Transformed-weight binary pooling $\oplus_g$ for an order isomorphism
$g : (0, \infty) \simeq_o (0, \infty)$. -/
noncomputable def transformedPoolOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) :
    WeightedState E → WeightedState E → WeightedState E
  | .identity, x => x
  | x, .identity => x
  | .state wa hwa pa, .state wb hwb pb =>
    let ga : ℝ := (g ⟨wa, hwa⟩).1
    let gb : ℝ := (g ⟨wb, hwb⟩).1
    have hga : 0 < ga := (g ⟨wa, hwa⟩).2
    have hgb : 0 < gb := (g ⟨wb, hwb⟩).2
    have hgab : 0 < ga + gb := add_pos hga hgb
    let wout := g.symm ⟨ga + gb, hgab⟩
    .state wout.1 wout.2 ((ga / (ga + gb)) • pa + (gb / (ga + gb)) • pb)

/-- Left identity law for `transformedPoolOp`. -/
@[simp]
theorem transformedPoolOp_identity_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (x : WeightedState E) :
    transformedPoolOp g .identity x = x := by
  simp [transformedPoolOp]

/-- Right identity law for `transformedPoolOp`. -/
@[simp]
theorem transformedPoolOp_identity_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ)) (x : WeightedState E) :
    transformedPoolOp g x .identity = x := by
  cases x <;> simp [transformedPoolOp]

/-- Evaluation of `transformedPoolOp` on two positive weighted states. -/
@[simp]
theorem transformedPoolOp_state_state {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ))
    (wa wb : ℝ) (hwa : 0 < wa) (hwb : 0 < wb) (pa pb : E) :
    transformedPoolOp g (.state wa hwa pa) (.state wb hwb pb) =
      let ga : ℝ := (g ⟨wa, hwa⟩).1
      let gb : ℝ := (g ⟨wb, hwb⟩).1
      have hgab : 0 < ga + gb := add_pos (g ⟨wa, hwa⟩).2 (g ⟨wb, hwb⟩).2
      let wout := g.symm ⟨ga + gb, hgab⟩
      .state wout.1 wout.2 ((ga / (ga + gb)) • pa + (gb / (ga + gb)) • pb) := by
  simp [transformedPoolOp]

end PoolingOperations

end Papers.arxiv_2606_05871

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Extremal Spanning Trees of Random Marked Graphs with Independent Edge
Weights", arXiv:2609.26162 (v1), https://arxiv.org/abs/2609.26162. Original paper copyright (c)
2026 Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_26162.SpanningTree

import Mathlib.Data.Sym.Card
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Random Marked Weighted Graphs on Finite Vertex Sets

Canonical product probability space for random marked weighted graphs on `Fin n`, coordinate
projections, independence, deletion-comparison Efron–Stein variance bounds, and vertex
permutation invariance.

## Main declarations

- `Edge`, `mkEdge`, `card_edge`, `GraphFiber`, `GraphConfig`, `bernoulliBoolMeasure`,
  `graphCoordMeasure`, `graphMeasure`, `isProbabilityMeasure_graphMeasure`
- `vertexMark`, `edgeState`, `edgeWeight`, `randomGraph`, `edgeCostFn`, `edgeCostMeasure`,
  `mastCost`, `mstCost`, `hasLaw_edgeCostFn`
- `iIndepFun_vertexMark`, `iIndepFun_edgeState`, `iIndepFun_edgeWeight`,
  `indepFun_randomGraph_mark_weight`, `variance_le_sum_delete_sq`, `permConfig`,
  `measurePreserving_permConfig`

## Source correspondence

- `mst_cmb_pap16.tex` (`arXiv:2609.26162`, `v1`):
  - Section 2 (lines 208–242): `Edge`, `GraphConfig`, `graphMeasure`,
    `vertexMark`, `edgeState`, `edgeWeight`, `randomGraph`, `edgeCostFn`, `edgeCostMeasure`,
    `mastCost`, `mstCost`.
  - Section 5: `variance_le_sum_delete_sq`, `permConfig`, `measurePreserving_permConfig`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_26162

/-! ### 1. Edges and the Canonical Product Probability Space -/

section ProductSpace

/-- Undirected edge of the complete graph on `Fin n` (non-diagonal unordered pair). -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Constructs an `Edge n` from two distinct vertices `u ≠ v`. -/
@[expose] def mkEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

@[simp] theorem mkEdge_val {n : ℕ} (u v : Fin n) (h : u ≠ v) : (mkEdge u v h).1 = s(u, v) := by rfl

theorem mkEdge_swap {n : ℕ} (u v : Fin n) (h : u ≠ v) : mkEdge v u h.symm = mkEdge u v h :=
  Subtype.ext Sym2.eq_swap

theorem mkEdge_eq_iff {n : ℕ} {u v u' v' : Fin n} (h : u ≠ v) (h' : u' ≠ v') :
    mkEdge u v h = mkEdge u' v' h' ↔ (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  simp [mkEdge, Subtype.ext_iff]

/-- The complete graph on `n` vertices has `n.choose 2` edges. -/
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)

/-- Fiber type over `Fin n ⊕ Edge n`: `S` at vertices and `Bool × ℝ` at edges. -/
@[expose] def GraphFiber (S : Type) (n : ℕ) : Fin n ⊕ Edge n → Type
  | .inl _ => S
  | .inr _ => Bool × ℝ

/-- Measurable space instance on each fiber `GraphFiber S n i`. -/
instance instMeasurableSpaceGraphFiber {S : Type} [MeasurableSpace S] (n : ℕ) :
    ∀ i : Fin n ⊕ Edge n, MeasurableSpace (GraphFiber S n i)
  | .inl _ => ‹MeasurableSpace S›
  | .inr _ => Prod.instMeasurableSpace

/-- Canonical configuration space of a marked weighted random graph on `Fin n`. -/
abbrev GraphConfig (n : ℕ) (S : Type) : Type := ∀ i : Fin n ⊕ Edge n, GraphFiber S n i

/-- Bernoulli measure on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem bernoulliBoolMeasure_def (p : ℝ) : bernoulliBoolMeasure p =
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  rfl

/-- `bernoulliBoolMeasure p` is always a finite measure. -/
instance instIsFiniteMeasureBernoulliBoolMeasure (p : ℝ) :
    IsFiniteMeasure (bernoulliBoolMeasure p) :=
  ⟨by simp [bernoulliBoolMeasure_def, ENNReal.add_lt_top]⟩

/-- For `p ∈ [0, 1]`, `bernoulliBoolMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

@[simp] theorem bernoulliBoolMeasure_singleton_true (p : ℝ) :
    bernoulliBoolMeasure p {true} = ENNReal.ofReal p := by simp [bernoulliBoolMeasure_def]

@[simp] theorem bernoulliBoolMeasure_singleton_false (p : ℝ) :
    bernoulliBoolMeasure p {false} = ENNReal.ofReal (1 - p) := by simp [bernoulliBoolMeasure_def]

@[simp] theorem bernoulliBoolMeasure_real_singleton_true {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure p).real {true} = p := by simp [measureReal_def, hp.1]

@[simp] theorem bernoulliBoolMeasure_real_singleton_false {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure p).real {false} = 1 - p := by
  simp [measureReal_def, sub_nonneg.mpr hp.2]

/-- Coordinate measures for the canonical marked random graph product space. -/
@[expose] def graphCoordMeasure {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S)
    (μW : Measure ℝ) (pEdge : Edge n → ℝ) : ∀ i : Fin n ⊕ Edge n, Measure (GraphFiber S n i)
  | .inl _ => μX
  | .inr e => (bernoulliBoolMeasure (pEdge e)).prod μW

@[simp] theorem graphCoordMeasure_inl {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S)
    (μW : Measure ℝ) (pEdge : Edge n → ℝ) (v : Fin n) :
    graphCoordMeasure μX μW pEdge (.inl v) = μX := by rfl

@[simp] theorem graphCoordMeasure_inr {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S)
    (μW : Measure ℝ) (pEdge : Edge n → ℝ) (e : Edge n) :
    graphCoordMeasure μX μW pEdge (.inr e) = (bernoulliBoolMeasure (pEdge e)).prod μW := by rfl

/-- Each coordinate measure is a probability measure when `μX, μW` are and `pEdge e ∈ [0, 1]`. -/
theorem isProbabilityMeasure_graphCoordMeasure {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i : Fin n ⊕ Edge n, IsProbabilityMeasure (graphCoordMeasure μX μW pEdge i) := by
  rintro (v | e)
  · exact ‹IsProbabilityMeasure μX›
  · exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
      (isProbabilityMeasure_bernoulliBoolMeasure (hp e)) inferInstance

/-- Canonical product probability measure on `GraphConfig n S`. -/
@[expose] def graphMeasure {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S) (μW : Measure ℝ)
    (pEdge : Edge n → ℝ) : Measure (GraphConfig n S) :=
  Measure.pi (graphCoordMeasure μX μW pEdge)

theorem graphMeasure_def {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S) (μW : Measure ℝ)
    (pEdge : Edge n → ℝ) : graphMeasure μX μW pEdge = Measure.pi (graphCoordMeasure μX μW pEdge) :=
  by rfl

/-- `graphMeasure μX μW pEdge` is a probability measure when `μX, μW` are and `pEdge e ∈ [0, 1]`. -/
theorem isProbabilityMeasure_graphMeasure {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {pEdge : Edge n → ℝ} (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  Measure.pi.instIsProbabilityMeasure _

end ProductSpace

/-! ### 2. Coordinate Projections, Random Graph, and Edge Cost Law -/

section Observables

/-- Random mark `X_v` of vertex `v`. -/
@[expose] def vertexMark {n : ℕ} {S : Type} (ω : GraphConfig n S) (v : Fin n) : S := ω (.inl v)

/-- Definitional unfolding of `vertexMark`. -/
theorem vertexMark_def {n : ℕ} {S : Type} (ω : GraphConfig n S) (v : Fin n) :
    vertexMark ω v = ω (.inl v) := by rfl

/-- Random Bernoulli state `Z(e)` of edge `e`. -/
@[expose] def edgeState {n : ℕ} {S : Type} (ω : GraphConfig n S) (e : Edge n) : Bool :=
  (ω (.inr e)).1

/-- Definitional unfolding of `edgeState`. -/
theorem edgeState_def {n : ℕ} {S : Type} (ω : GraphConfig n S) (e : Edge n) :
    edgeState ω e = (ω (.inr e)).1 := by rfl

/-- Random weight `W(e)` of edge `e`. -/
@[expose] def edgeWeight {n : ℕ} {S : Type} (ω : GraphConfig n S) (e : Edge n) : ℝ :=
  (ω (.inr e)).2

/-- Definitional unfolding of `edgeWeight`. -/
theorem edgeWeight_def {n : ℕ} {S : Type} (ω : GraphConfig n S) (e : Edge n) :
    edgeWeight ω e = (ω (.inr e)).2 := by rfl

@[fun_prop] theorem measurable_vertexMark {n : ℕ} {S : Type} [MeasurableSpace S] (v : Fin n) :
    Measurable (fun ω : GraphConfig n S ↦ vertexMark ω v) := measurable_pi_apply (Sum.inl v)

@[fun_prop] theorem measurable_edgeState {n : ℕ} {S : Type} [MeasurableSpace S] (e : Edge n) :
    Measurable (fun ω : GraphConfig n S ↦ edgeState ω e) :=
  measurable_fst.comp (measurable_pi_apply (Sum.inr e))

@[fun_prop] theorem measurable_edgeWeight {n : ℕ} {S : Type} [MeasurableSpace S] (e : Edge n) :
    Measurable (fun ω : GraphConfig n S ↦ edgeWeight ω e) :=
  measurable_snd.comp (measurable_pi_apply (Sum.inr e))

/-- Realized random graph `G ⊆ K_n` on configuration `ω`. -/
@[expose] def randomGraph {n : ℕ} {S : Type} (ω : GraphConfig n S) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, edgeState ω (mkEdge u v h) = true
  symm := ⟨fun u v ⟨h, he⟩ ↦ ⟨h.symm, by rw [mkEdge_swap]; exact he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp] theorem randomGraph_adj {n : ℕ} {S : Type} (ω : GraphConfig n S) (u v : Fin n) :
    (randomGraph ω).Adj u v ↔ ∃ h : u ≠ v, edgeState ω (mkEdge u v h) = true := by rfl

theorem randomGraph_adj_of_ne {n : ℕ} {S : Type} (ω : GraphConfig n S) {u v : Fin n}
    (h : u ≠ v) : (randomGraph ω).Adj u v ↔ edgeState ω (mkEdge u v h) = true :=
  ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨h, he⟩⟩

/-- Adjacency in `randomGraph ω` is decidable. -/
instance instDecidableRelRandomGraphAdj {n : ℕ} {S : Type} (ω : GraphConfig n S) :
    DecidableRel (randomGraph ω).Adj := fun u v ↦
  if h : u = v then isFalse fun hadj ↦ ((randomGraph_adj ω u v).mp hadj).1 h
  else decidable_of_iff (edgeState ω (mkEdge u v h) = true) (randomGraph_adj_of_ne ω h).symm

@[fun_prop] theorem measurable_randomGraph {n : ℕ} {S : Type} [MeasurableSpace S] :
    Measurable (randomGraph : GraphConfig n S → SimpleGraph (Fin n)) := by
  rw [SimpleGraph.measurable_iff_adj]; intro u v
  by_cases h : u = v
  · subst h; simp only [randomGraph_adj, ne_eq, not_true_eq_false, IsEmpty.exists_iff]
    exact measurable_const
  · simp only [randomGraph_adj, ne_eq, h, not_false_eq_true, exists_true_left]
    exact (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp
      (measurable_edgeState (mkEdge u v h))

/-- Cost `c(e) = r(X_u, X_v) * W(u, v)` on unordered pairs, vanishing on the diagonal. -/
def edgeCostFn {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) (e : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun u v ↦ if h : u = v then 0 else
      ((r (vertexMark ω u) (vertexMark ω v) + r (vertexMark ω v) (vertexMark ω u)) / 2) *
        edgeWeight ω (mkEdge u v h),
    fun u v ↦ by
      dsimp only; by_cases h : u = v
      · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceDIte]; rw [add_comm, mkEdge_swap]⟩ e

@[simp] theorem edgeCostFn_mk {n : ℕ} {S : Type} {r : S → S → ℝ} (hr : ∀ x y, r x y = r y x)
    (ω : GraphConfig n S) {u v : Fin n} (h : u ≠ v) :
    edgeCostFn r ω s(u, v) = r (vertexMark ω u) (vertexMark ω v) * edgeWeight ω (mkEdge u v h) := by
  simp only [edgeCostFn, Sym2.lift_mk, h, ↓reduceDIte, hr (vertexMark ω v) (vertexMark ω u)]; ring

@[simp] theorem edgeCostFn_diag {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S)
    (v : Fin n) : edgeCostFn r ω s(v, v) = 0 := by simp [edgeCostFn]

theorem edgeCostFn_eq_zero_of_isDiag {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S)
    {e : Sym2 (Fin n)} (he : e.IsDiag) : edgeCostFn r ω e = 0 := by
  rw [← Sym2.diag_diagElem he]; exact edgeCostFn_diag r ω _

theorem measurable_edgeCostFn {n : ℕ} {S : Type} [MeasurableSpace S]
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) (e : Sym2 (Fin n)) :
    Measurable (fun ω : GraphConfig n S ↦ edgeCostFn r ω e) := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases h : u = v
    · subst h; simp only [edgeCostFn_diag]; exact measurable_const
    · simp only [edgeCostFn, Sym2.lift_mk, h, ↓reduceDIte]
      have h1 := hr_meas.comp ((measurable_vertexMark u).prodMk (measurable_vertexMark v))
      have h2 := hr_meas.comp ((measurable_vertexMark v).prodMk (measurable_vertexMark u))
      exact ((h1.add h2).div_const 2).mul (measurable_edgeWeight (mkEdge u v h))

/-- Common edge-cost distribution induced by `μX`, `μW`, and cost factor `r`. -/
def edgeCostMeasure {S : Type} [MeasurableSpace S] (μX : Measure S) (μW : Measure ℝ)
    (r : S → S → ℝ) : Measure ℝ := ((μX.prod μX).prod μW).map (fun q ↦ r q.1.1 q.1.2 * q.2)

theorem edgeCostMeasure_def {S : Type} [MeasurableSpace S] (μX : Measure S) (μW : Measure ℝ)
    (r : S → S → ℝ) : edgeCostMeasure μX μW r =
      ((μX.prod μX).prod μW).map (fun q ↦ r q.1.1 q.1.2 * q.2) := by rfl

/-- `edgeCostMeasure μX μW r` is a probability measure. -/
theorem isProbabilityMeasure_edgeCostMeasure {S : Type} [MeasurableSpace S]
    (μX : Measure S) [IsProbabilityMeasure μX] (μW : Measure ℝ) [IsProbabilityMeasure μW]
    {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r)) :
    IsProbabilityMeasure (edgeCostMeasure μX μW r) := by
  rw [edgeCostMeasure_def]
  have hm : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
    (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))).mul measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Equivalence splitting `GraphConfig n S` into `(edgeState, (vertexMark, edgeWeight))`. -/
@[expose] def splitConfig (n : ℕ) (S : Type) [MeasurableSpace S] :
    GraphConfig n S ≃ᵐ (Edge n → Bool) × ((Fin n → S) × (Edge n → ℝ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (GraphFiber S n)).trans <|
    ((MeasurableEquiv.refl (Fin n → S)).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (Edge n))).trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
        MeasurableEquiv.prodAssoc

@[simp] theorem splitConfig_apply {n : ℕ} {S : Type} [MeasurableSpace S] (ω : GraphConfig n S) :
    splitConfig n S ω = (edgeState ω, (vertexMark ω, edgeWeight ω)) := by rfl

/-- Maximum cost $\chi_n(\omega)$ of a spanning tree of the largest component of `randomGraph ω`. -/
def mastCost {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) : ℝ :=
  maxSpanningTreeCost (randomGraph ω) (edgeCostFn r ω)

/-- Definitional unfolding of `mastCost`. -/
theorem mastCost_def {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) :
    mastCost r ω = maxSpanningTreeCost (randomGraph ω) (edgeCostFn r ω) := by rfl

/-- Minimum cost $\tau_n(\omega)$ of a spanning tree of the largest component of `randomGraph ω`. -/
def mstCost {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) : ℝ :=
  minSpanningTreeCost (randomGraph ω) (edgeCostFn r ω)

/-- Definitional unfolding of `mstCost`. -/
theorem mstCost_def {n : ℕ} {S : Type} (r : S → S → ℝ) (ω : GraphConfig n S) :
    mstCost r ω = minSpanningTreeCost (randomGraph ω) (edgeCostFn r ω) := by rfl

/-- Measurability of `mastCost r` when `Function.uncurry r` is measurable. -/
theorem measurable_mastCost {n : ℕ} {S : Type} [MeasurableSpace S] {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) :
    Measurable (mastCost (n := n) r) :=
  measurable_maxSpanningTreeCost_comp measurable_randomGraph (measurable_edgeCostFn hr_meas)

/-- Measurability of `mstCost r` when `Function.uncurry r` is measurable. -/
theorem measurable_mstCost {n : ℕ} {S : Type} [MeasurableSpace S] {r : S → S → ℝ}
    (hr_meas : Measurable (Function.uncurry r)) :
    Measurable (mstCost (n := n) r) :=
  measurable_minSpanningTreeCost_comp measurable_randomGraph (measurable_edgeCostFn hr_meas)

/-- Nonnegativity of `edgeCostFn r ω` when `r ≥ 0` and `edgeWeight ω ≥ 0`. -/
theorem edgeCostFn_nonneg {n : ℕ} {S : Type} {r : S → S → ℝ} (hr : ∀ x y, 0 ≤ r x y)
    {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e) (e : Sym2 (Fin n)) :
    0 ≤ edgeCostFn r ω e := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases h : u = v
    · subst h; simp
    · simp only [edgeCostFn, Sym2.lift_mk, h, ↓reduceDIte]
      exact mul_nonneg (div_nonneg (add_nonneg (hr _ _) (hr _ _)) zero_le_two) (hW _)

/-- Nonnegativity of `mastCost r ω` when `r ≥ 0` and `edgeWeight ω ≥ 0`. -/
theorem mastCost_nonneg {n : ℕ} {S : Type} {r : S → S → ℝ} (hr : ∀ x y, 0 ≤ r x y)
    {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e) :
    0 ≤ mastCost r ω :=
  maxSpanningTreeCost_nonneg (edgeCostFn_nonneg hr hW)

/-- Nonnegativity of `mstCost r ω` when `r ≥ 0` and `edgeWeight ω ≥ 0`. -/
theorem mstCost_nonneg {n : ℕ} {S : Type} {r : S → S → ℝ} (hr : ∀ x y, 0 ≤ r x y)
    {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e) :
    0 ≤ mstCost r ω :=
  minSpanningTreeCost_nonneg (edgeCostFn_nonneg hr hW)

/-- Deterministic complete-graph sum upper bound `mastCost r ω ≤ ∑ e : Edge n, edgeCostFn r ω e.1`.
-/
theorem mastCost_le_sum_edgeCostFn {n : ℕ} {S : Type} {r : S → S → ℝ} (hr : ∀ x y, 0 ≤ r x y)
    {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e) :
    mastCost r ω ≤ ∑ e : Edge n, edgeCostFn r ω e.1 := by
  have hle := (maxSpanningTreeCost_le_edgeCost (randomGraph ω) (edgeCostFn_nonneg hr hW)).trans
    (edgeCost_le_top (randomGraph ω) (edgeCostFn_nonneg hr hW))
  refine hle.trans_eq ?_
  rw [edgeCost_def]
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset =
      (Finset.univ : Finset (Edge n)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext e; simp
  rw [htop, Finset.sum_map]; rfl

/-- Deterministic complete-graph sum upper bound `mstCost r ω ≤ ∑ e : Edge n, edgeCostFn r ω e.1`.
-/
theorem mstCost_le_sum_edgeCostFn {n : ℕ} {S : Type} {r : S → S → ℝ} (hr : ∀ x y, 0 ≤ r x y)
    {ω : GraphConfig n S} (hW : ∀ e, 0 ≤ edgeWeight ω e) :
    mstCost r ω ≤ ∑ e : Edge n, edgeCostFn r ω e.1 :=
  (minSpanningTreeCost_le_maxSpanningTreeCost _ _).trans (mastCost_le_sum_edgeCostFn hr hW)

end Observables

private lemma indepFun_precomp_mp {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : Ω → Ω'} (hmp : MeasurePreserving φ μ ν) {X : Ω' → α} {Y : Ω' → β}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y ν) :
    IndepFun (fun ω ↦ X (φ ω)) (fun ω ↦ Y (φ ω)) μ := by
  change IndepFun (X ∘ φ) (Y ∘ φ) μ
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.comp hmp.measurable).aemeasurable
    (hY.comp hmp.measurable).aemeasurable]
  have hpair : (fun ω ↦ ((X ∘ φ) ω, (Y ∘ φ) ω)) = (fun ω' ↦ (X ω', Y ω')) ∘ φ := rfl
  rw [hpair, ← Measure.map_map (hX.prodMk hY) hmp.measurable, ← Measure.map_map hX hmp.measurable,
    ← Measure.map_map hY hmp.measurable, hmp.map_eq]
  exact hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

private lemma variance_le_integral_sub_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {Y : α → ℝ} (hYm : Measurable Y) (c : ℝ) :
    Var[Y; ν] ≤ ∫ y, (Y y - c) ^ 2 ∂ν := by
  rw [← variance_sub_const hYm.aestronglyMeasurable c]
  exact variance_le_expectation_sq (hYm.sub_const c).aestronglyMeasurable

section WithGraphMeasure

variable {n : ℕ} {S : Type} [MeasurableSpace S] (μX : Measure S) [IsProbabilityMeasure μX]
  (μW : Measure ℝ) [IsProbabilityMeasure μW] {pEdge : Edge n → ℝ}
  (hp : ∀ e, pEdge e ∈ Set.Icc (0 : ℝ) 1)

include hp

/-- Each vertex mark `vertexMark · v` has law `μX`. -/
theorem hasLaw_vertexMark (v : Fin n) :
    HasLaw (fun ω : GraphConfig n S ↦ vertexMark ω v) μX (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  (measurePreserving_eval (graphCoordMeasure μX μW pEdge) (.inl v)).hasLaw

/-- Each edge state `edgeState · e` has law `bernoulliBoolMeasure (pEdge e)`. -/
theorem hasLaw_edgeState (e : Edge n) :
    HasLaw (fun ω : GraphConfig n S ↦ edgeState ω e) (bernoulliBoolMeasure (pEdge e))
      (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := isProbabilityMeasure_bernoulliBoolMeasure (hp e)
  (measurePreserving_fst.comp
    (measurePreserving_eval (graphCoordMeasure μX μW pEdge) (.inr e))).hasLaw

/-- Each edge weight `edgeWeight · e` has law `μW`. -/
theorem hasLaw_edgeWeight (e : Edge n) :
    HasLaw (fun ω : GraphConfig n S ↦ edgeWeight ω e) μW (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := isProbabilityMeasure_bernoulliBoolMeasure (hp e)
  (measurePreserving_snd.comp
    (measurePreserving_eval (graphCoordMeasure μX μW pEdge) (.inr e))).hasLaw

/-- Every non-diagonal edge cost `edgeCostFn r · e.1` has law `edgeCostMeasure μX μW r`. -/
theorem hasLaw_edgeCostFn {r : S → S → ℝ} (hr_meas : Measurable (Function.uncurry r))
    (hr : ∀ x y, r x y = r y x) (e : Edge n) :
    HasLaw (fun ω : GraphConfig n S ↦ edgeCostFn r ω e.1) (edgeCostMeasure μX μW r)
      (graphMeasure μX μW pEdge) := by
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := isProbabilityMeasure_graphMeasure μX μW hp
  obtain ⟨z, hz⟩ := e; induction z using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hz
    change HasLaw (fun ω : GraphConfig n S ↦ edgeCostFn r ω s(u, v))
      (edgeCostMeasure μX μW r) (graphMeasure μX μW pEdge)
    rw [show (fun ω : GraphConfig n S ↦ edgeCostFn r ω s(u, v)) =
        fun ω ↦ r (vertexMark ω u) (vertexMark ω v) * edgeWeight ω (mkEdge u v huv) from
      funext fun ω ↦ edgeCostFn_mk hr ω huv]
    let Z : ∀ i : Fin n ⊕ Edge n, GraphConfig n S → GraphFiber S n i := fun i ω ↦ ω i
    let S₁ : Set (Fin n ⊕ Edge n) := {.inl u, .inl v}
    let S₂ : Set (Fin n ⊕ Edge n) := {.inr (mkEdge u v huv)}
    have hind : IndepFun (fun ω : GraphConfig n S ↦ (vertexMark ω u, vertexMark ω v))
        (fun ω ↦ edgeWeight ω (mkEdge u v huv)) (graphMeasure μX μW pEdge) :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        ((iIndepFun_pi fun _ ↦ aemeasurable_id).precomp Subtype.val_injective)
        (fun i _ ↦ measurable_pi_apply i) (by simp [S₁, S₂])
        ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₁) (by simp [S₁])).prodMk
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₁) (by simp [S₁])))
        (measurable_snd.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₂) rfl))
    have hpair : HasLaw (fun ω : GraphConfig n S ↦ (vertexMark ω u, vertexMark ω v))
        (μX.prod μX) (graphMeasure μX μW pEdge) :=
      (TauCeti.measurePreserving_eval_pair (graphCoordMeasure μX μW pEdge)
        (a := .inl u) (b := .inl v) (by simpa using huv)).hasLaw
    have hjoint : HasLaw (fun ω : GraphConfig n S ↦
        ((vertexMark ω u, vertexMark ω v), edgeWeight ω (mkEdge u v huv)))
        ((μX.prod μX).prod μW) (graphMeasure μX μW pEdge) := by
      refine ⟨((measurable_vertexMark u).prodMk (measurable_vertexMark v)).prodMk
        (measurable_edgeWeight _) |>.aemeasurable, ?_⟩
      rw [hind.map_prod_eq_prod_map_map
        ((measurable_vertexMark u).prodMk (measurable_vertexMark v)).aemeasurable
        (measurable_edgeWeight _).aemeasurable, hpair.map_eq,
        (hasLaw_edgeWeight μX μW hp (mkEdge u v huv)).map_eq]
    have hcost_meas : Measurable (fun q : (S × S) × ℝ ↦ r q.1.1 q.1.2 * q.2) :=
      (hr_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))).mul measurable_snd
    exact (hasLaw_map hcost_meas.aemeasurable).comp hjoint

/-! ### 3. Independence, Efron–Stein Variance Bound, and Vertex Permutation Symmetry -/

/-- Vertex marks `(vertexMark · v)_{v : Fin n}` are mutually independent. -/
theorem iIndepFun_vertexMark : iIndepFun (fun (v : Fin n) (ω : GraphConfig n S) ↦ vertexMark ω v)
    (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  (iIndepFun_pi (μ := graphCoordMeasure μX μW pEdge) fun _ ↦ aemeasurable_id).precomp
    Sum.inl_injective

/-- Edge states `(edgeState · e)_{e : Edge n}` are mutually independent. -/
theorem iIndepFun_edgeState : iIndepFun (fun (e : Edge n) (ω : GraphConfig n S) ↦ edgeState ω e)
    (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  ((iIndepFun_pi (μ := graphCoordMeasure μX μW pEdge) fun _ ↦ aemeasurable_id).precomp
    Sum.inr_injective).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

/-- Edge weights `(edgeWeight · e)_{e : Edge n}` are mutually independent. -/
theorem iIndepFun_edgeWeight : iIndepFun (fun (e : Edge n) (ω : GraphConfig n S) ↦ edgeWeight ω e)
    (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  ((iIndepFun_pi (μ := graphCoordMeasure μX μW pEdge) fun _ ↦ aemeasurable_id).precomp
    Sum.inr_injective).comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)

/-- Splitting `GraphConfig n S` into `(edgeState, (vertexMark, edgeWeight))` preserves measure. -/
theorem measurePreserving_splitConfig :
    MeasurePreserving (splitConfig n S) (graphMeasure μX μW pEdge)
      ((Measure.pi fun e ↦ bernoulliBoolMeasure (pEdge e)).prod
        ((Measure.pi fun _ : Fin n ↦ μX).prod (Measure.pi fun _ : Edge n ↦ μW))) := by
  have := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have := fun e ↦ isProbabilityMeasure_bernoulliBoolMeasure (hp e)
  let πX : Measure (Fin n → S) := Measure.pi fun _ ↦ μX
  let πB : Measure (Edge n → Bool) := Measure.pi fun e ↦ bernoulliBoolMeasure (pEdge e)
  let πW : Measure (Edge n → ℝ) := Measure.pi fun _ ↦ μW
  exact (measurePreserving_prodAssoc πB πX πW).comp <|
    (MeasurePreserving.prod (Measure.measurePreserving_swap (μ := πX) (ν := πB))
      (MeasurePreserving.id πW)).comp <|
    (measurePreserving_prodAssoc πX πB πW).symm.comp <|
    ((MeasurePreserving.id πX).prod (measurePreserving_arrowProdEquivProdArrow Bool ℝ (Edge n)
      (fun e ↦ bernoulliBoolMeasure (pEdge e)) (fun _ ↦ μW))).comp
      (measurePreserving_sumPiEquivProdPi (graphCoordMeasure μX μW pEdge))

/-- `edgeState` is independent of `(vertexMark, edgeWeight)`. -/
theorem indepFun_edgeState_mark_weight : IndepFun (fun ω : GraphConfig n S ↦ edgeState ω)
    (fun ω : GraphConfig n S ↦ (vertexMark ω, edgeWeight ω)) (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have := fun e ↦ isProbabilityMeasure_bernoulliBoolMeasure (hp e)
  indepFun_precomp_mp (measurePreserving_splitConfig μX μW hp) measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id)

/-- `randomGraph` is independent of `(vertexMark, edgeWeight)`. -/
theorem indepFun_randomGraph_mark_weight : IndepFun (fun ω : GraphConfig n S ↦ randomGraph ω)
    (fun ω : GraphConfig n S ↦ (vertexMark ω, edgeWeight ω)) (graphMeasure μX μW pEdge) := by
  let graphOf : (Edge n → Bool) → SimpleGraph (Fin n) := fun s ↦
    { Adj := fun u v ↦ ∃ h : u ≠ v, s (mkEdge u v h) = true
      symm := ⟨fun u v ⟨h, he⟩ ↦ ⟨h.symm, by rw [mkEdge_swap]; exact he⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hmeas : Measurable graphOf := by
    rw [SimpleGraph.measurable_iff_adj]; intro u v
    by_cases h : u = v
    · subst h; simp only [graphOf, ne_eq, not_true_eq_false, IsEmpty.exists_iff]
      exact measurable_const
    · simp only [graphOf, ne_eq, h, not_false_eq_true, exists_true_left]
      exact (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp
        (measurable_pi_apply (X := fun _ : Edge n ↦ Bool) (mkEdge u v h))
  exact (indepFun_edgeState_mark_weight μX μW hp).comp hmeas measurable_id

/-- `vertexMark` and `edgeWeight` are independent under `graphMeasure μX μW pEdge`. -/
theorem indepFun_vertexMark_edgeWeight : IndepFun (fun ω : GraphConfig n S ↦ vertexMark ω)
    (fun ω : GraphConfig n S ↦ edgeWeight ω) (graphMeasure μX μW pEdge) :=
  have := isProbabilityMeasure_graphMeasure μX μW hp
  have := fun e ↦ isProbabilityMeasure_bernoulliBoolMeasure (hp e)
  indepFun_precomp_mp (measurePreserving_snd.comp (measurePreserving_splitConfig μX μW hp))
    measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id)

/-- **Deletion-comparison Efron–Stein inequality** on `graphMeasure μX μW pEdge`. -/
theorem variance_le_sum_delete_sq {f : GraphConfig n S → ℝ} (hf_meas : Measurable f)
    (hf_lp : MemLp f 2 (graphMeasure μX μW pEdge)) {gV : Fin n → GraphConfig n S → ℝ}
    (hgV_meas : ∀ v, Measurable (gV v))
    (hgV_indep : ∀ v ω ω', (∀ j, j ≠ .inl v → ω j = ω' j) → gV v ω = gV v ω')
    (hgV_int : ∀ v, Integrable (fun ω ↦ (f ω - gV v ω) ^ 2) (graphMeasure μX μW pEdge))
    {gE : Edge n → GraphConfig n S → ℝ} (hgE_meas : ∀ e, Measurable (gE e))
    (hgE_indep : ∀ e ω ω', (∀ j, j ≠ .inr e → ω j = ω' j) → gE e ω = gE e ω')
    (hgE_int : ∀ e, Integrable (fun ω ↦ (f ω - gE e ω) ^ 2) (graphMeasure μX μW pEdge)) :
    ProbabilityTheory.variance f (graphMeasure μX μW pEdge) ≤
      ∑ v : Fin n, ∫ ω, (f ω - gV v ω) ^ 2 ∂graphMeasure μX μW pEdge +
      ∑ e : Edge n, ∫ ω, (f ω - gE e ω) ^ 2 ∂graphMeasure μX μW pEdge := by
  classical
  have hcoord := isProbabilityMeasure_graphCoordMeasure μX μW hp
  have hprob := isProbabilityMeasure_graphMeasure μX μW hp
  let μ := graphMeasure μX μW pEdge
  let coord := graphCoordMeasure μX μW pEdge
  let g : ∀ i : Fin n ⊕ Edge n, GraphConfig n S → ℝ := Sum.elim gV gE
  have hg_meas : ∀ i, Measurable (g i) := Sum.rec hgV_meas hgE_meas
  have hg_int : ∀ i, Integrable (fun ω ↦ (f ω - g i ω) ^ 2) μ := Sum.rec hgV_int hgE_int
  have hg_upd : ∀ i ω y, g i (Function.update ω i y) = g i ω := fun i ω y ↦ by
    cases i with
    | inl v => exact hgV_indep v _ _ fun j hj ↦ Function.update_of_ne hj y ω
    | inr e => exact hgE_indep e _ _ fun j hj ↦ Function.update_of_ne hj y ω
  have hterm : ∀ i : Fin n ⊕ Edge n,
      ∫⁻ ω, evariance (fun y ↦ f (Function.update ω i y)) (coord i) ∂μ ≤
        ENNReal.ofReal (∫ ω, (f ω - g i ω) ^ 2 ∂μ) := fun i ↦ by
    have hslice : (fun ω ↦ evariance (fun y ↦ f (Function.update ω i y)) (coord i)) ≤ᵐ[μ]
        fun ω ↦ ∫⁻ y, ENNReal.ofReal ((f (Function.update ω i y) -
          g i (Function.update ω i y)) ^ 2) ∂coord i := by
      filter_upwards [TauCeti.ae_memLp_pi_update coord i hf_lp] with ω hω
      have hfm : Measurable (fun y ↦ f (Function.update ω i y)) :=
        hf_meas.comp (measurable_update ω)
      have hsub : Integrable (fun y ↦ (f (Function.update ω i y) - g i ω) ^ 2) (coord i) := by
        simpa [Pi.pow_apply] using (hω.sub (memLp_const (g i ω))).integrable_sq
      rw [← ofReal_variance hω]
      refine (ENNReal.ofReal_le_ofReal (variance_le_integral_sub_sq hfm (g i ω))).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hsub (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun y ↦ by rw [hg_upd i ω y]
    calc _ ≤ ∫⁻ ω, ∫⁻ y, ENNReal.ofReal ((f (Function.update ω i y) -
            g i (Function.update ω i y)) ^ 2) ∂coord i ∂μ := lintegral_mono_ae hslice
      _ = ∫⁻ ω, ENNReal.ofReal ((f ω - g i ω) ^ 2) ∂μ := TauCeti.lintegral_pi_update coord
            (((hf_meas.sub (hg_meas i)).pow_const 2).ennreal_ofReal) i
      _ = ENNReal.ofReal (∫ ω, (f ω - g i ω) ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hev_le : evariance f μ ≤ ENNReal.ofReal (∑ v : Fin n, ∫ ω, (f ω - gV v ω) ^ 2 ∂μ +
      ∑ e : Edge n, ∫ ω, (f ω - gE e ω) ^ 2 ∂μ) := by
    calc evariance f μ
        ≤ ∑ i : Fin n ⊕ Edge n,
            ∫⁻ ω, evariance (fun y ↦ f (Function.update ω i y)) (coord i) ∂μ :=
          TauCeti.Probability.efronStein coord hf_meas hf_lp
      _ ≤ ∑ i : Fin n ⊕ Edge n, ENNReal.ofReal (∫ ω, (f ω - g i ω) ^ 2 ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ENNReal.ofReal (∑ i : Fin n ⊕ Edge n, ∫ ω, (f ω - g i ω) ^ 2 ∂μ) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).symm
      _ = _ := by congr 1; exact Fintype.sum_sum_type _
  rw [← ofReal_variance hf_lp] at hev_le
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))).mp hev_le

/-- Companion to `variance_le_sum_delete_sq` with `MemLp · 2` hypotheses on `gV` and `gE`. -/
theorem variance_le_sum_delete_sq_of_memLp {f : GraphConfig n S → ℝ} (hf_meas : Measurable f)
    (hf_lp : MemLp f 2 (graphMeasure μX μW pEdge)) {gV : Fin n → GraphConfig n S → ℝ}
    (hgV_meas : ∀ v, Measurable (gV v))
    (hgV_indep : ∀ v ω ω', (∀ j, j ≠ .inl v → ω j = ω' j) → gV v ω = gV v ω')
    (hgV_lp : ∀ v, MemLp (gV v) 2 (graphMeasure μX μW pEdge))
    {gE : Edge n → GraphConfig n S → ℝ} (hgE_meas : ∀ e, Measurable (gE e))
    (hgE_indep : ∀ e ω ω', (∀ j, j ≠ .inr e → ω j = ω' j) → gE e ω = gE e ω')
    (hgE_lp : ∀ e, MemLp (gE e) 2 (graphMeasure μX μW pEdge)) :
    ProbabilityTheory.variance f (graphMeasure μX μW pEdge) ≤
      ∑ v : Fin n, ∫ ω, (f ω - gV v ω) ^ 2 ∂graphMeasure μX μW pEdge +
      ∑ e : Edge n, ∫ ω, (f ω - gE e ω) ^ 2 ∂graphMeasure μX μW pEdge :=
  variance_le_sum_delete_sq μX μW hp hf_meas hf_lp hgV_meas hgV_indep
    (fun v ↦ (hf_lp.sub (hgV_lp v)).integrable_sq) hgE_meas hgE_indep
    (fun e ↦ (hf_lp.sub (hgE_lp e)).integrable_sq)

end WithGraphMeasure

section PermutationSymmetry

/-- Permutation on `Edge n` induced by a vertex permutation `σ : Equiv.Perm (Fin n)`. -/
def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun e := ⟨Sym2.map σ e.1, (Sym2.isDiag_map σ.injective).not.mpr e.2⟩
  invFun e := ⟨Sym2.map σ.symm e.1, (Sym2.isDiag_map σ.symm.injective).not.mpr e.2⟩
  left_inv e := Subtype.ext <| by simp [Sym2.map_map]
  right_inv e := Subtype.ext <| by simp [Sym2.map_map]

@[simp] theorem permEdge_mkEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) {u v : Fin n} (h : u ≠ v) :
    permEdge σ (mkEdge u v h) = mkEdge (σ u) (σ v) (σ.injective.ne h) := by
  exact Subtype.ext rfl

@[simp] theorem permEdge_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEdge σ).symm = permEdge σ.symm := by rfl

/-- Measurable automorphism of `GraphConfig n S` induced by a vertex permutation `σ`. -/
def permConfig {n : ℕ} {S : Type} [MeasurableSpace S] (σ : Equiv.Perm (Fin n)) :
    GraphConfig n S ≃ᵐ GraphConfig n S where
  toFun ω
    | .inl v => ω (.inl (σ.symm v))
    | .inr e => ω (.inr (permEdge σ.symm e))
  invFun ω
    | .inl v => ω (.inl (σ v))
    | .inr e => ω (.inr (permEdge σ e))
  left_inv ω := by
    ext i; rcases i with v | e
    · exact congrArg (vertexMark ω) (σ.symm_apply_apply v)
    · exact congrArg (fun x : Edge n ↦ (ω (.inr x) : Bool × ℝ)) ((permEdge σ).symm_apply_apply e)
  right_inv ω := by
    ext i; rcases i with v | e
    · exact congrArg (vertexMark ω) (σ.apply_symm_apply v)
    · exact congrArg (fun x : Edge n ↦ (ω (.inr x) : Bool × ℝ)) ((permEdge σ).apply_symm_apply e)
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
    rcases i with v | e
    · exact measurable_pi_apply (Sum.inl (σ.symm v))
    · exact measurable_pi_apply (Sum.inr (permEdge σ.symm e))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    rcases i with v | e
    · exact measurable_pi_apply (Sum.inl (σ v))
    · exact measurable_pi_apply (Sum.inr (permEdge σ e))

@[simp] theorem vertexMark_permConfig {n : ℕ} {S : Type} [MeasurableSpace S]
    (σ : Equiv.Perm (Fin n)) (ω : GraphConfig n S) (v : Fin n) :
    vertexMark (permConfig σ ω) v = vertexMark ω (σ.symm v) := by rfl

@[simp] theorem edgeState_permConfig {n : ℕ} {S : Type} [MeasurableSpace S]
    (σ : Equiv.Perm (Fin n)) (ω : GraphConfig n S) (e : Edge n) :
    edgeState (permConfig σ ω) e = edgeState ω (permEdge σ.symm e) := by rfl

@[simp] theorem edgeWeight_permConfig {n : ℕ} {S : Type} [MeasurableSpace S]
    (σ : Equiv.Perm (Fin n)) (ω : GraphConfig n S) (e : Edge n) :
    edgeWeight (permConfig σ ω) e = edgeWeight ω (permEdge σ.symm e) := by rfl

/-- Adjacency in `randomGraph (permConfig σ ω)` pulls back along `σ.symm`. -/
theorem randomGraph_permConfig_adj {n : ℕ} {S : Type} [MeasurableSpace S]
    (σ : Equiv.Perm (Fin n)) (ω : GraphConfig n S) (u v : Fin n) :
    (randomGraph (permConfig σ ω)).Adj u v ↔ (randomGraph ω).Adj (σ.symm u) (σ.symm v) := by
  constructor
  · rintro ⟨h, he⟩; refine ⟨σ.symm.injective.ne h, ?_⟩
    simpa [edgeState_permConfig, permEdge_mkEdge] using he
  · rintro ⟨h, he⟩; refine ⟨fun heq ↦ h (congrArg σ.symm heq), ?_⟩
    simpa [edgeState_permConfig, permEdge_mkEdge] using he

/-- Under constant `pEdge = fun _ ↦ p`, `permConfig σ` preserves `graphMeasure`. -/
theorem measurePreserving_permConfig {n : ℕ} {S : Type} [MeasurableSpace S]
    (μX : Measure S) [SigmaFinite μX] (μW : Measure ℝ) [SigmaFinite μW] (p : ℝ)
    (σ : Equiv.Perm (Fin n)) : MeasurePreserving (permConfig (S := S) σ)
      (graphMeasure μX μW (fun _ ↦ p)) (graphMeasure μX μW (fun _ ↦ p)) := by
  have : ∀ i : Fin n ⊕ Edge n, SigmaFinite (graphCoordMeasure (S := S) μX μW (fun _ ↦ p) i) := by
    rintro (v | e)
    · exact ‹SigmaFinite μX›
    · change SigmaFinite ((bernoulliBoolMeasure p).prod μW); infer_instance
  refine ⟨(permConfig σ).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  let s' : ∀ j : Fin n ⊕ Edge n, Set (GraphFiber S n j)
    | .inl v => (s (.inl (σ v)) : Set S)
    | .inr e => (s (.inr (permEdge σ e)) : Set (Bool × ℝ))
  have hpre : permConfig σ ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Sum.forall]
    refine ⟨fun ⟨hv, he⟩ ↦ ⟨fun v ↦ ?_, fun e ↦ ?_⟩, fun ⟨hv, he⟩ ↦ ⟨fun v ↦ ?_, fun e ↦ ?_⟩⟩
    · have h : vertexMark ω (σ.symm (σ v)) ∈ (s (.inl (σ v)) : Set S) := hv (σ v)
      rwa [σ.symm_apply_apply] at h
    · have h : (ω (.inr ((permEdge σ).symm (permEdge σ e))) : Bool × ℝ) ∈
          (s (.inr (permEdge σ e)) : Set (Bool × ℝ)) := he (permEdge σ e)
      rwa [(permEdge σ).symm_apply_apply] at h
    · have h : vertexMark ω (σ.symm v) ∈ (s (.inl (σ (σ.symm v))) : Set S) := hv (σ.symm v)
      rwa [σ.apply_symm_apply] at h
    · have h : (ω (.inr ((permEdge σ).symm e)) : Bool × ℝ) ∈
          (s (.inr (permEdge σ ((permEdge σ).symm e))) : Set (Bool × ℝ)) := he (permEdge σ.symm e)
      rwa [(permEdge σ).apply_symm_apply] at h
  rw [MeasurableEquiv.map_apply, hpre, graphMeasure_def, Measure.pi_pi, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  congr 1
  · exact Equiv.prod_comp σ (fun v ↦ μX (s (.inl v)))
  · exact Equiv.prod_comp (permEdge σ) (fun e ↦ ((bernoulliBoolMeasure p).prod μW) (s (.inr e)))

end PermutationSymmetry

end Papers.arxiv_2609_26162

end

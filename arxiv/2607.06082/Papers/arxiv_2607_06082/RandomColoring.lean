module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Independence.InfinitePi

/-!
# Lovász Local Lemma, Uniform Coloring Measure, and Additive Chernoff Bound

This module develops the probabilistic primitives used in the upper- and lower-bound proofs of
Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`):

1. **General Lovász Local Lemma on undirected dependency graphs**: specialization of the
   asymmetric Lovász Local Lemma to bidirected simple graphs `G.toDigraph`.
2. **Uniform random palette coloring measure and bad-event bounds**: `uniformColoringMeasure V x`
   on `V → Fin x`, coordinate independence, support-intersection dependency graphs, monochromatic
   probability $(1 / x)^{r - 1}$, and at-most-bicolored bound $2 (2 / x)^{k - 2}$.
3. **Additive rational Chernoff bound**: for `X ~ Bin(n, p)` and `t ≥ 0`,
   `P(X ≥ n * p + t) ≤ exp (-t ^ 2 / (2 * (n * p + t / 3)))`.

## Main declarations

- `Papers.arxiv_2607_06082.general_lovasz_local_lemma_le`,
  `Papers.arxiv_2607_06082.exists_forall_notMem_of_general_lovasz_local_lemma_filter`:
  undirected General Lovász Local Lemma.
- `Papers.arxiv_2607_06082.uniformColoringMeasure`,
  `Papers.arxiv_2607_06082.isEventDependencyDigraph_uniformColoringMeasure`,
  `Papers.arxiv_2607_06082.uniformColoringMeasure_real_monochromatic`,
  `Papers.arxiv_2607_06082.uniformColoringMeasure_real_ncard_image_le_two`: uniform colorings
  and bad-event bounds.
- `Papers.arxiv_2607_06082.binomial_real_ge_add_le_exp`,
  `Papers.arxiv_2607_06082.measureReal_ge_add_le_exp_of_hasLaw_binomial`: additive Chernoff
  inequality.

## Source correspondence

`submission_arxiv2026.tex` (`arXiv:2607.06082v1`, Section 3):
- Theorem 6, Eq. (1) (`submission_arxiv2026.tex:175-182`): `general_lovasz_local_lemma_le`,
  `general_lovasz_local_lemma_pos`, `exists_forall_notMem_of_general_lovasz_local_lemma_filter`.
- Lemma 7, Eq. (2) (`submission_arxiv2026.tex:187-195`): `binomial_real_ge_add_le_exp`,
  `measureReal_ge_add_le_exp_of_hasLaw_binomial`.
- Section 3.1: `uniformColoringMeasure`, `isEventDependencyDigraph_uniformColoringMeasure`,
  `uniformColoringMeasure_real_monochromatic`, `uniformColoringMeasure_real_ncard_image_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06082

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### 1. General Lovász Local Lemma on undirected dependency graphs -/

section GeneralLLL

/-- For a simple graph `G`, the restricted distinct out-neighborhood of `i` inside `J` in
`G.toDigraph` equals `J.filter (G.Adj i ·)`. -/
theorem outNeighborFinsetIn_toDigraph_eq_filter {ι : Type*} (G : SimpleGraph ι)
    [DecidableRel G.Adj] (J : Finset ι) (i : ι) :
    G.toDigraph.outNeighborFinsetIn J i = J.filter (G.Adj i ·) := by
  ext j
  simp only [Digraph.mem_outNeighborFinsetIn, SimpleGraph.toDigraph_adj, Finset.mem_filter]
  exact ⟨fun ⟨hj, _, hadj⟩ ↦ ⟨hj, hadj⟩, fun ⟨hj, hadj⟩ ↦ ⟨hj, hadj.ne.symm, hadj⟩⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **General Lovász Local Lemma on an undirected dependency graph (quantitative lower bound)**:
if `G` is a simple graph whose bidirected digraph `G.toDigraph` is an event dependency digraph for
`(A i)` under `P`, `y i ∈ [0, 1)` for all `i ∈ J`, and
`P.real (A i) ≤ y i * ∏ j ∈ G.toDigraph.outNeighborFinsetIn J i, (1 - y j)` for all `i ∈ J`, then
`∏ i ∈ J, (1 - y i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem general_lovasz_local_lemma_le {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsEventDependencyDigraph G.toDigraph A P) {J : Finset ι} {y : ι → ℝ}
    (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J,
      P.real (A i) ≤ y i * ∏ j ∈ G.toDigraph.outNeighborFinsetIn J i, (1 - y j)) :
    ∏ i ∈ J, (1 - y i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ) :=
  asymmetric_lovasz_local_lemma_le hG hy hA

/-- **General Lovász Local Lemma on an undirected dependency graph (strict positivity)**: under
the undirected Local Lemma hypotheses, `0 < P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem general_lovasz_local_lemma_pos {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsEventDependencyDigraph G.toDigraph A P) {J : Finset ι} {y : ι → ℝ}
    (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J,
      P.real (A i) ≤ y i * ∏ j ∈ G.toDigraph.outNeighborFinsetIn J i, (1 - y j)) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) :=
  asymmetric_lovasz_local_lemma_pos hG hy hA

/-- **General Lovász Local Lemma on an undirected dependency graph (sample existence)**: under
the undirected Local Lemma hypotheses, there exists `ω : Ω` avoiding `A i` for all `i ∈ J`. -/
theorem exists_forall_notMem_of_general_lovasz_local_lemma {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsEventDependencyDigraph G.toDigraph A P) {J : Finset ι} {y : ι → ℝ}
    (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J,
      P.real (A i) ≤ y i * ∏ j ∈ G.toDigraph.outNeighborFinsetIn J i, (1 - y j)) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i :=
  exists_forall_notMem_of_asymmetric_lovasz_local_lemma hG hy hA

/-- **General Lovász Local Lemma (`Finset.filter` neighborhood form, lower bound)**: for a simple
graph `G` with decidable adjacency, if `P.real (A i) ≤ y i * ∏ j ∈ J.filter (G.Adj i ·), (1 - y j)`
for all `i ∈ J`, then `∏ i ∈ J, (1 - y i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem general_lovasz_local_lemma_filter_le {G : SimpleGraph ι} [DecidableRel G.Adj]
    {A : ι → Set Ω} (hG : IsEventDependencyDigraph G.toDigraph A P) {J : Finset ι} {y : ι → ℝ}
    (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ y i * ∏ j ∈ J.filter (G.Adj i ·), (1 - y j)) :
    ∏ i ∈ J, (1 - y i) ≤ P.real (⋂ i ∈ J, (A i)ᶜ) :=
  general_lovasz_local_lemma_le hG hy fun i hi ↦ by
    rw [outNeighborFinsetIn_toDigraph_eq_filter]
    exact hA i hi

/-- **General Lovász Local Lemma (`Finset.filter` neighborhood form, strict positivity)**: under
the decidable-adjacency undirected Local Lemma hypotheses, `0 < P.real (⋂ i ∈ J, (A i)ᶜ)`. -/
theorem general_lovasz_local_lemma_filter_pos {G : SimpleGraph ι} [DecidableRel G.Adj]
    {A : ι → Set Ω} (hG : IsEventDependencyDigraph G.toDigraph A P) {J : Finset ι} {y : ι → ℝ}
    (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ y i * ∏ j ∈ J.filter (G.Adj i ·), (1 - y j)) :
    0 < P.real (⋂ i ∈ J, (A i)ᶜ) :=
  general_lovasz_local_lemma_pos hG hy fun i hi ↦ by
    rw [outNeighborFinsetIn_toDigraph_eq_filter]
    exact hA i hi

/-- **General Lovász Local Lemma (`Finset.filter` neighborhood form, sample existence)**: under
the decidable-adjacency undirected Local Lemma hypotheses, there exists `ω : Ω` avoiding `A i`
for all `i ∈ J`. -/
theorem exists_forall_notMem_of_general_lovasz_local_lemma_filter {G : SimpleGraph ι}
    [DecidableRel G.Adj] {A : ι → Set Ω} (hG : IsEventDependencyDigraph G.toDigraph A P)
    {J : Finset ι} {y : ι → ℝ} (hy : ∀ i ∈ J, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ y i * ∏ j ∈ J.filter (G.Adj i ·), (1 - y j)) :
    ∃ ω : Ω, ∀ i ∈ J, ω ∉ A i :=
  exists_forall_notMem_of_general_lovasz_local_lemma hG hy fun i hi ↦ by
    rw [outNeighborFinsetIn_toDigraph_eq_filter]
    exact hA i hi

end GeneralLLL

/-! ### 2. Uniform random palette coloring measure and bad-event bounds -/

section UniformColoringMeasure

/-- The product measure on vertex colorings `V → Fin x` assigning each vertex independently a
color chosen uniformly at random from `Fin x` (a probability measure when `x ≠ 0`). -/
noncomputable def uniformColoringMeasure (V : Type*) (x : ℕ) : Measure (V → Fin x) :=
  Measure.infinitePi (fun _ : V ↦ uniformOn (Set.univ : Set (Fin x)))

/-- Definitional unfolding of `uniformColoringMeasure`. -/
lemma uniformColoringMeasure_def (V : Type*) (x : ℕ) :
    uniformColoringMeasure V x =
      Measure.infinitePi (fun _ : V ↦ uniformOn (Set.univ : Set (Fin x))) := (rfl)

/-- `uniformColoringMeasure V x` is a probability measure whenever `x ≠ 0`. -/
instance instIsProbabilityMeasureUniformColoringMeasure (V : Type*) (x : ℕ) [NeZero x] :
    IsProbabilityMeasure (uniformColoringMeasure V x) := by
  rw [uniformColoringMeasure_def]
  infer_instance

/-- Under `uniformColoringMeasure V x`, the vertex color evaluations `c ↦ c v` (`v : V`) are
mutually independent. -/
theorem iIndepFun_eval_uniformColoringMeasure (V : Type*) (x : ℕ) [NeZero x] :
    iIndepFun (fun (v : V) (c : V → Fin x) ↦ c v) (uniformColoringMeasure V x) := by
  rw [uniformColoringMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : V ↦ uniformOn (Set.univ : Set (Fin x)))

/-- Under `uniformColoringMeasure V x`, the probability that a single vertex `v` receives a color
in a finite palette subset `T : Finset (Fin x)` equals `#T / x` in `ℝ≥0∞`. -/
theorem uniformColoringMeasure_eval_mem {V : Type*} {x : ℕ} [NeZero x] (v : V)
    (T : Finset (Fin x)) :
    uniformColoringMeasure V x {c | c v ∈ T} = (#T : ℝ≥0∞) / (x : ℝ≥0∞) := by
  rw [uniformColoringMeasure_def]
  have hpre : {c : V → Fin x | c v ∈ T} = (fun c : V → Fin x ↦ c v) ⁻¹' (T : Set (Fin x)) := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply v) MeasurableSet.of_discrete,
    Measure.infinitePi_map_eval]
  rw [← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ,
    Fintype.card_fin]

/-- Real-valued single-vertex color-subset probability under `uniformColoringMeasure V x`:
`(uniformColoringMeasure V x).real {c | c v ∈ T} = #T / x`. -/
theorem uniformColoringMeasure_real_eval_mem {V : Type*} {x : ℕ} [NeZero x] (v : V)
    (T : Finset (Fin x)) :
    (uniformColoringMeasure V x).real {c | c v ∈ T} = (#T : ℝ) / (x : ℝ) := by
  rw [measureReal_def, uniformColoringMeasure_eval_mem, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Under `uniformColoringMeasure V x`, each vertex takes a prescribed color `a : Fin x` with real
probability `1 / x`. -/
theorem uniformColoringMeasure_real_eval_eq {V : Type*} {x : ℕ} [NeZero x] (v : V) (a : Fin x) :
    (uniformColoringMeasure V x).real {c | c v = a} = 1 / (x : ℝ) := by
  simpa using uniformColoringMeasure_real_eval_mem (V := V) v ({a} : Finset (Fin x))

/-- Under `uniformColoringMeasure V x`, all vertices in a finite set `S : Finset V` take colors in
`T : Finset (Fin x)` with real probability `(#T / x) ^ #S`. -/
theorem uniformColoringMeasure_real_forall_mem_finset {V : Type*} {x : ℕ} [NeZero x]
    (S : Finset V) (T : Finset (Fin x)) :
    (uniformColoringMeasure V x).real {c | ∀ v ∈ S, c v ∈ T} = ((#T : ℝ) / (x : ℝ)) ^ #S := by
  have hind := iIndepFun_eval_uniformColoringMeasure V x
  have hset : {c : V → Fin x | ∀ v ∈ S, c v ∈ T} =
      ⋂ v ∈ S, (fun c : V → Fin x ↦ c v) ⁻¹' (T : Set (Fin x)) := by
    ext c; simp
  rw [measureReal_def, hset,
    hind.measure_inter_preimage_eq_mul S (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def,
    show ∀ v : V, (fun c : V → Fin x ↦ c v) ⁻¹' (T : Set (Fin x)) = {c | c v ∈ T} from fun _ ↦ rfl,
    uniformColoringMeasure_real_eval_mem, Finset.prod_const]

/-- Under `uniformColoringMeasure V x`, all vertices in a finite set `S : Finset V` receive the
same fixed color `a : Fin x` with real probability `(1 / x) ^ #S`. -/
theorem uniformColoringMeasure_real_forall_eq_const {V : Type*} {x : ℕ} [NeZero x]
    (S : Finset V) (a : Fin x) :
    (uniformColoringMeasure V x).real {c | ∀ v ∈ S, c v = a} = (1 / (x : ℝ)) ^ #S := by
  simpa using uniformColoringMeasure_real_forall_mem_finset S ({a} : Finset (Fin x))

/-- Any event `A : Set (V → Fin x)` whose membership depends only on the restriction of `c` to a
finite vertex subset `S : Set V` is measurable with respect to the coordinate-block $\sigma$-algebra
`TauCeti.Probability.blockSigma (fun v c ↦ c v) S`. -/
theorem measurableSet_blockSigma_of_eqOn {V : Type*} {x : ℕ} {S : Set V} (hS : S.Finite)
    {A : Set (V → Fin x)} (hA : ∀ c₁ c₂, Set.EqOn c₁ c₂ S → (c₁ ∈ A ↔ c₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun (v : V) (c : V → Fin x) ↦ c v) S] A := by
  have _ : Finite S := hS.to_subtype
  have _ : Countable S := inferInstance
  have _ : Finite (S → Fin x) := inferInstance
  have _ : Countable (S → Fin x) := inferInstance
  let r : (V → Fin x) → (S → Fin x) := fun c v ↦ c v
  have hpre : A = r ⁻¹' (r '' A) := by
    ext c₁
    refine ⟨fun hc₁ ↦ Set.mem_image_of_mem r hc₁, ?_⟩
    rintro ⟨c₂, hc₂, heq⟩
    have hEqOn : Set.EqOn c₁ c₂ S := fun v hv ↦ (congrFun heq ⟨v, hv⟩).symm
    exact (hA c₁ c₂ hEqOn).mpr hc₂
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict, hpre]
  exact ⟨r '' A, MeasurableSet.of_discrete, rfl⟩

/-- **Support-intersection dependency graph for uniform random colorings**: if each event
`A i : Set (V → Fin x)` depends only on the coordinates in a finite vertex subset `S i : Set V`,
then the simple graph `SimpleGraph.fromRel (fun i j ↦ ¬ Disjoint (S i) (S j))` is an undirected
event dependency graph for `(A i)` under `uniformColoringMeasure V x`. -/
theorem isEventDependencyDigraph_uniformColoringMeasure {V ι : Type*} {x : ℕ} [NeZero x]
    (S : ι → Set V) (hS : ∀ i, (S i).Finite) {A : ι → Set (V → Fin x)}
    (hA : ∀ i c₁ c₂, Set.EqOn c₁ c₂ (S i) → (c₁ ∈ A i ↔ c₂ ∈ A i)) :
    IsEventDependencyDigraph
      (SimpleGraph.fromRel (fun i j ↦ ¬ Disjoint (S i) (S j))).toDigraph A
      (uniformColoringMeasure V x) := by
  refine isEventDependencyDigraph_of_blockSigma
    (Ξ := fun (v : V) (c : V → Fin x) ↦ c v)
    (fun v ↦ measurable_pi_apply v)
    (iIndepFun_eval_uniformColoringMeasure V x) S
    (fun i ↦ measurableSet_blockSigma_of_eqOn (hS i) (hA i)) ?_
  intro i j hji hnd
  rw [SimpleGraph.toDigraph_adj, SimpleGraph.fromRel_adj]
  exact ⟨hji.symm, Or.inl hnd⟩

/-- **Monochromatic set probability**: under `uniformColoringMeasure V x`, a finite vertex set `e`
of cardinality `r ≥ 1` is monochromatic with exact real probability `(1 / x) ^ (r - 1)`. -/
theorem uniformColoringMeasure_real_monochromatic {V : Type*} {x : ℕ} [NeZero x] {e : Set V}
    {r : ℕ} (he : e.Finite) (hcard : e.ncard = r) (hr : 1 ≤ r) :
    (uniformColoringMeasure V x).real {c | ∀ u ∈ e, ∀ v ∈ e, c u = c v} =
      (1 / (x : ℝ)) ^ (r - 1) := by
  let E : Finset V := he.toFinset
  have hE_coe : (E : Set V) = e := he.coe_toFinset
  have hE_card : #E = r := by rw [← Set.ncard_coe_finset, hE_coe, hcard]
  obtain ⟨u₀, hu₀⟩ : E.Nonempty := Finset.card_pos.mp (by omega)
  have hEq : {c : V → Fin x | ∀ u ∈ e, ∀ v ∈ e, c u = c v} =
      ⋃ a ∈ (Finset.univ : Finset (Fin x)), {c : V → Fin x | ∀ u ∈ E, c u = a} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left, ← hE_coe,
      Finset.mem_coe]
    exact ⟨fun hc ↦ ⟨c u₀, fun u hu ↦ hc u hu u₀ hu₀⟩,
      fun ⟨a, ha⟩ u hu v hv ↦ (ha u hu).trans (ha v hv).symm⟩
  have hdisj : ((Finset.univ : Finset (Fin x)) : Set (Fin x)).PairwiseDisjoint
      (fun a : Fin x ↦ {c : V → Fin x | ∀ u ∈ E, c u = a}) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun c hca hcb ↦ hab ((hca u₀ hu₀).symm.trans (hcb u₀ hu₀))
  have hmeas : ∀ a ∈ (Finset.univ : Finset (Fin x)),
      MeasurableSet {c : V → Fin x | ∀ u ∈ E, c u = a} := fun a _ ↦ by
    have hs : {c : V → Fin x | ∀ u ∈ E, c u = a} =
        ⋂ u ∈ E, (fun c : V → Fin x ↦ c u) ⁻¹' ({a} : Set (Fin x)) := by ext c; simp
    rw [hs]
    exact E.measurableSet_biInter fun u _ ↦
      (measurable_pi_apply u) (measurableSet_singleton a)
  rw [hEq, measureReal_biUnion_finset hdisj hmeas]
  simp_rw [uniformColoringMeasure_real_forall_eq_const, hE_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne x)
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [hr_eq, pow_succ]
  field_simp [hx_ne]

/-- **At-most-bicolored set probability bound**: under `uniformColoringMeasure V x`, a finite vertex
set `W` of cardinality `k ≥ 2` receives at most two colors with real probability at most
`2 * (2 / x) ^ (k - 2)`. -/
theorem uniformColoringMeasure_real_ncard_image_le_two {V : Type*} {x : ℕ} [NeZero x] {W : Set V}
    {k : ℕ} (hW : W.Finite) (hcard : W.ncard = k) (hk : 2 ≤ k) :
    (uniformColoringMeasure V x).real {c | (c '' W).ncard ≤ 2} ≤ 2 * (2 / (x : ℝ)) ^ (k - 2) := by
  classical
  have hx_pos : 0 < x := NeZero.pos x
  by_cases hx1 : x = 1
  · subst hx1
    have hpow : (1 : ℝ) ≤ (2 / (1 : ℝ)) ^ (k - 2) := one_le_pow₀ (by norm_num)
    exact measureReal_le_one.trans (by norm_num; linarith)
  · have hx2 : 2 ≤ x := by omega
    let Wf : Finset V := hW.toFinset
    have hWf_coe : (Wf : Set V) = W := hW.coe_toFinset
    have hWf_card : #Wf = k := by rw [← Set.ncard_coe_finset, hWf_coe, hcard]
    let pairs : Finset (Finset (Fin x)) := (Finset.univ : Finset (Fin x)).powersetCard 2
    have hsub : {c : V → Fin x | (c '' W).ncard ≤ 2} ⊆
        ⋃ T ∈ pairs, {c : V → Fin x | ∀ v ∈ Wf, c v ∈ T} := by
      intro c hc
      simp only [Set.mem_ofPred_eq] at hc
      let img : Finset (Fin x) := Wf.image c
      have hI_card : #img ≤ 2 := by
        rwa [← Set.ncard_coe_finset, Finset.coe_image, hWf_coe]
      have hdiff : 2 - #img ≤ #((Finset.univ : Finset (Fin x)) \ img) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hdiff
      have hIJ : Disjoint img J :=
        Finset.disjoint_left.mpr fun a haI haJ ↦ (Finset.mem_sdiff.mp (hJsub haJ)).2 haI
      let T : Finset (Fin x) := img ∪ J
      have hT_card : #T = 2 := by
        rw [Finset.card_union_of_disjoint hIJ, hJcard]
        omega
      refine Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩,
        fun v hv ↦ Finset.mem_union_left J (Finset.mem_image_of_mem c hv)⟩
    have hle1 : (uniformColoringMeasure V x).real {c | (c '' W).ncard ≤ 2} ≤
        ∑ T ∈ pairs, (uniformColoringMeasure V x).real {c | ∀ v ∈ Wf, c v ∈ T} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le pairs _)
    have hsum : ∑ T ∈ pairs, (uniformColoringMeasure V x).real {c | ∀ v ∈ Wf, c v ∈ T} =
        ((x.choose 2 : ℕ) : ℝ) * (2 / (x : ℝ)) ^ k := by
      have hterm : ∀ T ∈ pairs,
          (uniformColoringMeasure V x).real {c | ∀ v ∈ Wf, c v ∈ T} = (2 / (x : ℝ)) ^ k := by
        intro T hT
        rw [uniformColoringMeasure_real_forall_mem_finset,
          (Finset.mem_powersetCard.mp hT).2, hWf_card]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hchoose : ((x.choose 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 / 2 := by
      have hnat : 2 * x.choose 2 ≤ x * x := by
        rw [Nat.choose_two_right]
        have hmul : 2 * (x * (x - 1) / 2) ≤ x * (x - 1) := Nat.mul_div_le _ 2
        exact hmul.trans (Nat.mul_le_mul_left x (Nat.sub_le x 1))
      have hreal : (2 : ℝ) * ((x.choose 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
        have hcast : ((2 * x.choose 2 : ℕ) : ℝ) ≤ ((x * x : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hcast
        linarith
      linarith
    have hx_ne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne x)
    have hk_eq : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
    calc
      (uniformColoringMeasure V x).real {c | (c '' W).ncard ≤ 2}
        ≤ ((x.choose 2 : ℕ) : ℝ) * (2 / (x : ℝ)) ^ k := hle1.trans_eq hsum
      _ ≤ ((x : ℝ) ^ 2 / 2) * (2 / (x : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = ((x : ℝ) ^ 2 / 2) * ((2 / (x : ℝ)) ^ 2 * (2 / (x : ℝ)) ^ (k - 2)) := by
        conv_lhs => rw [hk_eq, pow_add, mul_comm ((2 / (x : ℝ)) ^ (k - 2))]
      _ = 2 * (2 / (x : ℝ)) ^ (k - 2) := by
        field_simp [hx_ne]

end UniformColoringMeasure

/-! ### 3. Additive rational Chernoff bound for `Bin(n, p)` -/

section AdditiveChernoff

/-- **Additive rational Chernoff upper-tail bound on `Bin(n, p)`**: for every `n : ℕ`,
`p : unitInterval`, and `t ≥ 0`,
`Bin(n, p).real {k : ℕ | n * p + t ≤ k} ≤ exp (-t ^ 2 / (2 * (n * p + t / 3)))`. -/
theorem binomial_real_ge_add_le_exp (n : ℕ) (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, p).real {k : ℕ | (n : ℝ) * (p : ℝ) + t ≤ (k : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * ((n : ℝ) * (p : ℝ) + t / 3))) := by
  set m : ℝ := (n : ℝ) * (p : ℝ)
  have hm_nonneg : 0 ≤ m := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
  rcases hm_nonneg.eq_or_lt with hm0 | hm_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [← hm0]
      simp
    · have hzero : Bin(n, p).real ({0} : Set ℕ) = 1 := by
        rw [binomial_real_singleton]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
        have hnp : (n : ℝ) = 0 ∨ (p : ℝ) = 0 := mul_eq_zero.mp hm0.symm
        rcases hnp with hn0 | hp0
        · rw [Nat.cast_eq_zero.mp hn0, pow_zero]
        · rw [hp0, sub_zero, one_pow]
      have hsub : {k : ℕ | m + t ≤ (k : ℝ)} ⊆ ({0} : Set ℕ)ᶜ := by
        intro k hk
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff] at hk ⊢
        rintro rfl
        simp only [Nat.cast_zero] at hk
        linarith
      have hcompl : Bin(n, p).real ({0} : Set ℕ)ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), hzero, sub_self]
      have hle0 : Bin(n, p).real {k : ℕ | m + t ≤ (k : ℝ)} ≤ 0 :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans_eq hcompl
      exact hle0.trans (Real.exp_pos _).le
  · set δ : ℝ := t / m
    have hδ : 0 ≤ δ := div_nonneg ht hm_pos.le
    have hch := binomial_real_ge_one_add_mul_le_exp n p hδ
    have ⟨hn_ne, hp_ne⟩ := mul_ne_zero_iff.mp hm_pos.ne'
    have hset : {k : ℕ | m + t ≤ (k : ℝ)} = {k : ℕ | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ (k : ℝ)} := by
      ext k
      have hmul : (1 + δ) * ((p : ℝ) * (n : ℝ)) = m + t := by
        dsimp only [δ, m]
        field_simp [hn_ne, hp_ne]
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmul]
    have hexp : -((p : ℝ) * (n : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3) =
        -t ^ 2 / (2 * (m + t / 3)) := by
      dsimp only [δ, m]
      have hden1 : 2 + 2 * (t / ((n : ℝ) * (p : ℝ))) / 3 ≠ 0 := by positivity
      have hden2 : 2 * ((n : ℝ) * (p : ℝ) + t / 3) ≠ 0 := by positivity
      field_simp [hn_ne, hp_ne, hden1, hden2]
    rwa [hset, ← hexp]

/-- **Additive rational Chernoff upper-tail bound for binomial random variables**: if `X` has law
`Bin(n, p)` under `P` and `t ≥ 0`, then
`P.real {ω | n * p + t ≤ X ω} ≤ exp (-t ^ 2 / (2 * (n * p + t / 3)))`. -/
theorem measureReal_ge_add_le_exp_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X Bin(n, p) P) (ht : 0 ≤ t) :
    P.real {ω | (n : ℝ) * (p : ℝ) + t ≤ (X ω : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * ((n : ℝ) * (p : ℝ) + t / 3))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (n : ℝ) * (p : ℝ) + t ≤ (k : ℝ)) .of_discrete]
  exact binomial_real_ge_add_le_exp n p ht

end AdditiveChernoff

end Papers.arxiv_2607_06082

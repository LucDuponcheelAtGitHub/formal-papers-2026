module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.DependentDomination
public import Papers.arxiv_2610_18312.BoxCrossing

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup

/-!
# Edge Dependency Graph, Renormalization Locality, and Conditional Coupling Helpers

Bounded-degree dependency graph on renormalized directed edges, spatial-temporal support locality
and block-$\sigma$-algebra measurability of renormalized vertex and edge events, and reusable
conditional-expectation and product-Bernoulli coupling lemmas for the quenched first domination,
formalized under standard Lean axioms:

1. **Bounded-degree dependency graph on renormalized directed edges**:
   `renormEdgeDepGraph` and maximum-degree bound `renormEdgeDepDeg = 42`
   (`neighborSet_renormEdgeDepGraph_finite_and_ncard_le`).
2. **Support locality and block-$\sigma$-algebra measurability**:
   restriction congruence `mem_boxCrossEvent_congr` for `boxCrossEvent`, block measurability
   `measurableSet_blockSigma_renormVertexOpen` and `measurableSet_blockSigma_renormEdgeOpen` on
   `corridorRegion` and `edgeRegion`, and cylinder measurability
   `measurableSet_hasInfiniteRenormOpenPath`.
3. **Sub-$\sigma$-algebra conditional expectation and Bernoulli coupling helpers**:
   indicator conditional-expectation upper bounds, conditional factorization across independent
   joins of sub-$\sigma$-algebras, pairwise-to-joint Bernoulli product law identification for
   corridor-cost sharing, and bitwise-conjunction law identification for independent Bernoulli
   product fields.

## Main declarations

- `Papers.arxiv_2610_18312.renormEdgeDepGraph`,
  `Papers.arxiv_2610_18312.renormEdgeDepGraph_adj_iff`,
  `Papers.arxiv_2610_18312.renormEdgeDepDeg`,
  `Papers.arxiv_2610_18312.renormEdgeDepDeg_def`,
  `Papers.arxiv_2610_18312.neighborSet_renormEdgeDepGraph_finite_and_ncard_le`.
- `Papers.arxiv_2610_18312.mem_boxCrossEvent_congr`,
  `Papers.arxiv_2610_18312.measurableSet_blockSigma_renormVertexOpen`,
  `Papers.arxiv_2610_18312.measurableSet_blockSigma_renormEdgeOpen`,
  `Papers.arxiv_2610_18312.measurableSet_hasInfiniteRenormOpenPath`.
- `Papers.arxiv_2610_18312.condExp_indicator_ae_le_of_forall_measureReal_le`,
  `Papers.arxiv_2610_18312.condExp_indicator_inter_sup_eq_mul_of_indep`,
  `Papers.arxiv_2610_18312.map_eq_bernoulliProdMeasure_of_pair`,
  `Papers.arxiv_2610_18312.map_and_eq_bernoulliProdMeasure_of_indep`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`), Section 7.2.3
("First domination", lines 1793–1890):
- Bounded-degree edge dependency graph (lines 1841–1854, `\label{lem:regions}`(iii)):
  `renormEdgeDepGraph`, `renormEdgeDepDeg`,
  `neighborSet_renormEdgeDepGraph_finite_and_ncard_le`.
- Corridor and edge region locality (`\label{eq:ladder}`, `\label{lem:regions}`(i)–(ii)):
  `mem_boxCrossEvent_congr`, `measurableSet_blockSigma_renormVertexOpen`,
  `measurableSet_blockSigma_renormEdgeOpen`, `measurableSet_hasInfiniteRenormOpenPath`.
- Conditional independence, corridor-cost sharing, and edge-conjunction helpers (lines 1828–1890):
  `condExp_indicator_inter_sup_eq_mul_of_indep`, `map_eq_bernoulliProdMeasure_of_pair`,
  `map_and_eq_bernoulliProdMeasure_of_indep`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 1: Bounded-Degree Dependency Graph on Renormalized Directed Edges -/

section EdgeDepGraph

/-- Finite-range dependency graph on directed edges `(v, d)` of the renormalized lattice
$\mathbb{V}$, connecting distinct edges whose base floors differ by at most $1$ and whose base
column indices differ by at most $3$. -/
def renormEdgeDepGraph : SimpleGraph (EvenLatticeSite × Bool) where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧ |(e₁.1.1.2 : ℤ) - (e₂.1.1.2 : ℤ)| ≤ 1 ∧ |e₁.1.1.1 - e₂.1.1.1| ≤ 3
  symm := ⟨fun _ _ ⟨hne, ht, hx⟩ ↦
    ⟨hne.symm, by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `renormEdgeDepGraph`. -/
@[simp]
theorem renormEdgeDepGraph_adj_iff {e₁ e₂ : EvenLatticeSite × Bool} :
    renormEdgeDepGraph.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ |(e₁.1.1.2 : ℤ) - (e₂.1.1.2 : ℤ)| ≤ 1 ∧ |e₁.1.1.1 - e₂.1.1.1| ≤ 3 := by
  rfl

/-- Uniform degree upper bound $7 \times 3 \times 2 = 42$ for `renormEdgeDepGraph`. -/
def renormEdgeDepDeg : ℕ := 42

/-- Definitional evaluation of `renormEdgeDepDeg`. -/
@[simp]
theorem renormEdgeDepDeg_def : renormEdgeDepDeg = 42 := by rfl

/-- Every vertex in `renormEdgeDepGraph` has finite neighbor set of cardinality at most
`renormEdgeDepDeg = 42`. -/
theorem neighborSet_renormEdgeDepGraph_finite_and_ncard_le (e : EvenLatticeSite × Bool) :
    (renormEdgeDepGraph.neighborSet e).Finite ∧
      (renormEdgeDepGraph.neighborSet e).ncard ≤ renormEdgeDepDeg := by
  classical
  let f : EvenLatticeSite × Bool → ℤ × ℤ × Bool := fun x ↦ (x.1.1.1, (x.1.1.2 : ℤ), x.2)
  have hf : Function.Injective f := by
    rintro ⟨v₁, d₁⟩ ⟨v₂, d₂⟩ h
    simp only [f, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext (EvenLatticeSite.ext h.1 h.2.1) h.2.2
  let B : Finset (ℤ × ℤ × Bool) :=
    Finset.Icc (e.1.1.1 - 3) (e.1.1.1 + 3) ×ˢ
      (Finset.Icc ((e.1.1.2 : ℤ) - 1) ((e.1.1.2 : ℤ) + 1) ×ˢ (Finset.univ : Finset Bool))
  have hsub : f '' renormEdgeDepGraph.neighborSet e ⊆ (B : Set (ℤ × ℤ × Bool)) := by
    rintro _ ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_neighborSet, renormEdgeDepGraph_adj_iff] at he'
    obtain ⟨_, ht, hx⟩ := he'
    rw [abs_le] at ht hx
    simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
      Finset.mem_univ, and_true, f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hfin : (renormEdgeDepGraph.neighborSet e).Finite :=
    (B.finite_toSet.preimage hf.injOn).subset fun x hx ↦ hsub ⟨x, hx, rfl⟩
  have hcard_B : B.card = 42 := by
    simp only [B, Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    have h1 : (e.1.1.1 + 3 + 1 - (e.1.1.1 - 3)).toNat = 7 := by omega
    have h2 : ((e.1.1.2 : ℤ) + 1 + 1 - ((e.1.1.2 : ℤ) - 1)).toNat = 3 := by omega
    rw [h1, h2]
  refine ⟨hfin, ?_⟩
  calc
    (renormEdgeDepGraph.neighborSet e).ncard
      = (f '' renormEdgeDepGraph.neighborSet e).ncard := (Set.ncard_image_of_injective _ hf).symm
    _ ≤ (B : Set (ℤ × ℤ × Bool)).ncard := Set.ncard_le_ncard hsub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ = renormEdgeDepDeg := hcard_B

end EdgeDepGraph

/-! ### Section 2: Support Locality and Block-$\sigma$-Algebra Measurability -/

section LocalityAndMeasurability

/-- Composition of a measurable map with a sub-$\sigma$-algebra-measurable map. -/
theorem measurable_comp_sub {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {g : β → γ} {f : α → β}
    (hg : Measurable g) (hf : Measurable[mα] f) :
    Measurable[mα] (fun x ↦ g (f x)) :=
  fun _ hs ↦ (hs.preimage hg).preimage hf

/-- Product pairing of two sub-$\sigma$-algebra-measurable maps. -/
theorem measurable_prodMk_sub {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → β} {g : α → γ}
    (hf : Measurable[mα] f) (hg : Measurable[mα] g) :
    Measurable[mα] (fun x ↦ (f x, g x)) :=
  hf.prodMk hg

/-- Product-space measurability wrt a sub-$\sigma$-algebra from coordinatewise measurability. -/
theorem measurable_pi_sub {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : ∀ i, α → β i}
    (hf : ∀ i, Measurable[mα] (f i)) :
    Measurable[mα] (fun x i ↦ f i x) :=
  (@measurable_pi_iff α ι β mα _ (fun x i ↦ f i x)).mpr hf

/-- Sub-$\sigma$-algebra measurability of the Boolean indicator `fun x ↦ decide (x ∈ s)`. -/
theorem measurable_decide_mem {α : Type*} {m : MeasurableSpace α} {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet[m] s) :
    Measurable[m] (fun x ↦ decide (x ∈ s)) := by
  classical
  intro t _
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · have h : (fun x ↦ decide (x ∈ s)) ⁻¹' t = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        change decide (x ∈ s) ∈ t
        cases decide (x ∈ s) <;> assumption
    rw [h]; exact @MeasurableSet.univ α m
  · have h : (fun x ↦ decide (x ∈ s)) ⁻¹' t = s := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, ht, hf]
    rwa [h]
  · have h : (fun x ↦ decide (x ∈ s)) ⁻¹' t = sᶜ := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, ht, hf]
    rw [h]; exact hs.compl
  · have h : (fun x ↦ decide (x ∈ s)) ⁻¹' t = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        change decide (x ∈ s) ∈ t at hx
        cases hdec : decide (x ∈ s) <;> rw [hdec] at hx <;> contradiction
    rw [h]; exact @MeasurableSet.empty α m

private lemma hasOrientedSitePathIn_congr_eqOn {B : Set EvenLatticeSite}
    {η η' : EvenLatticeSite → Bool} (h : Set.EqOn η η' B) {a c : EvenLatticeSite} :
    HasOrientedSitePathIn η B a c ↔ HasOrientedSitePathIn η' B a c := by
  have hdir : ∀ {ξ₁ ξ₂ : EvenLatticeSite → Bool}, Set.EqOn ξ₁ ξ₂ B →
      ∀ {x y : EvenLatticeSite}, HasOrientedSitePathIn ξ₁ B x y →
        HasOrientedSitePathIn ξ₂ B x y := by
    intro ξ₁ ξ₂ heq x y hp
    induction hp with
    | refl hz => exact .refl hz
    | step hz hs hu hr ih => exact .step hz hs (heq hr.start_mem ▸ hu) ih
  exact ⟨hdir h, hdir h.symm⟩

/-- Membership in `boxCrossEvent A B C` depends only on the restriction of $\eta$ to the ambient
region $B$. -/
theorem mem_boxCrossEvent_congr {A B C : Set EvenLatticeSite} {η η' : EvenLatticeSite → Bool}
    (h : Set.EqOn η η' B) :
    η ∈ boxCrossEvent A B C ↔ η' ∈ boxCrossEvent A B C := by
  simp only [mem_boxCrossEvent_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ hasOrientedSitePathIn_congr_eqOn h

private lemma measurableSet_blockSigma_of_finite_eqOn {S : Set EvenLatticeSite} (hS : S.Finite)
    {E : Set (EvenLatticeSite → Bool)}
    (hcongr : ∀ ⦃η η' : EvenLatticeSite → Bool⦄, Set.EqOn η η' S → (η ∈ E ↔ η' ∈ E)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (η : EvenLatticeSite → Bool) ↦ η z) S] E := by
  classical
  let _ : Finite S := hS.to_subtype
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
  let extS : (S → Bool) → (EvenLatticeSite → Bool) :=
    fun x u ↦ if hu : u ∈ S then x ⟨u, hu⟩ else false
  have hmES : MeasurableSet {x : S → Bool | extS x ∈ E} := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  refine ⟨{x | extS x ∈ E}, hmES, ?_⟩
  ext η; exact hcongr fun u hu ↦ by simp [extS, hu]

private lemma finite_corridorRegion (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    (corridorRegion β L w X v).Finite := by
  rw [corridorRegion_def]
  split_ifs
  · exact Set.finite_empty
  · rw [corridorBox_def]; exact finite_parallelogramBox _ _ _

private lemma finite_edgeRegion (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite) (d : Bool) :
    (edgeRegion β L X v d).Finite := by
  rw [edgeRegion_def]
  refine Set.Finite.union ?_ ?_
  · cases d
    · rw [vertexTransportBox_def, transportBox_false, transportBoxNeg_def]
      exact finite_parallelogramBox _ _ _
    · rw [vertexTransportBox_def, transportBox_true, transportBoxPos_def]
      exact finite_parallelogramBox _ _ _
  · cases d
    · rw [Bool.not_false, vertexTruncTransportBox_def, truncTransportBox_true,
        truncTransportBoxPos_def]
      exact finite_parallelogramBox _ _ _
    · rw [Bool.not_true, vertexTruncTransportBox_def, truncTransportBox_false,
        truncTransportBoxNeg_def]
      exact finite_parallelogramBox _ _ _

/-- `renormVertexOpen β L w X v` is measurable with respect to the coordinate block
$\sigma$-algebra on `corridorRegion β L w X v`. -/
theorem measurableSet_blockSigma_renormVertexOpen (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (η : EvenLatticeSite → Bool) ↦ η z) (corridorRegion β L w X v)]
      (renormVertexOpen β L w X v) := by
  refine measurableSet_blockSigma_of_finite_eqOn (finite_corridorRegion β L w X v)
    fun η η' heq ↦ ?_
  rcases eq_or_ne (discardedRun X v.1.2) 0 with hk0 | hkne
  · simp [renormVertexOpen_of_discardedRun_eq_zero β L w X hk0]
  · have hk_pos : 0 < discardedRun X v.1.2 := Nat.pos_of_ne_zero hkne
    rw [renormVertexOpen_of_discardedRun_pos β L w X hk_pos, mem_ladderEvent_iff,
      mem_ladderEvent_iff]
    rw [corridorRegion_of_discardedRun_pos β L w X hk_pos] at heq
    have hsub_lad := vertexLadder_subset_corridorBox β L w X v
    refine and_congr (forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_)
      (forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_)
    · rw [vertCrossEvent_def]
      refine mem_boxCrossEvent_congr (heq.mono fun u hu ↦ hsub_lad ?_)
      rw [vertexLadder_def, ladderSet_def]; exact .inl (Set.mem_iUnion₂.mpr ⟨j, hj, hu⟩)
    · have hrung : ladderRung L w
          ((vertexBottomMid β L X v).1 - (3 : ℝ) / 2 * (w : ℝ), (vertexBottomMid β L X v).2) j ⊆
          corridorBox β L w X v := fun u hu ↦ by
        refine hsub_lad ?_
        rw [vertexLadder_def, ladderSet_def]; exact .inr (Set.mem_iUnion₂.mpr ⟨j, hj, hu⟩)
      split_ifs
      · rw [rightCrossEvent_def]; exact mem_boxCrossEvent_congr (heq.mono hrung)
      · rw [leftCrossEvent_def]; exact mem_boxCrossEvent_congr (heq.mono hrung)

/-- `renormEdgeOpen β L X v d` is measurable with respect to the coordinate block
$\sigma$-algebra on `edgeRegion β L X v d`. -/
theorem measurableSet_blockSigma_renormEdgeOpen (β : ℝ) (L : ℕ) (X : ℕ → Bool)
    (v : EvenLatticeSite) (d : Bool) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (η : EvenLatticeSite → Bool) ↦ η z) (edgeRegion β L X v d)]
      (renormEdgeOpen β L X v d) := by
  refine measurableSet_blockSigma_of_finite_eqOn (finite_edgeRegion β L X v d) fun η η' heq ↦ ?_
  rw [mem_renormEdgeOpen_iff, mem_renormEdgeOpen_iff, vertCrossEvent_def, vertCrossEvent_def]
  rw [edgeRegion_def] at heq
  exact and_congr (mem_boxCrossEvent_congr (heq.mono Set.subset_union_left))
    (mem_boxCrossEvent_congr (heq.mono Set.subset_union_right))

/-- Cylinder measurability of `{η | HasInfiniteRenormOpenPath β L w X η v₀}`. -/
theorem measurableSet_hasInfiniteRenormOpenPath (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v₀ : EvenLatticeSite) :
    MeasurableSet {η | HasInfiniteRenormOpenPath β L w X η v₀} := by
  classical
  let Φ : (EvenLatticeSite → Bool) → (EvenLatticeSite × Bool → Bool) := fun η e ↦
    decide (η ∈ renormVertexOpen β L w X e.1) && decide (η ∈ renormEdgeOpen β L X e.1 e.2)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.mpr fun e ↦
      (measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp
        ((measurable_decide_mem (measurableSet_renormVertexOpen β L w X e.1)).prodMk
          (measurable_decide_mem (measurableSet_renormEdgeOpen β L X e.1 e.2)))
  have hpre : {η | HasInfiniteRenormOpenPath β L w X η v₀} =
      Φ ⁻¹' {b | HasInfiniteOrientedBondRay b v₀} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hasInfiniteRenormOpenPath_def,
      hasInfiniteOrientedBondRay_def, Φ, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨γ, h0, hv, he⟩ ↦ ⟨γ, h0, fun n ↦ ?_⟩, fun ⟨γ, h0, hstep⟩ ↦ ⟨γ, h0, ?_, ?_⟩⟩
    · obtain ⟨d, hd, hed⟩ := he n; exact ⟨d, hd, hv n, hed⟩
    · exact fun n ↦ (hstep n).choose_spec.2.1
    · intro n; obtain ⟨d, hd, _, hed⟩ := hstep n; exact ⟨d, hd, hed⟩
  rw [hpre]
  exact (measurableSet_hasInfiniteOrientedBondRay v₀).preimage hΦ

end LocalityAndMeasurability

/-! ### Section 3: Conditional Independence and Product-Bernoulli Coupling Helpers -/

section ProbabilityHelpers

/-- Pullback $\sigma$-algebra monotonicity along composition with a measurable map. -/
theorem comap_comp_le {α β γ : Type*} [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    (f : α → β) {g : β → γ} (hg : Measurable g) :
    MeasurableSpace.comap (fun x ↦ g (f x)) mγ ≤ MeasurableSpace.comap f mβ :=
  fun _ ⟨s, hs, hpre⟩ ↦ ⟨g ⁻¹' s, hs.preimage hg, hpre⟩

/-- Independence of the coordinate pullback $\sigma$-algebras on a binary product probability
space. -/
theorem indep_comap_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Indep (MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance)
      (MeasurableSpace.comap (Prod.snd : α × β → β) inferInstance) (μ.prod ν) := by
  rw [Indep_iff]
  rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  have hst : (Prod.fst ⁻¹' s : Set (α × β)) ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
  have hs' : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ Set.univ := by ext; simp
  have ht' : (Prod.snd ⁻¹' t : Set (α × β)) = Set.univ ×ˢ t := by ext; simp
  rw [hst, hs', ht', Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- Transfer of `iIndepFun` along a measure-preserving projection. -/
theorem iIndepFun_comp_of_map_eq {ι Ω α : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {μ : Measure α} {π : Ω → α} (hπ : Measurable π) (hmap : P.map π = μ)
    {g : ∀ i, α → β i} (hg_meas : ∀ i, Measurable (g i)) (hg_ind : iIndepFun g μ) :
    iIndepFun (fun i ω ↦ g i (π ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hg_ind ⊢
  intro S A hA
  have hpre_inter : (⋂ i ∈ S, (fun ω ↦ g i (π ω)) ⁻¹' A i) =
      π ⁻¹' (⋂ i ∈ S, g i ⁻¹' A i) := by ext ω; simp
  have hm_inter : MeasurableSet (⋂ i ∈ S, g i ⁻¹' A i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hA i hi).preimage (hg_meas i)
  rw [hpre_inter, ← Measure.map_apply hπ hm_inter, hmap, hg_ind S hA]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hmap, Measure.map_apply hπ ((hA i hi).preimage (hg_meas i))]; rfl

/-- `blockSigma` distributes over binary set unions as `⊔` of measurable spaces. -/
theorem blockSigma_union {ι Ω : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (Z : ∀ i, Ω → β i) (S T : Set ι) :
    TauCeti.Probability.blockSigma Z (S ∪ T) =
      TauCeti.Probability.blockSigma Z S ⊔ TauCeti.Probability.blockSigma Z T := by
  refine le_antisymm ?_ (sup_le (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
    (TauCeti.Probability.blockSigma_mono Set.subset_union_right))
  rw [TauCeti.Probability.blockSigma_le_iff]
  rintro i (hi | hi)
  · exact (TauCeti.Probability.measurable_blockSigma_of_mem hi).mono le_sup_left le_rfl
  · exact (TauCeti.Probability.measurable_blockSigma_of_mem hi).mono le_sup_right le_rfl

/-- `blockSigma Z Set.univ` equals the supremum of coordinate pullback $\sigma$-algebras. -/
theorem blockSigma_univ {ι Ω : Type*} {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)]
    (Z : ∀ i, Ω → β i) :
    TauCeti.Probability.blockSigma Z Set.univ =
      ⨆ i : ι, MeasurableSpace.comap (Z i) (mβ i) := by
  simp [TauCeti.Probability.blockSigma_def]

/-- Almost-sure upper bound on `P[A.indicator 1 | m]` from setwise probability bounds on `m`-events.
-/
theorem condExp_indicator_ae_le_of_forall_measureReal_le {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (hm : m ≤ m0) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ}
    (hle : ∀ E : Set Ω, MeasurableSet[m] E → P.real (E ∩ A) ≤ c * P.real E) :
    P[A.indicator (1 : Ω → ℝ) | m] ≤ᵐ[P] fun _ ↦ c := by
  classical
  have hge_compl : (fun _ : Ω ↦ 1 - c) ≤ᵐ[P] P[Aᶜ.indicator (1 : Ω → ℝ) | m] := by
    refine ae_le_condExp_indicator_of_forall_measureReal_ge hm hA.compl
      fun E hE ↦ ?_
    have hE0 : MeasurableSet E := hm _ hE
    have hd : Disjoint (E ∩ A) (E ∩ Aᶜ) :=
      Disjoint.mono_left Set.inter_subset_right
        (Disjoint.mono_right Set.inter_subset_right disjoint_compl_right)
    have hun : (E ∩ A) ∪ (E ∩ Aᶜ) = E := by
      ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hpart : P.real (E ∩ A) + P.real (E ∩ Aᶜ) = P.real E := by
      rw [← measureReal_union hd (hE0.inter hA.compl), hun]
    linarith [hle E hE]
  have hsum_fn : A.indicator (1 : Ω → ℝ) + Aᶜ.indicator (1 : Ω → ℝ) = fun _ ↦ (1 : ℝ) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have hce_add : P[A.indicator (1 : Ω → ℝ) | m] + P[Aᶜ.indicator (1 : Ω → ℝ) | m] =ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
    refine (condExp_add (integrable_indicator_one hA)
      (integrable_indicator_one hA.compl) m).symm.trans ?_
    rw [hsum_fn, condExp_const hm (1 : ℝ)]
  filter_upwards [hge_compl, hce_add] with ω h1 h2
  have h2' : P[A.indicator (1 : Ω → ℝ) | m] ω + P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω = 1 := h2
  have h1' : 1 - c ≤ P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω := h1
  linarith

private lemma exists_measurable_condExp_indicator_rep {Ω : Type*}
    {mY m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmY : mY ≤ m) (hm : m ≤ m0) {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∃ g : Ω → ℝ, Measurable[mY] g ∧ (∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) ∧
      g =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | mY] ∧
      ∀ E : Set Ω, MeasurableSet[mY] E →
        ∫⁻ ω, E.indicator (fun ω ↦ ENNReal.ofReal (g ω)) ω ∂P = P (E ∩ A) := by
  classical
  have hA0 : MeasurableSet A := hm _ hA
  have hmY0 : mY ≤ m0 := hmY.trans hm
  let g₀ := P[A.indicator (1 : Ω → ℝ) | mY]
  let g : Ω → ℝ := fun ω ↦ min 1 (max 0 (g₀ ω))
  have hg₀_nn : 0 ≤ᵐ[P] g₀ :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hg₀_le1 : g₀ ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
    condExp_le_nonneg_const zero_le_one
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
  have hg_ae : g =ᵐ[P] g₀ := by
    filter_upwards [hg₀_nn, hg₀_le1] with ω h0 h1
    change min 1 (max 0 (g₀ ω)) = g₀ ω
    rw [max_eq_right (show 0 ≤ g₀ ω from h0), min_eq_right h1]
  have hg₀_m : Measurable[mY] g₀ := stronglyMeasurable_condExp.measurable
  have hg_m : Measurable[mY] g :=
    measurable_comp_sub (g := fun r : ℝ ↦ min 1 (max 0 r))
      (measurable_const.min (measurable_const.max measurable_id)) hg₀_m
  have hg_Icc : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine ⟨g, hg_m, hg_Icc, hg_ae, fun E hE ↦ ?_⟩
  have hE0 : MeasurableSet E := hmY0 _ hE
  have hg_int : Integrable g P :=
    Integrable.of_mem_Icc 0 1 (hg_m.mono hmY0 le_rfl).aemeasurable (Eventually.of_forall hg_Icc)
  rw [lintegral_indicator hE0,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
      (Eventually.of_forall fun ω ↦ (hg_Icc ω).1),
    setIntegral_congr_ae hE0 (hg_ae.mono fun _ h _ ↦ h),
    setIntegral_condExp hmY0 (integrable_indicator_one hA0) hE]
  change ENNReal.ofReal (∫ x in E, A.indicator (fun _ ↦ (1 : ℝ)) x ∂P) = P (E ∩ A)
  rw [setIntegral_indicator hA0, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Factorization of conditional expectations `P[(A₁ ∩ A₂).indicator 1 | mY₁ ⊔ mY₂]` when
`(mY₁, A₁) ≤ m₁` and `(mY₂, A₂) ≤ m₂` lie in independent sub-$\sigma$-algebras `m₁` and `m₂`. -/
theorem condExp_indicator_inter_sup_eq_mul_of_indep {Ω : Type*}
    {mY₁ mY₂ m₁ m₂ : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmY₁ : mY₁ ≤ m₁) (hmY₂ : mY₂ ≤ m₂) (hm₁ : m₁ ≤ m0) (hm₂ : m₂ ≤ m0)
    {P : Measure Ω} [IsProbabilityMeasure P] (hind : Indep m₁ m₂ P)
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet[m₁] A₁) (hA₂ : MeasurableSet[m₂] A₂) :
    P[(A₁ ∩ A₂).indicator (1 : Ω → ℝ) | mY₁ ⊔ mY₂] =ᵐ[P]
      P[A₁.indicator (1 : Ω → ℝ) | mY₁] * P[A₂.indicator (1 : Ω → ℝ) | mY₂] := by
  classical
  have hA₁0 : MeasurableSet A₁ := hm₁ _ hA₁
  have hA₂0 : MeasurableSet A₂ := hm₂ _ hA₂
  have hmY₁0 : mY₁ ≤ m0 := hmY₁.trans hm₁
  have hmY₂0 : mY₂ ≤ m0 := hmY₂.trans hm₂
  have hmSup : mY₁ ⊔ mY₂ ≤ m0 := sup_le hmY₁0 hmY₂0
  obtain ⟨g₁, hg₁_m, hg₁_Icc, hg₁_ae, hg₁_int⟩ :=
    exists_measurable_condExp_indicator_rep (P := P) hmY₁ hm₁ hA₁
  obtain ⟨g₂, hg₂_m, hg₂_Icc, hg₂_ae, hg₂_int⟩ :=
    exists_measurable_condExp_indicator_rep (P := P) hmY₂ hm₂ hA₂
  have hprod_m : Measurable[mY₁ ⊔ mY₂] (fun ω ↦ g₁ ω * g₂ ω) :=
    (hg₁_m.mono le_sup_left le_rfl).mul (hg₂_m.mono le_sup_right le_rfl)
  have hprod_int : Integrable (fun ω ↦ g₁ ω * g₂ ω) P :=
    Integrable.of_mem_Icc 0 1 (hprod_m.mono hmSup le_rfl).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨mul_nonneg (hg₁_Icc ω).1 (hg₂_Icc ω).1,
        by nlinarith [(hg₁_Icc ω).1, (hg₁_Icc ω).2, (hg₂_Icc ω).1, (hg₂_Icc ω).2]⟩)
  have hce_eq : P[(A₁ ∩ A₂).indicator (1 : Ω → ℝ) | mY₁ ⊔ mY₂] =ᵐ[P] fun ω ↦ g₁ ω * g₂ ω := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmSup
      (integrable_indicator_one (hA₁0.inter hA₂0))
      (fun _ _ _ ↦ hprod_int.integrableOn) (fun E hE _ ↦ ?_)
      hprod_m.stronglyMeasurable.aestronglyMeasurable).symm
    let μ₁ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (g₁ ω * g₂ ω)
    let μ₂ : Measure Ω := P.restrict (A₁ ∩ A₂)
    have hrect : ∀ (E₁ E₂ : Set Ω), MeasurableSet[mY₁] E₁ → MeasurableSet[mY₂] E₂ →
        μ₁ (E₁ ∩ E₂) = μ₂ (E₁ ∩ E₂) := by
      intro E₁ E₂ hE₁ hE₂
      have hE₁0 : MeasurableSet E₁ := hmY₁0 _ hE₁
      have hE₂0 : MeasurableSet E₂ := hmY₂0 _ hE₂
      have rhs_eq : μ₂ (E₁ ∩ E₂) = P (E₁ ∩ A₁) * P (E₂ ∩ A₂) := by
        rw [Measure.restrict_apply (hE₁0.inter hE₂0),
          show (E₁ ∩ E₂) ∩ (A₁ ∩ A₂) = (E₁ ∩ A₁) ∩ (E₂ ∩ A₂) by ext; simp; tauto]
        exact (Indep_iff _ _ P).mp hind _ _ ((hmY₁ _ hE₁).inter hA₁) ((hmY₂ _ hE₂).inter hA₂)
      have lhs_eq : μ₁ (E₁ ∩ E₂) =
          ∫⁻ ω, (E₁.indicator (fun ω ↦ ENNReal.ofReal (g₁ ω)) ω) *
            (E₂.indicator (fun ω ↦ ENNReal.ofReal (g₂ ω)) ω) ∂P := by
        rw [withDensity_apply _ (hE₁0.inter hE₂0), ← lintegral_indicator (hE₁0.inter hE₂0)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases h1 : ω ∈ E₁ <;> by_cases h2 : ω ∈ E₂ <;>
          simp [h1, h2, ENNReal.ofReal_mul (hg₁_Icc ω).1]
      have hm_f1 : Measurable[m₁] (E₁.indicator fun ω ↦ ENNReal.ofReal (g₁ ω)) :=
        (measurable_comp_sub ENNReal.measurable_ofReal (hg₁_m.mono hmY₁ le_rfl)).indicator
          (hmY₁ _ hE₁)
      have hm_f2 : Measurable[m₂] (E₂.indicator fun ω ↦ ENNReal.ofReal (g₂ ω)) :=
        (measurable_comp_sub ENNReal.measurable_ofReal (hg₂_m.mono hmY₂ le_rfl)).indicator
          (hmY₂ _ hE₂)
      rw [rhs_eq, lhs_eq, lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        hm₁ hm₂ hind hm_f1 hm_f2, hg₁_int E₁ hE₁, hg₂_int E₂ hE₂]
    have hμ₁_fin : IsFiniteMeasure μ₁ := by
      refine ⟨?_⟩
      have heq := hrect Set.univ Set.univ (@MeasurableSet.univ Ω mY₁) (@MeasurableSet.univ Ω mY₂)
      rw [Set.univ_inter] at heq; rw [heq]; exact measure_lt_top _ _
    have hE_eq : μ₁ E = μ₂ E :=
      ext_on_measurableSpace_of_generate_finite (μ := μ₁) (ν := μ₂) m0
        {s : Set Ω | ∃ t₁ t₂, MeasurableSet[mY₁] t₁ ∧ MeasurableSet[mY₂] t₂ ∧ s = t₁ ∩ t₂}
        (by rintro _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩; exact hrect t₁ t₂ ht₁ ht₂)
        hmSup
        (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mY₁ mY₂)
        (MeasurableSpace.isPiSystem_inter_measurableSet mY₁ mY₂)
        (by rw [← Set.univ_inter Set.univ]
            exact hrect Set.univ Set.univ (@MeasurableSet.univ Ω mY₁) (@MeasurableSet.univ Ω mY₂))
        hE
    have hprod_nn : ∀ ω, 0 ≤ g₁ ω * g₂ ω := fun ω ↦ mul_nonneg (hg₁_Icc ω).1 (hg₂_Icc ω).1
    rw [withDensity_apply _ (hmSup _ hE),
      ← ofReal_integral_eq_lintegral_ofReal hprod_int.integrableOn (Eventually.of_forall hprod_nn),
      Measure.restrict_apply (hmSup _ hE), Set.inter_comm] at hE_eq
    have hint_nn : 0 ≤ ∫ x in E, g₁ x * g₂ x ∂P :=
      setIntegral_nonneg_of_ae_restrict (Eventually.of_forall hprod_nn)
    have hRHS : ∫ x in E, (A₁ ∩ A₂).indicator (1 : Ω → ℝ) x ∂P = P.real ((A₁ ∩ A₂) ∩ E) := by
      change ∫ x in E, (A₁ ∩ A₂).indicator (fun _ ↦ (1 : ℝ)) x ∂P = P.real ((A₁ ∩ A₂) ∩ E)
      rw [setIntegral_indicator (hA₁0.inter hA₂0), setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]
    have hLHS : ∫ x in E, g₁ x * g₂ x ∂P = P.real ((A₁ ∩ A₂) ∩ E) := by
      have hto := congrArg ENNReal.toReal hE_eq
      rwa [ENNReal.toReal_ofReal hint_nn, ← measureReal_def] at hto
    exact hLHS.trans hRHS.symm
  filter_upwards [hce_eq, hg₁_ae, hg₂_ae] with ω hce h1 h2
  rw [hce, h1, h2, Pi.mul_apply]

/-- Re-grouping independence across four sub-$\sigma$-algebras when `(a₁ ⊔ a₂)` is independent of
`(b₁ ⊔ b₂)`, `a₁` is independent of `a₂`, and `b₁` is independent of `b₂`. -/
theorem indep_sup_sup_of_indep {Ω : Type*} {a₁ a₂ b₁ b₂ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] (ha₁ : a₁ ≤ m0) (ha₂ : a₂ ≤ m0) (hb₁ : b₁ ≤ m0) (hb₂ : b₂ ≤ m0)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : Indep a₁ a₂ P) (hb : Indep b₁ b₂ P) (hab : Indep (a₁ ⊔ a₂) (b₁ ⊔ b₂) P) :
    Indep (a₁ ⊔ b₁) (a₂ ⊔ b₂) P := by
  have h1 : Indep a₁ (a₂ ⊔ b₂) P := by
    refine (Indep.sup_left ha.symm ?_ ha₂ hb₂ ha₁).symm
    exact indep_of_indep_of_le hab.symm le_sup_right (sup_le le_sup_right le_sup_left)
  have h2 : Indep b₁ (a₁ ⊔ (a₂ ⊔ b₂)) P := by
    have heq : a₁ ⊔ (a₂ ⊔ b₂) = b₂ ⊔ (a₁ ⊔ a₂) := by ac_rfl
    rw [heq]
    refine (Indep.sup_left hb.symm ?_ hb₂ (sup_le ha₁ ha₂) hb₁).symm
    exact indep_of_indep_of_le hab le_rfl (sup_le le_sup_right le_sup_left)
  exact Indep.sup_left h1 h2 ha₁ hb₁ (sup_le ha₂ hb₂)

/-- Criterion for `iIndepFun` from finite-set $\sigma$-algebra independence. -/
theorem iIndepFun_of_finset_indep {ι Ω : Type*} {α : ι → Type*}
    [m0 : MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ι → MeasurableSpace Ω} {f : ∀ i, Ω → α i}
    (hf : ∀ i, Measurable[m i] (f i))
    (hind : ∀ (F : Finset ι) (i : ι), i ∉ F → Indep (m i) (⨆ j ∈ F, m j) P) :
    iIndepFun f P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  induction S using Finset.induction with
  | empty => simp
  | @insert i₀ F hi₀ ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hi₀,
      ← ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))]
    have hm1 : MeasurableSet[m i₀] (f i₀ ⁻¹' A i₀) :=
      (hA i₀ (Finset.mem_insert_self i₀ F)).preimage (hf i₀)
    have hm2 : MeasurableSet[⨆ j ∈ F, m j] (⋂ j ∈ F, f j ⁻¹' A j) := by
      refine @Finset.measurableSet_biInter Ω ι (⨆ j ∈ F, m j) _ F fun j hj ↦ ?_
      exact le_iSup₂ (f := fun j (_ : j ∈ F) ↦ m j) j hj _
        ((hA j (Finset.mem_insert_of_mem hj)).preimage (hf j))
    exact (Indep_iff _ _ P).mp (hind F i₀ hi₀) _ _ hm1 hm2

private lemma set_bool_cases (D : Set Bool) :
    D = ∅ ∨ D = {true} ∨ D = {false} ∨ D = Set.univ := by
  classical
  by_cases ht : true ∈ D <;> by_cases hf : false ∈ D
  · exact .inr (.inr (.inr (by ext b; cases b <;> simp [ht, hf])))
  · exact .inr (.inl (by ext b; cases b <;> simp [ht, hf]))
  · exact .inr (.inr (.inl (by ext b; cases b <;> simp [ht, hf])))
  · exact .inl (by ext b; cases b <;> simp [ht, hf])

private lemma bernoulliMeasure_eq_of_probs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Bool} (hX : Measurable X)
    (r : unitInterval) (htrue : P {ω | X ω = true} = ENNReal.ofReal (r : ℝ))
    (C : Set Bool) :
    P (X ⁻¹' C) = bernoulliMeasure true false r C := by
  have h1 : ENNReal.ofReal (r : ℝ) + ENNReal.ofReal (1 - (r : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add r.2.1 (sub_nonneg.mpr r.2.2), add_sub_cancel, ENNReal.ofReal_one]
  have hfalse : P {ω | X ω = false} = ENNReal.ofReal (1 - (r : ℝ)) := by
    have huniv : ({ω | X ω = true} ∪ {ω | X ω = false}) = Set.univ := by
      ext ω; cases X ω <;> simp
    have hdisj : Disjoint {ω | X ω = true} {ω | X ω = false} :=
      Set.disjoint_left.mpr fun _ h1' h2' ↦ Bool.false_ne_true (h2'.symm.trans h1')
    have hsum : P {ω | X ω = true} + P {ω | X ω = false} = 1 := by
      rw [← measure_union hdisj ((measurableSet_singleton false).preimage hX), huniv, measure_univ]
    rw [htrue] at hsum
    have hsum' : P {ω | X ω = false} + ENNReal.ofReal (r : ℝ) =
        ENNReal.ofReal (1 - (r : ℝ)) + ENNReal.ofReal (r : ℝ) := by
      rw [add_comm, hsum, ← h1, add_comm]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum'
  rcases set_bool_cases C with rfl | rfl | rfl | rfl
  · simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem r MeasurableSet.of_discrete
      (Set.mem_singleton true) (by simp)]
    rw [show (unitInterval.toNNReal r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) by
      rw [ENNReal.ofReal_eq_coe_nnreal r.2.1]; rfl]
    exact htrue
  · rw [bernoulliMeasure_apply_of_notMem_of_mem r MeasurableSet.of_discrete (by simp)
      (Set.mem_singleton false)]
    rw [show (unitInterval.toNNReal (σ r) : ℝ≥0∞) = ENNReal.ofReal (1 - (r : ℝ)) by
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr r.2.2)]; rfl]
    exact hfalse
  · rw [Set.preimage_univ, measure_univ, measure_univ]

private lemma map_eq_bernoulliProdMeasure_of_iIndepFun {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ : E → Ω → Bool}
    (hΦ : ∀ e : E, Measurable (Φ e)) (hind : iIndepFun Φ P) (r : E → unitInterval)
    (htrue : ∀ e : E, P {ω | Φ e ω = true} = ENNReal.ofReal (r e : ℝ)) :
    P.map (fun ω e ↦ Φ e ω) = bernoulliProdMeasure r := by
  let ν : E → Measure Bool := fun e ↦ bernoulliMeasure true false (r e)
  have hΦ_pi : Measurable (fun ω e ↦ Φ e ω) := measurable_pi_iff.mpr hΦ
  rw [bernoulliProdMeasure_def]
  refine Measure.eq_infinitePi ν fun F C _ ↦ ?_
  rw [Measure.map_apply hΦ_pi
    (MeasurableSet.pi F.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)]
  have hpre : (fun ω e ↦ Φ e ω) ⁻¹' Set.pi (F : Set E) C = ⋂ e ∈ F, Φ e ⁻¹' C e := by
    ext ω; simp
  rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind F
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.prod_congr rfl fun e _ ↦ bernoulliMeasure_eq_of_probs (hΦ e) (r e) (htrue e) (C e)

/-- Joint `bernoulliProdMeasure` law of a Boolean field `χ : V × Bool → Ω → Bool` whose vertex
pairs `(χ (v, false), χ (v, true))` are mutually independent across `v : V` and each have product
$\mathrm{Ber}(q_v) \otimes \mathrm{Ber}(q_v)$ law. -/
theorem map_eq_bernoulliProdMeasure_of_pair {V Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {χ : V × Bool → Ω → Bool} (hχ : ∀ e : V × Bool, Measurable (χ e))
    (hind_pair : iIndepFun (fun v ω ↦ (χ (v, false) ω, χ (v, true) ω)) P)
    (q : V → unitInterval)
    (hpair_law : ∀ (v : V) (b₀ b₁ : Bool),
      P {ω | χ (v, false) ω = b₀ ∧ χ (v, true) ω = b₁} =
        (if b₀ then ENNReal.ofReal (q v : ℝ) else ENNReal.ofReal (1 - (q v : ℝ))) *
          (if b₁ then ENNReal.ofReal (q v : ℝ) else ENNReal.ofReal (1 - (q v : ℝ)))) :
    P.map (fun ω e ↦ χ e ω) = bernoulliProdMeasure (fun e : V × Bool ↦ q e.1) := by
  classical
  have hsum1 : ∀ v : V, ENNReal.ofReal (q v : ℝ) + ENNReal.ofReal (1 - (q v : ℝ)) = 1 := fun v ↦ by
    rw [← ENNReal.ofReal_add (q v).2.1 (sub_nonneg.mpr (q v).2.2), add_sub_cancel,
      ENNReal.ofReal_one]
  have h1b : ∀ (e : V × Bool) (b : Bool), P (χ e ⁻¹' {b}) =
      if b then ENNReal.ofReal (q e.1 : ℝ) else ENNReal.ofReal (1 - (q e.1 : ℝ)) := by
    rintro ⟨v, d⟩ b
    cases d
    · have hun : χ (v, false) ⁻¹' {b} =
          {ω | χ (v, false) ω = b ∧ χ (v, true) ω = true} ∪
            {ω | χ (v, false) ω = b ∧ χ (v, true) ω = false} := by
        ext ω; cases h : χ (v, true) ω <;> simp [h]
      have hdisj : Disjoint {ω | χ (v, false) ω = b ∧ χ (v, true) ω = true}
          {ω | χ (v, false) ω = b ∧ χ (v, true) ω = false} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h2.2.symm.trans h1.2)
      rw [hun, measure_union hdisj (((measurableSet_singleton b).preimage (hχ _)).inter
        ((measurableSet_singleton false).preimage (hχ _))),
        hpair_law v b true, hpair_law v b false]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ← mul_add, hsum1 v, mul_one]
    · have hun : χ (v, true) ⁻¹' {b} =
          {ω | χ (v, false) ω = true ∧ χ (v, true) ω = b} ∪
            {ω | χ (v, false) ω = false ∧ χ (v, true) ω = b} := by
        ext ω; cases h : χ (v, false) ω <;> simp [h]
      have hdisj : Disjoint {ω | χ (v, false) ω = true ∧ χ (v, true) ω = b}
          {ω | χ (v, false) ω = false ∧ χ (v, true) ω = b} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h2.1.symm.trans h1.1)
      rw [hun, measure_union hdisj (((measurableSet_singleton false).preimage (hχ _)).inter
        ((measurableSet_singleton b).preimage (hχ _))),
        hpair_law v true b, hpair_law v false b]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ← add_mul, hsum1 v, one_mul]
  have hpair_indep : ∀ v : V, IndepFun (χ (v, false)) (χ (v, true)) P := by
    intro v
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro C₀ C₁ _ _
    rcases set_bool_cases C₀ with rfl | rfl | rfl | rfl
    · rw [Set.preimage_empty, Set.empty_inter, measure_empty, zero_mul]
    · rcases set_bool_cases C₁ with rfl | rfl | rfl | rfl
      · rw [Set.preimage_empty, Set.inter_empty, measure_empty, mul_zero]
      · rw [h1b _ true, h1b _ true]; exact hpair_law v true true
      · rw [h1b _ true, h1b _ false]; exact hpair_law v true false
      · rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one]
    · rcases set_bool_cases C₁ with rfl | rfl | rfl | rfl
      · rw [Set.preimage_empty, Set.inter_empty, measure_empty, mul_zero]
      · rw [h1b _ false, h1b _ true]; exact hpair_law v false true
      · rw [h1b _ false, h1b _ false]; exact hpair_law v false false
      · rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one]
    · rw [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul]
  have hind_χ : iIndepFun χ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro F C _
    let VF : Finset V := F.image Prod.fst
    let C' : V × Bool → Set Bool := fun e ↦ if e ∈ F then C e else Set.univ
    have hpre : (⋂ e ∈ F, χ e ⁻¹' C e) =
        ⋂ v ∈ VF, (fun ω ↦ (χ (v, false) ω, χ (v, true) ω)) ⁻¹'
          (C' (v, false) ×ˢ C' (v, true)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, VF, Finset.mem_image]
      refine ⟨fun h v ⟨_, _, _⟩ ↦ ⟨?_, ?_⟩, fun h e heF ↦ ?_⟩
      · dsimp [C']; split_ifs with hm <;> [exact h _ hm; trivial]
      · dsimp [C']; split_ifs with hm <;> [exact h _ hm; trivial]
      · have hp := h e.1 ⟨e, heF, rfl⟩
        rcases e with ⟨v, d⟩
        cases d <;> [simpa [C', heF] using hp.1; simpa [C', heF] using hp.2]
    rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_pair VF
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hstep : ∀ v : V,
        P ((fun ω ↦ (χ (v, false) ω, χ (v, true) ω)) ⁻¹' (C' (v, false) ×ˢ C' (v, true))) =
          P (χ (v, false) ⁻¹' C' (v, false)) * P (χ (v, true) ⁻¹' C' (v, true)) := fun v ↦
      (indepFun_iff_measure_inter_preimage_eq_mul.mp (hpair_indep v)) _ _
        MeasurableSet.of_discrete MeasurableSet.of_discrete
    simp_rw [hstep]
    have hprod_full : ∏ e ∈ VF ×ˢ (Finset.univ : Finset Bool), P (χ e ⁻¹' C' e) =
        ∏ v ∈ VF, (P (χ (v, false) ⁻¹' C' (v, false)) * P (χ (v, true) ⁻¹' C' (v, true))) := by
      rw [Finset.prod_product]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      change ∏ d : Bool, P (χ (v, d) ⁻¹' C' (v, d)) = _
      rw [Fintype.prod_bool, mul_comm]
    rw [← hprod_full]
    have hsub : F ⊆ VF ×ˢ (Finset.univ : Finset Bool) := fun e he ↦
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, Finset.mem_univ _⟩
    rw [← Finset.prod_subset hsub
      (fun e _ henot ↦ by simp only [C', henot, ↓reduceIte, Set.preimage_univ, measure_univ])]
    exact Finset.prod_congr rfl fun e he ↦ by simp only [C', he, ↓reduceIte]
  exact map_eq_bernoulliProdMeasure_of_iIndepFun hχ hind_χ (fun e ↦ q e.1) fun e ↦ h1b e true

/-- Coordinatewise conjunction `Φ₁ ω e && Φ₂ ω e` of two independent `bernoulliProdMeasure` fields
with parameters `q₁` and `q₂` has law `bernoulliProdMeasure (fun e ↦ q₁ e * q₂ e)`. -/
theorem map_and_eq_bernoulliProdMeasure_of_indep {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₁ Φ₂ : Ω → E → Bool} (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂)
    {q₁ q₂ : E → unitInterval}
    (hmap₁ : P.map Φ₁ = bernoulliProdMeasure q₁)
    (hmap₂ : P.map Φ₂ = bernoulliProdMeasure q₂)
    (hind : Indep (MeasurableSpace.comap Φ₁ inferInstance)
      (MeasurableSpace.comap Φ₂ inferInstance) P) :
    P.map (fun ω e ↦ Φ₁ ω e && Φ₂ ω e) = bernoulliProdMeasure (fun e ↦ q₁ e * q₂ e) := by
  classical
  let c₁ : E → Ω → Bool := fun e ω ↦ Φ₁ ω e
  let c₂ : E → Ω → Bool := fun e ω ↦ Φ₂ ω e
  have hc₁_m : ∀ e, Measurable (c₁ e) := fun e ↦ (measurable_pi_apply e).comp hΦ₁
  have hc₂_m : ∀ e, Measurable (c₂ e) := fun e ↦ (measurable_pi_apply e).comp hΦ₂
  have hi₁ : iIndepFun c₁ P :=
    iIndepFun_comp_of_map_eq hΦ₁ hmap₁ (fun e ↦ measurable_pi_apply e)
      (iIndepFun_eval_bernoulliProdMeasure q₁)
  have hi₂ : iIndepFun c₂ P :=
    iIndepFun_comp_of_map_eq hΦ₂ hmap₂ (fun e ↦ measurable_pi_apply e)
      (iIndepFun_eval_bernoulliProdMeasure q₂)
  let mPair : E → MeasurableSpace Ω := fun e ↦
    TauCeti.Probability.blockSigma c₁ {e} ⊔ TauCeti.Probability.blockSigma c₂ {e}
  have hand_m : ∀ e, Measurable[mPair e] (fun ω ↦ c₁ e ω && c₂ e ω) := fun e ↦ by
    have hm1 : Measurable[mPair e] (c₁ e) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := c₁) (Set.mem_singleton e)).mono
        le_sup_left le_rfl
    have hm2 : Measurable[mPair e] (c₂ e) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := c₂) (Set.mem_singleton e)).mono
        le_sup_right le_rfl
    exact measurable_comp_sub (g := fun p : Bool × Bool ↦ p.1 && p.2)
      (measurable_of_countable _) (measurable_prodMk_sub hm1 hm2)
  have hind_and : iIndepFun (fun e ω ↦ c₁ e ω && c₂ e ω) P := by
    refine iIndepFun_of_finset_indep hand_m fun F e heF ↦ ?_
    have hdisj : Disjoint ({e} : Set E) (F : Set E) := by simp [heF]
    have ha := TauCeti.Probability.indep_blockSigma_of_disjoint hi₁ hc₁_m hdisj
    have hb := TauCeti.Probability.indep_blockSigma_of_disjoint hi₂ hc₂_m hdisj
    have hab : Indep
        (TauCeti.Probability.blockSigma c₁ {e} ⊔ TauCeti.Probability.blockSigma c₁ (F : Set E))
        (TauCeti.Probability.blockSigma c₂ {e} ⊔ TauCeti.Probability.blockSigma c₂ (F : Set E))
        P := by
      refine indep_of_indep_of_le hind (sup_le ?_ ?_) (sup_le ?_ ?_) <;>
        (rw [TauCeti.Probability.blockSigma_le_iff]; intro u _ s hs
         exact ⟨(fun x : E → Bool ↦ x u) ⁻¹' s, hs.preimage (measurable_pi_apply u), rfl⟩)
    have hsup := indep_sup_sup_of_indep
      (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hc₁_m u)
      (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hc₁_m u)
      (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hc₂_m u)
      (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hc₂_m u) ha hb hab
    refine indep_of_indep_of_le hsup le_rfl (iSup₂_le fun u hu ↦ sup_le_sup ?_ ?_) <;>
      exact TauCeti.Probability.blockSigma_mono (Set.singleton_subset_iff.mpr hu)
  have htrue : ∀ e : E, P {ω | (c₁ e ω && c₂ e ω) = true} =
      ENNReal.ofReal ((q₁ e * q₂ e : unitInterval) : ℝ) := by
    intro e
    have hev : {ω | (c₁ e ω && c₂ e ω) = true} =
        Φ₁ ⁻¹' {x | x e = true} ∩ Φ₂ ⁻¹' {x | x e = true} := by
      ext ω; simp [c₁, c₂, Bool.and_eq_true]
    have hm_true : MeasurableSet {x : E → Bool | x e = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply e)
    rw [hev, (Indep_iff _ _ P).mp hind _ _ ⟨_, hm_true, rfl⟩ ⟨_, hm_true, rfl⟩,
      ← Measure.map_apply hΦ₁ hm_true, ← Measure.map_apply hΦ₂ hm_true,
      hmap₁, hmap₂, bernoulliProdMeasure_eval_true, bernoulliProdMeasure_eval_true]
    have h1 : (unitInterval.toNNReal (q₁ e) : ℝ≥0∞) = ENNReal.ofReal (q₁ e : ℝ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (q₁ e).2.1]; rfl
    have h2 : (unitInterval.toNNReal (q₂ e) : ℝ≥0∞) = ENNReal.ofReal (q₂ e : ℝ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (q₂ e).2.1]; rfl
    rw [h1, h2, ← ENNReal.ofReal_mul (q₁ e).2.1]; rfl
  exact map_eq_bernoulliProdMeasure_of_iIndepFun
    (fun e ↦ (measurable_of_countable fun p : Bool × Bool ↦ p.1 && p.2).comp
      ((hc₁_m e).prodMk (hc₂_m e))) hind_and (fun e ↦ q₁ e * q₂ e) htrue

end ProbabilityHelpers

end Papers.arxiv_2610_18312

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.Birthday.Approx
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_01624.ConfigurationModel
public import Papers.arxiv_2609_01624.Density
public import TauCeti.Probability.UniformSampling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Rényi Hypergraph Models and Asymptotic Vanishing of Degenerate Edges

Formalization of the two Erdős–Rényi random totally ordered hypergraph ensembles
$H(N, p_2, \ldots, p_N)$ (independent Bernoulli inclusion per ordered distinct-vertex `k`-tuple)
and $H(N, L_2, \ldots, L_N)$ (fixed edge counts per tier, with and without replacement), together
with exact repeated-vertex product formulas, birthday-Poisson duplicate-edge approximations, and
the asymptotic vanishing of expected degenerate edges and any-degenerate-edge probabilities in
both Erdős–Rényi hypergraphs and their column-shuffled configuration models as $n \to \infty$.

## Main declarations

- `Papers.arxiv_2609_01624.ERTierIndicatorSpace`,
  `Papers.arxiv_2609_01624.erHypergraphOfTierIndicator`,
  `Papers.arxiv_2609_01624.erBernoulliMeasure`,
  `Papers.arxiv_2609_01624.erBernoulliMeasure_mem_kEdges_toReal`,
  `Papers.arxiv_2609_01624.expected_card_kEdges_erBernoulliMeasure`: independent Bernoulli
  Erdős–Rényi model $H(N, p_2, \ldots, p_N)$, marginal edge probabilities `p k`, and expected
  tier edge counts `p k * P^k(N)`.
- `Papers.arxiv_2609_01624.erFixedCountEdgeSpace`,
  `Papers.arxiv_2609_01624.DistinctKTuple`,
  `Papers.arxiv_2609_01624.erFixedCountDistinctSpace`,
  `Papers.arxiv_2609_01624.erFixedCountEdgeMeasure`,
  `Papers.arxiv_2609_01624.erFixedCountDistinctMeasure`: fixed-edge-count Erdős–Rényi ensembles.
- `Papers.arxiv_2609_01624.repeatVertexProb_eq`,
  `Papers.arxiv_2609_01624.repeatVertexProb_eq_one_sub_prod`,
  `Papers.arxiv_2609_01624.mul_repeatVertexProb_tendsto_choose_two`,
  `Papers.arxiv_2609_01624.duplicateEdgeProb_sub_poisson_le`,
  `Papers.arxiv_2609_01624.birthdayApprox_tendsto_zero`: intermediate repeated-vertex and
  birthday-Poisson collision asymptotics.
- `Papers.arxiv_2609_01624.expectedDegenerateEdges_le`,
  `Papers.arxiv_2609_01624.probAnyDegenerateEdge_le`,
  `Papers.arxiv_2609_01624.erDegenerateEdges_tendsto_zero`,
  `Papers.arxiv_2609_01624.cmErDegenerateEdges_tendsto_zero`,
  `Papers.arxiv_2609_01624.cmErDistinctDegenerateEdges_tendsto_zero`: vanishing of degenerate
  edges in fixed-count Erdős–Rényi hypergraphs and their configuration models.

## Source correspondence

- `arXiv:2609.01624v2`, Section 4.2 (`to_richclub.tex`, Erdős–Rényi TO-hypergraph models
  $H(N, p_2, \ldots, p_N)$ and $H(N, L_2, \ldots, L_N)$).
- `arXiv:2609.01624v2`, Section 4.4 (`degenerates.tex`).
-/

public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Erdős–Rényi TO-hypergraph models -/

section ErdosRenyi

private lemma list_ofFn_embedding_inj {n k : ℕ} :
    Function.Injective (fun f : Fin k ↪ Fin n ↦ List.ofFn f) := by
  intro f g h; ext i
  exact Fin.ext_iff.mp (by simpa using congrArg (fun l : List (Fin n) ↦ l[i.1]?) h)

/-- Per-tier multiset of ordered `k`-edges selected by `sel`. -/
noncomputable def erTierEdges (n : ℕ) (sel : (k : ℕ) → (Fin k ↪ Fin n) → Bool) (k : ℕ) :
    Multiset (List (Fin n)) := by
  classical
  exact (Finset.univ.filter fun f : Fin k ↪ Fin n ↦ sel k f = true).val.map
    fun f : Fin k ↪ Fin n ↦ List.ofFn f

private lemma mem_erTierEdges {n : ℕ} {sel : (k : ℕ) → (Fin k ↪ Fin n) → Bool}
    {k : ℕ} {e : List (Fin n)} :
    e ∈ erTierEdges n sel k ↔ ∃ f : Fin k ↪ Fin n, sel k f = true ∧ List.ofFn f = e := by
  classical
  change e ∈ (Finset.univ.filter fun f : Fin k ↪ Fin n ↦ sel k f = true).val.map
    (fun f : Fin k ↪ Fin n ↦ List.ofFn f) ↔ _; simp

/-- The Erdős–Rényi TO-hypergraph on `n` vertices determined by `sel`. -/
noncomputable def erHypergraphOfIndicator (n : ℕ)
    (sel : (k : ℕ) → (Fin k ↪ Fin n) → Bool) : TOHypergraph (Fin n) where
  verts := Finset.univ
  edges := (Finset.Icc 2 n).val.bind (erTierEdges n sel)
  nodup _ he := by
    rcases Multiset.mem_bind.mp he with ⟨k, _, hk⟩
    rcases mem_erTierEdges.mp hk with ⟨f, _, rfl⟩; exact List.nodup_ofFn.mpr f.injective
  two_le_length _ he := by
    rcases Multiset.mem_bind.mp he with ⟨k, hkIcc, hk⟩
    rcases mem_erTierEdges.mp hk with ⟨f, _, rfl⟩
    simpa using (Finset.mem_Icc.mp (Finset.mem_val.mp hkIcc)).1
  subset_verts _ _ v _ := Finset.mem_univ v

/-- Every TO-hypergraph constructed from an indicator over distinct vertex tuples is simple. -/
theorem isSimple_erHypergraphOfIndicator (n : ℕ) (sel : (k : ℕ) → (Fin k ↪ Fin n) → Bool) :
    (erHypergraphOfIndicator n sel).IsSimple := by
  classical
  rw [TOHypergraph.isSimple_def]
  change ((Finset.Icc 2 n).val.bind (erTierEdges n sel)).Nodup
  rw [Multiset.nodup_bind]
  refine ⟨fun k _ ↦ Multiset.Nodup.map list_ofFn_embedding_inj (Finset.nodup _),
    Multiset.Nodup.pairwise (fun k₁ _ k₂ _ hne ↦ ?_) (Finset.nodup _)⟩
  dsimp only [Function.onFun]; rw [Multiset.disjoint_left]; intro e he₁ he₂
  rcases mem_erTierEdges.mp he₁ with ⟨f₁, _, rfl⟩
  rcases mem_erTierEdges.mp he₂ with ⟨f₂, _, h⟩
  exact hne (by simpa using (congrArg List.length h).symm)

/-! #### Independent Bernoulli Erdős–Rényi model $H(N, p_2, \ldots, p_N)$ -/

/-- Finite indicator sample space for the Erdős–Rényi TO-hypergraph model
$H(N, p_2, \ldots, p_N)$, recording whether each ordered `k`-tuple of distinct vertices in
`Fin N` (`2 ≤ k ≤ N`) is included. -/
abbrev ERTierIndicatorSpace (N : ℕ) : Type :=
  (k : Finset.Icc 2 N) → (Fin k.1 ↪ Fin N) → Bool

/-- The Erdős–Rényi TO-hypergraph on `Fin N` determined by tier indicator `sel`. -/
noncomputable def erHypergraphOfTierIndicator (N : ℕ) (sel : ERTierIndicatorSpace N) :
    TOHypergraph (Fin N) :=
  erHypergraphOfIndicator N fun k f ↦
    if hk : k ∈ Finset.Icc 2 N then sel ⟨k, hk⟩ f else false

/-- Every sample `erHypergraphOfTierIndicator N sel` is a simple TO-hypergraph. -/
theorem isSimple_erHypergraphOfTierIndicator (N : ℕ) (sel : ERTierIndicatorSpace N) :
    (erHypergraphOfTierIndicator N sel).IsSimple :=
  isSimple_erHypergraphOfIndicator N _

private lemma kEdges_erHypergraphOfTierIndicator_eq {N k : ℕ} (hk : k ∈ Finset.Icc 2 N)
    (sel : ERTierIndicatorSpace N) :
    (erHypergraphOfTierIndicator N sel).kEdges k =
      (Finset.univ.filter fun f : Fin k ↪ Fin N ↦ sel ⟨k, hk⟩ f = true).val.map
        (fun f : Fin k ↪ Fin N ↦ List.ofFn f) := by
  classical
  have hs1 := ((TOHypergraph.isSimple_def _).mp
    (isSimple_erHypergraphOfTierIndicator N sel)).filter (fun e : List (Fin N) ↦ e.length = k)
  have hs2 : ((Finset.univ.filter fun f : Fin k ↪ Fin N ↦ sel ⟨k, hk⟩ f = true).val.map
      (fun f : Fin k ↪ Fin N ↦ List.ofFn f)).Nodup :=
    Multiset.Nodup.map list_ofFn_embedding_inj (Finset.nodup _)
  rw [TOHypergraph.kEdges_def, Multiset.Nodup.ext hs1 hs2]
  intro e; rw [Multiset.mem_filter]
  change (e ∈ (Finset.Icc 2 N).val.bind (erTierEdges N fun m g ↦
      if hm : m ∈ Finset.Icc 2 N then sel ⟨m, hm⟩ g else false) ∧ e.length = k) ↔ _
  rw [Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨⟨m, _, hm⟩, hlen⟩
    rcases mem_erTierEdges.mp hm with ⟨g, hsel, rfl⟩
    have hmk : m = k := by simpa using hlen
    subst hmk; rw [dite_eq_left hk] at hsel
    exact ⟨g, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsel⟩), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hsel : sel ⟨k, hk⟩ f = true := (Finset.mem_filter.mp (Finset.mem_val.mp hf)).2
    refine ⟨⟨k, Finset.mem_val.mpr hk, mem_erTierEdges.mpr ⟨f, ?_, rfl⟩⟩, by simp⟩
    rw [dite_eq_left hk]; exact hsel

/-- For `k ∈ [2, N]` and `f : Fin k ↪ Fin N`, `List.ofFn f` belongs to the `k`-tier of
`erHypergraphOfTierIndicator N sel` if and only if `sel ⟨k, hk⟩ f = true`. -/
theorem ofFn_mem_kEdges_erHypergraphOfTierIndicator_iff {N k : ℕ} (hk : k ∈ Finset.Icc 2 N)
    (sel : ERTierIndicatorSpace N) (f : Fin k ↪ Fin N) :
    List.ofFn f ∈ (erHypergraphOfTierIndicator N sel).kEdges k ↔ sel ⟨k, hk⟩ f = true := by
  rw [kEdges_erHypergraphOfTierIndicator_eq hk sel, Multiset.mem_map]
  constructor
  · rintro ⟨g, hg, hfg⟩
    rcases list_ofFn_embedding_inj hfg
    exact (Finset.mem_filter.mp (Finset.mem_val.mp hg)).2
  · intro hsel
    exact ⟨f, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsel⟩), rfl⟩

/-- Bernoulli measure on `Bool` assigning probability `q` to `true` and `1 - q` to `false`. -/
noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

/-- For `q ∈ [0, 1]`, `bernoulliBoolMeasure q` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- Mass assigned to `{true}` by `bernoulliBoolMeasure q`. -/
@[simp] lemma bernoulliBoolMeasure_singleton_true (q : ℝ) :
    bernoulliBoolMeasure q {true} = ENNReal.ofReal q := by
  simp [bernoulliBoolMeasure]

/-- Product Bernoulli measure on tier-`k` edge indicators `(Fin k ↪ Fin N) → Bool`. -/
noncomputable def erBernoulliTierMeasure (N k : ℕ) (q : ℝ) :
    Measure ((Fin k ↪ Fin N) → Bool) :=
  Measure.pi fun _ : Fin k ↪ Fin N ↦ bernoulliBoolMeasure q

/-- Product Bernoulli probability measure on `ERTierIndicatorSpace N` for the Erdős–Rényi
hypergraph model $H(N, p_2, \ldots, p_N)$. -/
noncomputable def erBernoulliMeasure (N : ℕ) (p : ℕ → ℝ) :
    Measure (ERTierIndicatorSpace N) :=
  Measure.pi fun k : Finset.Icc 2 N ↦ erBernoulliTierMeasure N k.1 (p k.1)

/-- When `p k ∈ [0, 1]` for every `k ∈ [2, N]`, `erBernoulliMeasure N p` is a probability measure.
-/
theorem isProbabilityMeasure_erBernoulliMeasure (N : ℕ) (p : ℕ → ℝ)
    (hp : ∀ k ∈ Finset.Icc 2 N, 0 ≤ p k ∧ p k ≤ 1) :
    IsProbabilityMeasure (erBernoulliMeasure N p) := by
  have htier : ∀ k : Finset.Icc 2 N,
      IsProbabilityMeasure (erBernoulliTierMeasure N k.1 (p k.1)) := fun k ↦ by
    have : IsProbabilityMeasure (bernoulliBoolMeasure (p k.1)) :=
      isProbabilityMeasure_bernoulliBoolMeasure (hp k.1 k.2).1 (hp k.1 k.2).2
    rw [erBernoulliTierMeasure]; infer_instance
  rw [erBernoulliMeasure]; infer_instance

/-- Under `erBernoulliMeasure N p` (`0 ≤ p m ≤ 1`), each ordered `k`-tuple `f : Fin k ↪ Fin N`
(`2 ≤ k ≤ N`) belongs to `(erHypergraphOfTierIndicator N sel).kEdges k` with probability `p k`. -/
theorem erBernoulliMeasure_mem_kEdges_toReal {N k : ℕ} (hk : k ∈ Finset.Icc 2 N) (p : ℕ → ℝ)
    (hp : ∀ m ∈ Finset.Icc 2 N, 0 ≤ p m ∧ p m ≤ 1) (f : Fin k ↪ Fin N) :
    ((erBernoulliMeasure N p)
      {sel | List.ofFn f ∈ (erHypergraphOfTierIndicator N sel).kEdges k}).toReal = p k := by
  have htier : ∀ m : Finset.Icc 2 N,
      IsProbabilityMeasure (erBernoulliTierMeasure N m.1 (p m.1)) := fun m ↦ by
    have : IsProbabilityMeasure (bernoulliBoolMeasure (p m.1)) :=
      isProbabilityMeasure_bernoulliBoolMeasure (hp m.1 m.2).1 (hp m.1 m.2).2
    rw [erBernoulliTierMeasure]; infer_instance
  have hbool : IsProbabilityMeasure (bernoulliBoolMeasure (p k)) :=
    isProbabilityMeasure_bernoulliBoolMeasure (hp k hk).1 (hp k hk).2
  have mp1 : MeasurePreserving (Function.eval (⟨k, hk⟩ : Finset.Icc 2 N))
      (erBernoulliMeasure N p) (erBernoulliTierMeasure N k (p k)) :=
    measurePreserving_eval (fun m : Finset.Icc 2 N ↦ erBernoulliTierMeasure N m.1 (p m.1)) ⟨k, hk⟩
  have mp2 : MeasurePreserving (Function.eval f)
      (erBernoulliTierMeasure N k (p k)) (bernoulliBoolMeasure (p k)) :=
    measurePreserving_eval (fun _ : Fin k ↪ Fin N ↦ bernoulliBoolMeasure (p k)) f
  have hset : {sel : ERTierIndicatorSpace N |
      List.ofFn f ∈ (erHypergraphOfTierIndicator N sel).kEdges k} =
      ((Function.eval f) ∘ (Function.eval (⟨k, hk⟩ : Finset.Icc 2 N))) ⁻¹' ({true} : Set Bool) := by
    ext sel; simp [ofFn_mem_kEdges_erHypergraphOfTierIndicator_iff hk]
  rw [hset, (mp2.comp mp1).measure_preimage (MeasurableSet.singleton true).nullMeasurableSet,
    bernoulliBoolMeasure_singleton_true, ENNReal.toReal_ofReal (hp k hk).1]

private lemma integral_fintype_sum {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → Ω → ℝ) : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  have : Fintype Ω := Fintype.ofFinite Ω
  rw [integral_fintype Integrable.of_finite]
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_fintype Integrable.of_finite).symm

/-- Under `erBernoulliMeasure N p` (`0 ≤ p m ≤ 1`), the expected number of `k`-edges (`2 ≤ k ≤ N`)
in $H(N, p_2, \ldots, p_N)$ equals `p k * P^k(N)` (`p k * (maxKEdgesCard N k : ℝ)`). -/
theorem expected_card_kEdges_erBernoulliMeasure {N k : ℕ} (hk : k ∈ Finset.Icc 2 N) (p : ℕ → ℝ)
    (hp : ∀ m ∈ Finset.Icc 2 N, 0 ≤ p m ∧ p m ≤ 1) :
    (∫ sel, (((erHypergraphOfTierIndicator N sel).kEdges k).card : ℝ)
      ∂(erBernoulliMeasure N p)) = p k * (maxKEdgesCard N k : ℝ) := by
  have : IsProbabilityMeasure (erBernoulliMeasure N p) :=
    isProbabilityMeasure_erBernoulliMeasure N p hp
  let E : (Fin k ↪ Fin N) → Set (ERTierIndicatorSpace N) :=
    fun f ↦ {sel | List.ofFn f ∈ (erHypergraphOfTierIndicator N sel).kEdges k}
  have hind : (fun sel : ERTierIndicatorSpace N ↦
      (((erHypergraphOfTierIndicator N sel).kEdges k).card : ℝ)) =
      fun sel ↦ ∑ f : Fin k ↪ Fin N, (E f).indicator (fun _ ↦ (1 : ℝ)) sel := by
    ext sel
    rw [kEdges_erHypergraphOfTierIndicator_eq hk sel, Multiset.card_map, ← Finset.card_def,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [E, Set.indicator_apply, ofFn_mem_kEdges_erHypergraphOfTierIndicator_iff hk]
  rw [hind, integral_fintype_sum]
  have hterm : ∀ f : Fin k ↪ Fin N,
      (∫ sel, (E f).indicator (fun _ ↦ (1 : ℝ)) sel ∂(erBernoulliMeasure N p)) = p k := fun f ↦
    (integral_indicator_one (Set.toFinite (E f)).measurableSet).trans
      (erBernoulliMeasure_mem_kEdges_toReal hk p hp f)
  rw [Finset.sum_congr rfl (fun f _ ↦ hterm f), Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    ← maxKEdgesCard_eq_descFactorial (Finset.mem_Icc.mp hk).2, nsmul_eq_mul, mul_comm]

/-! #### Fixed-count Erdős–Rényi models $H(N, L_2, \ldots, L_N)$ -/

/-- Sample space of `L` ordered `k`-tuples of vertices in `Fin n` (with replacement). -/
abbrev erFixedCountEdgeSpace (n L k : ℕ) : Type := Fin L → (Fin k → Fin n)

/-- Ordered `k`-tuple of distinct vertices in `Fin n`, equipped with the discrete measurable space
for uniform without-replacement hyperedge sampling. -/
@[expose] def DistinctKTuple (n k : ℕ) : Type := Fin k ↪ Fin n

/-- Equivalence between `DistinctKTuple n k` and `Fin k ↪ Fin n`. -/
def DistinctKTuple.equivEmbedding (n k : ℕ) : DistinctKTuple n k ≃ (Fin k ↪ Fin n) := Equiv.refl _

/-- `DistinctKTuple n k` is finite. -/
noncomputable instance instFintypeDistinctKTuple (n k : ℕ) : Fintype (DistinctKTuple n k) :=
  inferInstanceAs (Fintype (Fin k ↪ Fin n))

/-- Discrete measurable space on `DistinctKTuple n k`. -/
instance instMeasurableSpaceDistinctKTuple (n k : ℕ) : MeasurableSpace (DistinctKTuple n k) := ⊤

/-- Singletons in `DistinctKTuple n k` are measurable. -/
instance instMeasurableSingletonClassDistinctKTuple (n k : ℕ) :
    MeasurableSingletonClass (DistinctKTuple n k) := ⟨fun _ ↦ trivial⟩

/-- Function coercion on `DistinctKTuple n k`. -/
instance instFunLikeDistinctKTuple (n k : ℕ) : FunLike (DistinctKTuple n k) (Fin k) (Fin n) :=
  inferInstanceAs (FunLike (Fin k ↪ Fin n) (Fin k) (Fin n))

/-- Embedding coercion on `DistinctKTuple n k`. -/
instance instEmbeddingLikeDistinctKTuple (n k : ℕ) :
    EmbeddingLike (DistinctKTuple n k) (Fin k) (Fin n) :=
  inferInstanceAs (EmbeddingLike (Fin k ↪ Fin n) (Fin k) (Fin n))

/-- Sample space of `L` ordered `k`-tuples of distinct vertices in `Fin n` (without replacement). -/
abbrev erFixedCountDistinctSpace (n L k : ℕ) : Type := Fin L → DistinctKTuple n k

/-- Uniform probability measure on `erFixedCountEdgeSpace n L k`. -/
noncomputable def erFixedCountEdgeMeasure (n L k : ℕ) :
    Measure (erFixedCountEdgeSpace n L k) := uniformOn Set.univ

/-- Uniform probability measure on `erFixedCountDistinctSpace n L k`. -/
noncomputable def erFixedCountDistinctMeasure (n L k : ℕ) :
    Measure (erFixedCountDistinctSpace n L k) := uniformOn Set.univ

/-- A sample of `L` distinct-vertex `k`-tuples (`2 ≤ k`) defines a `k`-regular TO-hypergraph. -/
def toTOHypergraphOfDistinct (n L k : ℕ) (hk : 2 ≤ k)
    (x : erFixedCountDistinctSpace n L k) : TOHypergraph (Fin n) where
  verts := Finset.univ
  edges := (List.ofFn fun i ↦ List.ofFn (x i) : Multiset (List (Fin n)))
  nodup _ he := by
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp he) with ⟨i, rfl⟩
    exact List.nodup_ofFn.mpr (EmbeddingLike.injective (x i))
  two_le_length _ he := by
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp he) with ⟨i, rfl⟩; simpa using hk
  subset_verts _ _ v _ := Finset.mem_univ v

end ErdosRenyi

/-! ### Asymptotic vanishing of degenerate edges -/

section Degenerates

private lemma toReal_div_nat_le {x : ℝ≥0∞} {a b : ℕ} (hb : (b : ℝ≥0∞) ≠ 0)
    (hle : x ≤ (a : ℝ≥0∞) / (b : ℝ≥0∞)) : x.toReal ≤ (a : ℝ) / b :=
  (ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) hb) hle).trans_eq
    (by simp [ENNReal.toReal_div])

private lemma isFiniteMeasure_uniformOn_univ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] : IsFiniteMeasure (uniformOn (Set.univ : Set Ω)) := by
  by_cases hne : Nonempty Ω
  · have : IsProbabilityMeasure (uniformOn (Set.univ : Set Ω)) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    infer_instance
  · rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), uniformOn_empty_meas]; infer_instance

private lemma measurePreserving_of_equiv_uniformOn {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₁]
    [MeasurableSingletonClass Ω₂] (e : Ω₁ ≃ Ω₂) :
    MeasurePreserving e (uniformOn (Set.univ : Set Ω₁)) (uniformOn (Set.univ : Set Ω₂)) := by
  have : IsFiniteMeasure (uniformOn (Set.univ : Set Ω₁)) := isFiniteMeasure_uniformOn_univ
  have : IsFiniteMeasure (uniformOn (Set.univ : Set Ω₂)) := isFiniteMeasure_uniformOn_univ
  refine ⟨fun s _ ↦ (Set.toFinite (e ⁻¹' s)).measurableSet, ?_⟩
  ext s hs
  rw [Measure.map_apply (fun t _ ↦ (Set.toFinite (e ⁻¹' t)).measurableSet) hs,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    uniformOn_toReal, uniformOn_toReal]
  have hcard : ∀ T : Set Ω₂, Nat.card {x : Ω₁ // x ∈ (Set.univ : Set Ω₁) ∩ (e ⁻¹' T)} =
      Nat.card {y : Ω₂ // y ∈ (Set.univ : Set Ω₂) ∩ T} := fun T ↦
    Nat.card_congr ⟨fun x ↦ ⟨e x.1, ⟨trivial, x.2.2⟩⟩,
      fun y ↦ ⟨e.symm y.1, ⟨trivial, by simpa using y.2.2⟩⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩
  rw [hcard s, show Nat.card {x : Ω₁ // x ∈ (Set.univ : Set Ω₁)} =
    Nat.card {y : Ω₂ // y ∈ (Set.univ : Set Ω₂)} from by simpa using hcard Set.univ]

/-- Exact probability `1 - n.descFactorial k / n^k` that a uniformly chosen `k`-tuple
`Fin k → Fin n` contains a repeated vertex. -/
theorem repeatVertexProb_eq (n k : ℕ) [NeZero n] :
    (uniformOn (Set.univ : Set (Fin k → Fin n)) {f | ¬ Function.Injective f}).toReal =
      1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k → Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hinj : (n.descFactorial k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k =
      uniformOn (Set.univ : Set (Fin k → Fin n)) {f | Function.Injective f} := by
    rw [uniformOn_injective_apply_eq, Fintype.card_fin, Fintype.card_fin]
  rw [uniformOn_not_injective_apply_eq, Fintype.card_fin, Fintype.card_fin,
    ENNReal.toReal_sub_of_le (hinj ▸ prob_le_one) (by simp)]
  simp [ENNReal.toReal_div]

/-- Exact product formula $1 - \prod_{j=0}^{k-1} (1 - j / n)$ for the probability that a uniformly
chosen `k`-tuple `Fin k → Fin n` repeats a vertex. -/
theorem repeatVertexProb_eq_one_sub_prod (n k : ℕ) [NeZero n] :
    (uniformOn (Set.univ : Set (Fin k → Fin n)) {f | ¬ Function.Injective f}).toReal =
      1 - ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) := by
  rw [repeatVertexProb_eq,
    PaperLib.ProbabilityTheory.descFactorial_div_pow_eq_prod_one_sub k (NeZero.pos n)]

private lemma tendsto_descFactorial_div_pow_one (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (nhds 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlim : Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / (n : ℝ)) *
        ((n.descFactorial k : ℝ) / (n : ℝ) ^ k)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using h1.mul ih
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), pow_succ']
    field_simp [hne]

/-- Asymptotic expansion $n \cdot (1 - n^{\underline{k}} / n^k) \to \binom{k}{2}$ as $n \to \infty$
for the single-edge repeated-vertex probability. -/
theorem mul_repeatVertexProb_tendsto_choose_two (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k))
      atTop (nhds (k.choose 2 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) +
        (k : ℝ) * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k))
        atTop (nhds ((k + 1).choose 2 : ℝ)) := by
      have h2 : Tendsto (fun n : ℕ ↦ (k : ℝ) * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k))
          atTop (nhds (k : ℝ)) := by
        simpa using tendsto_const_nhds.mul (tendsto_descFactorial_div_pow_one k)
      have hchoose : ((k.choose 2 : ℝ) + (k : ℝ)) = ((k + 1).choose 2 : ℝ) := by
        norm_cast; rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      rw [← hchoose]; exact ih.add h2
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), pow_succ']
    field_simp [hne]; ring

/-- Union bound `(k.choose 2) / n` on the probability that a uniformly chosen `k`-tuple
`Fin k → Fin n` contains a repeated vertex. -/
theorem repeatVertexProb_le (n k : ℕ) [NeZero n] :
    (uniformOn (Set.univ : Set (Fin k → Fin n)) {f | ¬ Function.Injective f}).toReal ≤
      (k.choose 2 : ℝ) / n := by
  have hle := uniformOn_not_injective_le (ι := Fin k) (κ := Fin n)
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  exact toReal_div_nat_le (Nat.cast_ne_zero.mpr (NeZero.ne n)) hle

/-- Union bound `(L.choose 2) / n^k` on the probability that `L` independent uniform `k`-tuples
in `Fin n` produce a duplicate edge. -/
theorem duplicateEdgeProb_le (n L k : ℕ) [NeZero n] :
    (uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k))
      {x | ¬ Function.Injective x}).toReal ≤ (L.choose 2 : ℝ) / (n : ℝ) ^ k := by
  have hle := uniformOn_not_injective_le (ι := Fin L) (κ := Fin k → Fin n)
  simp only [Fintype.card_fin, Fintype.card_fun] at hle
  exact (toReal_div_nat_le (Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne n)))
    (by simpa using hle)).trans_eq (by push_cast; rfl)

/-- Quantitative birthday-Poisson error bound $L^3 / (3 n^{2k})$ between the duplicate-edge
probability in `erFixedCountEdgeSpace n L k` and $1 - \exp(-L(L-1) / (2 n^k))$. -/
theorem duplicateEdgeProb_sub_poisson_le (n L k : ℕ) [NeZero n] (hcard : 2 * (L - 1) ≤ n ^ k) :
    |(uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k))
        {x | ¬ Function.Injective x}).toReal -
      (1 - Real.exp (-((L : ℝ) * ((L : ℝ) - 1)) / (2 * (n : ℝ) ^ k)))| ≤
      (L : ℝ) ^ 3 / (3 * ((n : ℝ) ^ k) ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have h := PaperLib.ProbabilityTheory.abs_uniformOn_not_injective_toReal_sub_poisson_le
    (ι := Fin L) (κ := Fin k → Fin n)
    (by simpa [Fintype.card_fin, Fintype.card_fun] using hcard)
  simpa [Fintype.card_fin, Fintype.card_fun] using h

/-- For `1 ≤ k` and bounded `L(n) = O(1)`, both birthday-Poisson approximations
$1 - \exp(-L(n)(L(n)-1) / (2 n^k))$ and $1 - \exp(-L(n)^2 / (2 n^k))$ and the approximation error
to the exact duplicate-edge probability tend to `0` as $n \to \infty$. -/
theorem birthdayApprox_tendsto_zero (k : ℕ) (hk : 1 ≤ k) (L : ℕ → ℕ) (hL : ∃ C : ℕ, ∀ n, L n ≤ C) :
    Tendsto (fun n : ℕ ↦ 1 - Real.exp (-((L n : ℝ) * ((L n : ℝ) - 1)) / (2 * (n : ℝ) ^ k)))
        atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ 1 - Real.exp (-((L n : ℝ) ^ 2) / (2 * (n : ℝ) ^ k)))
        atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦
        |(uniformOn (Set.univ : Set (erFixedCountEdgeSpace n (L n) k))
            {x | ¬ Function.Injective x}).toReal -
          (1 - Real.exp (-((L n : ℝ) * ((L n : ℝ) - 1)) / (2 * (n : ℝ) ^ k)))|)
        atTop (nhds 0) := by
  rcases hL with ⟨C, hLC⟩
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmaj : Tendsto (fun n : ℕ ↦ (C : ℝ) ^ 2 / (2 * (n : ℝ) ^ k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop zero_lt_two hpow)
  have hexp1 : Tendsto (fun n : ℕ ↦ ((L n : ℝ) * ((L n : ℝ) - 1)) / (2 * (n : ℝ) ^ k))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · refine div_nonneg ?_ (by positivity)
      rcases Nat.eq_zero_or_pos (L n) with h0 | hpos
      · simp [h0]
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hpos))
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rcases Nat.eq_zero_or_pos (L n) with h0 | hpos
      · simp [h0]
      · have hleC : (L n : ℝ) ≤ C := Nat.cast_le.mpr (hLC n)
        have h1le : (1 : ℝ) ≤ L n := by exact_mod_cast hpos
        nlinarith
  have hexp2 : Tendsto (fun n : ℕ ↦ (L n : ℝ) ^ 2 / (2 * (n : ℝ) ^ k)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hLC n)) 2) (by positivity))
  have herr_maj : Tendsto (fun n : ℕ ↦ (C : ℝ) ^ 3 / (3 * ((n : ℝ) ^ k) ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 3)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hpow))
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.continuous_exp.tendsto (-0)).comp hexp1.neg
    simpa [neg_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · have h := (Real.continuous_exp.tendsto (-0)).comp hexp2.neg
    simpa [neg_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_maj
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (2 * C + 1)] with n hn
    have : NeZero n := ⟨by omega⟩
    have hnk : 2 * (L n - 1) ≤ n ^ k := by
      calc 2 * (L n - 1) ≤ 2 * C := by have := hLC n; omega
        _ ≤ n := by omega
        _ = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    exact (duplicateEdgeProb_sub_poisson_le n (L n) k hnk).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hLC n)) 3) (by positivity))

/-- Union bound `(L.choose 2) / n.descFactorial k` on the probability that `L` independent
uniform `k`-tuples of distinct vertices in `Fin n` produce a duplicate edge. -/
theorem duplicateDistinctEdgeProb_le (n L k : ℕ) :
    (uniformOn (Set.univ : Set (erFixedCountDistinctSpace n L k))
      {x | ¬ Function.Injective x}).toReal ≤ (L.choose 2 : ℝ) / (n.descFactorial k : ℝ) := by
  have hcard_dt : Fintype.card (DistinctKTuple n k) = n.descFactorial k := by
    rw [Fintype.card_congr (DistinctKTuple.equivEmbedding n k), Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  by_cases h0 : n.descFactorial k = 0
  · rcases le_or_gt L 1 with hL1 | hL2
    · have hs : {x : erFixedCountDistinctSpace n L k | ¬ Function.Injective x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        have : Subsingleton (Fin L) := Fin.subsingleton_iff_le_one.mpr hL1
        exact Function.injective_of_subsingleton x
      rw [hs, measure_empty, ENNReal.toReal_zero]; positivity
    · have : IsEmpty (DistinctKTuple n k) :=
        Fintype.card_eq_zero_iff.mp (hcard_dt.trans h0)
      have hempty : IsEmpty (erFixedCountDistinctSpace n L k) :=
        ⟨fun x ↦ isEmptyElim (x ⟨0, by omega⟩)⟩
      rw [Set.univ_eq_empty_iff.mpr hempty, uniformOn_empty_meas, FunLike.coe_zero,
        Pi.zero_apply, ENNReal.toReal_zero]; positivity
  · have hle := uniformOn_not_injective_le (ι := Fin L) (κ := DistinctKTuple n k)
    rw [Fintype.card_fin, hcard_dt] at hle
    exact toReal_div_nat_le (Nat.cast_ne_zero.mpr h0) hle

/-- Number of degenerate edges in an `erFixedCountEdgeSpace n L k` sample `x`. -/
def degenerateEdgeCount {n L k : ℕ} (x : erFixedCountEdgeSpace n L k) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦
    ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i).card

private lemma degenerateEdgeCount_eq_zero_of_entrywise_inj {n L k : ℕ} (hk : 1 ≤ k)
    {x : erFixedCountEdgeSpace n L k} (hinj : Function.Injective (Function.uncurry x)) :
    degenerateEdgeCount x = 0 := by
  rw [degenerateEdgeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi; rcases (Finset.mem_filter.mp hi).2 with hnot | ⟨j, hjlt, hjeq⟩
  · refine hnot fun a b hab ↦ ?_
    change Function.uncurry x (i, a) = Function.uncurry x (i, b) at hab
    exact (Prod.ext_iff.mp (hinj hab)).2
  · have h0 : ((j, ⟨0, hk⟩) : Fin L × Fin k) = (i, ⟨0, hk⟩) :=
      hinj (by simpa [Function.uncurry] using congrFun hjeq ⟨0, hk⟩)
    exact hjlt.ne (Prod.ext_iff.mp h0).1

private lemma uniformOn_coord_event_eq {n L k : ℕ} [NeZero n] (i : Fin L)
    (S : Set (Fin k → Fin n)) :
    uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k)) {x | x i ∈ S} =
      uniformOn (Set.univ : Set (Fin k → Fin n)) S := by
  let Ω₁ := erFixedCountEdgeSpace n L k
  let Ω₂ := (Fin k → Fin n) × ({j : Fin L // j ≠ i} → (Fin k → Fin n))
  let e : Ω₁ ≃ Ω₂ :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.1)
      invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun x ↦ funext fun j ↦ by
        by_cases h : j = i
        · subst h; simp
        · simp [dite_eq_right h]
      right_inv := fun ⟨f, g⟩ ↦
        Prod.ext (by simp) (funext fun x ↦ funext fun j ↦ by dsimp; rw [dite_eq_right x.2]) }
  have : IsFiniteMeasure (uniformOn (Set.univ : Set Ω₁)) := isFiniteMeasure_uniformOn_univ
  have : IsFiniteMeasure (uniformOn (Set.univ : Set (Fin k → Fin n))) :=
    isFiniteMeasure_uniformOn_univ
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    uniformOn_toReal, uniformOn_toReal]
  have hcard : ∀ T : Set (Fin k → Fin n),
      Nat.card {x : Ω₁ // x ∈ (Set.univ : Set Ω₁) ∩ {x | x i ∈ T}} =
        Nat.card ({f : Fin k → Fin n // f ∈ (Set.univ : Set (Fin k → Fin n)) ∩ T} ×
          ({j : Fin L // j ≠ i} → (Fin k → Fin n))) := fun T ↦
    Nat.card_congr ⟨fun x ↦ (⟨(e x.1).1, ⟨trivial, x.2.2⟩⟩, (e x.1).2),
      fun p ↦ ⟨e.symm (p.1.1, p.2), ⟨trivial, by simpa [e] using p.1.2.2⟩⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun ⟨⟨f, hf⟩, g⟩ ↦
        Prod.ext (Subtype.ext (by simp [e])) (funext fun x ↦ funext fun j ↦ by
          dsimp [e]; rw [dite_eq_right x.2])⟩
  have huniv1 : {x : Ω₁ // x ∈ (Set.univ : Set Ω₁)} ≃
      {x : Ω₁ // x ∈ (Set.univ : Set Ω₁) ∩ {x | x i ∈ Set.univ}} :=
    ⟨fun x ↦ ⟨x.1, ⟨trivial, trivial⟩⟩, fun x ↦ ⟨x.1, trivial⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have huniv2 : {f : Fin k → Fin n // f ∈ (Set.univ : Set (Fin k → Fin n)) ∩ Set.univ} ≃
      {x : Fin k → Fin n // x ∈ (Set.univ : Set (Fin k → Fin n))} :=
    ⟨fun x ↦ ⟨x.1, trivial⟩, fun x ↦ ⟨x.1, ⟨trivial, trivial⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [hcard S, Nat.card_congr huniv1, hcard Set.univ, Nat.card_prod, Nat.card_prod,
    Nat.card_congr huniv2]
  push_cast
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  exact @mul_div_mul_right ℝ _ _ _ _
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := {j : Fin L // j ≠ i} → (Fin k → Fin n))).ne')

private lemma measure_union_row_not_inj_le (n L k : ℕ) [NeZero n] :
    ((erFixedCountEdgeMeasure n L k)
      (⋃ i ∈ (Finset.univ : Finset (Fin L)),
        {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (x i)})).toReal ≤
      L * ((k.choose 2 : ℝ) / n) := by
  have : IsFiniteMeasure (erFixedCountEdgeMeasure n L k) := isFiniteMeasure_uniformOn_univ
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
    (measure_biUnion_finset_le (μ := erFixedCountEdgeMeasure n L k)
      Finset.univ (fun i : Fin L ↦ {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (x i)}))
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hreal
  have hterm : ∀ i : Fin L, (erFixedCountEdgeMeasure n L k
      {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (x i)}).toReal ≤
      (k.choose 2 : ℝ) / n := by
    intro i
    change (uniformOn Set.univ {x : erFixedCountEdgeSpace n L k |
      x i ∈ {f : Fin k → Fin n | ¬ Function.Injective f}}).toReal ≤ _
    rw [uniformOn_coord_event_eq i]; exact repeatVertexProb_le n k
  calc ((erFixedCountEdgeMeasure n L k)
        (⋃ i ∈ (Finset.univ : Finset (Fin L)), {x | ¬ Function.Injective (x i)})).toReal
      ≤ ∑ i : Fin L, (erFixedCountEdgeMeasure n L k
          {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (x i)}).toReal := hreal
    _ ≤ ∑ _i : Fin L, (k.choose 2 : ℝ) / n := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = L * ((k.choose 2 : ℝ) / n) := by simp

private lemma sum_row_deg_event_measure_le (n L k : ℕ) [NeZero n] :
    (∑ i : Fin L, (erFixedCountEdgeMeasure n L k
      {x | ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i}).toReal) ≤
      L * ((k.choose 2 : ℝ) / n) + (L.choose 2 : ℝ) / (n : ℝ) ^ k := by
  have : IsFiniteMeasure (erFixedCountEdgeMeasure n L k) := isFiniteMeasure_uniformOn_univ
  have hrow : ∀ i : Fin L,
      (erFixedCountEdgeMeasure n L k
        {x | ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i}).toReal ≤
        (k.choose 2 : ℝ) / n + (i.1 : ℝ) / (n : ℝ) ^ k := by
    intro i
    let A : Set (erFixedCountEdgeSpace n L k) := {x | ¬ Function.Injective (x i)}
    let B : Set (erFixedCountEdgeSpace n L k) :=
      ⋃ j ∈ Finset.univ.filter (· < i), {x | x j = x i}
    rw [show {x : erFixedCountEdgeSpace n L k |
        ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i} = A ∪ B by ext x; simp [A, B]]
    have hsumB :
        (∑ j ∈ Finset.univ.filter (· < i), erFixedCountEdgeMeasure n L k {x | x j = x i}) =
          (i.1 : ℝ≥0∞) * (1 / (n : ℝ≥0∞) ^ k) := by
      have hterm : ∀ j ∈ Finset.univ.filter (· < i),
          erFixedCountEdgeMeasure n L k {x | x j = x i} = 1 / (n : ℝ≥0∞) ^ k := by
        intro j hj; have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
        simpa [erFixedCountEdgeMeasure] using
          uniformOn_apply_eq_apply (ι := Fin L) (κ := Fin k → Fin n) j i
            (Finset.mem_filter.mp hj).2.ne
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ.filter (· < i)) = Finset.Iio i from by ext j; simp, Fin.card_Iio]
    have htot := (measure_union_le A B).trans
      (add_le_add_right ((measure_biUnion_finset_le _ _).trans_eq hsumB) _)
    have htermTop : (i.1 : ℝ≥0∞) * (1 / (n : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.mul_ne_top (by simp)
      (ENNReal.div_ne_top (by simp) (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne n))))
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htermTop⟩) htot
    rw [ENNReal.toReal_add (measure_ne_top _ _) htermTop] at hreal
    have hA : (erFixedCountEdgeMeasure n L k A).toReal ≤ (k.choose 2 : ℝ) / n := by
      change (uniformOn Set.univ {x : erFixedCountEdgeSpace n L k |
        x i ∈ {f : Fin k → Fin n | ¬ Function.Injective f}}).toReal ≤ _
      rw [uniformOn_coord_event_eq i]; exact repeatVertexProb_le n k
    have hB : ((i.1 : ℝ≥0∞) * (1 / (n : ℝ≥0∞) ^ k)).toReal = (i.1 : ℝ) / (n : ℝ) ^ k := by
      simp [div_eq_mul_inv]
    linarith
  have hreal : (∑ i : Fin L, (i.1 : ℝ)) = (L.choose 2 : ℝ) := by
    exact_mod_cast (show (∑ i : Fin L, i.1) = L.choose 2 by
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x) L, Finset.sum_range_id, Nat.choose_two_right])
  calc ∑ i : Fin L, (erFixedCountEdgeMeasure n L k
        {x | ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i}).toReal
      ≤ ∑ i : Fin L, ((k.choose 2 : ℝ) / n + (i.1 : ℝ) / (n : ℝ) ^ k) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = L * ((k.choose 2 : ℝ) / n) + (L.choose 2 : ℝ) / (n : ℝ) ^ k := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div, hreal]

/-- Expected number of degenerate edges in `L` uniform `k`-tuples on `n` vertices. -/
theorem expectedDegenerateEdges_le (n L k : ℕ) [NeZero n] :
    (∫ x, (degenerateEdgeCount x : ℝ) ∂(erFixedCountEdgeMeasure n L k)) ≤
      L * ((k.choose 2 : ℝ) / n) + (L.choose 2 : ℝ) / (n : ℝ) ^ k := by
  let μ := erFixedCountEdgeMeasure n L k
  let D : Fin L → Set (erFixedCountEdgeSpace n L k) :=
    fun i ↦ {x | ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i}
  have hind : (fun x ↦ (degenerateEdgeCount x : ℝ)) =
      fun x ↦ ∑ i : Fin L, (D i).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; rw [degenerateEdgeCount, Finset.card_filter]; simp [D, Set.indicator_apply]
  have : IsFiniteMeasure μ := isFiniteMeasure_uniformOn_univ
  rw [hind, integral_fintype_sum]
  have hcongr : (∑ i : Fin L, ∫ x, (D i).indicator (fun _ ↦ (1 : ℝ)) x ∂μ) =
      ∑ i : Fin L, (μ (D i)).toReal :=
    Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (Set.toFinite (D i)).measurableSet
  rw [hcongr]; exact sum_row_deg_event_measure_le n L k

/-- Probability of having at least one degenerate edge in `L` uniform `k`-tuples on `n` vertices. -/
theorem probAnyDegenerateEdge_le (n L k : ℕ) [NeZero n] :
    ((erFixedCountEdgeMeasure n L k) {x | 0 < degenerateEdgeCount x}).toReal ≤
      L * ((k.choose 2 : ℝ) / n) + (L.choose 2 : ℝ) / (n : ℝ) ^ k := by
  let μ := erFixedCountEdgeMeasure n L k
  have : IsFiniteMeasure μ := isFiniteMeasure_uniformOn_univ
  let D : Fin L → Set (erFixedCountEdgeSpace n L k) :=
    fun i ↦ {x | ¬ Function.Injective (x i) ∨ ∃ j : Fin L, j < i ∧ x j = x i}
  rw [show {x : erFixedCountEdgeSpace n L k | 0 < degenerateEdgeCount x} =
      ⋃ i ∈ (Finset.univ : Finset (Fin L)), D i by
    ext x; simp [degenerateEdgeCount, Finset.card_pos, Finset.Nonempty, D]]
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top _ _)
    (measure_biUnion_finset_le (μ := μ) Finset.univ D)
  rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)] at hreal
  exact hreal.trans (sum_row_deg_event_measure_le n L k)

/-- For fixed `k ≥ 1` and bounded `L(n) = O(1)`, both the expected number of degenerate edges
and the probability of having any degenerate edge in $H(n, L(n))$ tend to `0` as $n \to \infty$. -/
theorem erDegenerateEdges_tendsto_zero (k : ℕ) (hk : 1 ≤ k)
    (L : ℕ → ℕ) (hL : ∃ C : ℕ, ∀ n, L n ≤ C) :
    Tendsto (fun n ↦ ∫ x, (degenerateEdgeCount x : ℝ) ∂(erFixedCountEdgeMeasure n (L n) k))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ ((erFixedCountEdgeMeasure n (L n) k)
          {x | 0 < degenerateEdgeCount x}).toReal) atTop (nhds 0) := by
  rcases hL with ⟨C, hLC⟩
  have hbound :
      Tendsto (fun n : ℕ ↦ (C : ℝ) * ((k.choose 2 : ℝ) / n) + (C.choose 2 : ℝ) / (n : ℝ) ^ k)
        atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (C : ℝ) * ((k.choose 2 : ℝ) / n)) atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C : ℝ)
    simpa using h1.add (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hle_bound : ∀ᶠ n : ℕ in atTop,
      (L n : ℝ) * ((k.choose 2 : ℝ) / n) + ((L n).choose 2 : ℝ) / (n : ℝ) ^ k ≤
        (C : ℝ) * ((k.choose 2 : ℝ) / n) + (C.choose 2 : ℝ) / (n : ℝ) ^ k := by
    refine eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    have ht1 : (L n : ℝ) * ((k.choose 2 : ℝ) / n) ≤ (C : ℝ) * ((k.choose 2 : ℝ) / n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hLC n)) (by positivity)
    have ht2 : ((L n).choose 2 : ℝ) / (n : ℝ) ^ k ≤ (C.choose 2 : ℝ) / (n : ℝ) ^ k :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 (hLC n))) (by positivity)
    linarith
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hle_bound] with n hn hb
    have : NeZero n := ⟨by omega⟩; exact (expectedDegenerateEdges_le n (L n) k).trans hb
  · filter_upwards [eventually_ge_atTop 1, hle_bound] with n hn hb
    have : NeZero n := ⟨by omega⟩; exact (probAnyDegenerateEdge_le n (L n) k).trans hb

/-- Independent column permutation action on `erFixedCountEdgeSpace n L k`. -/
def columnShuffleAction {n L k : ℕ} (perms : Fin k → Equiv.Perm (Fin L)) :
    erFixedCountEdgeSpace n L k ≃ erFixedCountEdgeSpace n L k where
  toFun x i j := x (perms j i) j
  invFun x i j := x ((perms j).symm i) j
  left_inv x := by funext i j; simp
  right_inv x := by funext i j; simp

/-- Independent column shuffling is measure-preserving on `erFixedCountEdgeSpace n L k`. -/
theorem measurePreserving_columnShuffleAction (n L k : ℕ) (perms : Fin k → Equiv.Perm (Fin L)) :
    MeasurePreserving (columnShuffleAction (n := n) perms)
      (erFixedCountEdgeMeasure n L k) (erFixedCountEdgeMeasure n L k) :=
  measurePreserving_of_equiv_uniformOn (columnShuffleAction perms)

private lemma integral_comp_equiv_uniformOn {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (e : Ω ≃ Ω) (f : Ω → ℝ) :
    (∫ x, f (e x) ∂(uniformOn (Set.univ : Set Ω))) =
      ∫ x, f x ∂(uniformOn (Set.univ : Set Ω)) := by
  have : Fintype Ω := Fintype.ofFinite Ω
  have : IsFiniteMeasure (uniformOn (Set.univ : Set Ω)) := isFiniteMeasure_uniformOn_univ
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  have hmeas : ∀ x : Ω, Measure.real (uniformOn (Set.univ : Set Ω)) {x} =
      Measure.real (uniformOn (Set.univ : Set Ω)) {e x} := fun x ↦ by
    rw [Measure.real_def, Measure.real_def, show {x} = e ⁻¹' ({e x} : Set Ω) by ext y; simp,
      (measurePreserving_of_equiv_uniformOn e).measure_preimage
        (Set.toFinite _).measurableSet.nullMeasurableSet]
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [hmeas x]]
  exact Fintype.sum_bijective e e.bijective _ _ fun _ ↦ rfl

private lemma entrywiseNotInjectiveProb_le (n L k : ℕ) [NeZero n] :
    ((erFixedCountEdgeMeasure n L k) {x | ¬ Function.Injective (Function.uncurry x)}).toReal ≤
      ((k * L).choose 2 : ℝ) / n := by
  let e : erFixedCountEdgeSpace n L k ≃ (Fin L × Fin k → Fin n) :=
    (Equiv.curry (Fin L) (Fin k) (Fin n)).symm
  rw [erFixedCountEdgeMeasure,
    show {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (Function.uncurry x)} =
      e ⁻¹' {f : Fin L × Fin k → Fin n | ¬ Function.Injective f} from rfl]
  change ((uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k)))
    (e ⁻¹' {f | ¬ Function.Injective f})).toReal ≤ _
  rw [(measurePreserving_of_equiv_uniformOn e).measure_preimage
    (Set.toFinite _).measurableSet.nullMeasurableSet]
  have hle := uniformOn_not_injective_le (ι := Fin L × Fin k) (κ := Fin n)
  simp only [Fintype.card_prod, Fintype.card_fin, mul_comm L k] at hle
  exact toReal_div_nat_le (Nat.cast_ne_zero.mpr (NeZero.ne n)) hle

/-- Embed `erFixedCountDistinctSpace n L k` into `erFixedCountEdgeSpace n L k`. -/
def embedDistinctToEdge {n L k : ℕ} (y : erFixedCountDistinctSpace n L k) :
    erFixedCountEdgeSpace n L k := fun i j ↦ y i j

private lemma columnShuffleAction_preserves_entrywise_inj {n L k : ℕ}
    (perms : Fin k → Equiv.Perm (Fin L)) {x : erFixedCountEdgeSpace n L k}
    (hinj : Function.Injective (Function.uncurry x)) :
    Function.Injective (Function.uncurry (columnShuffleAction perms x)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  change Function.uncurry x (perms j₁ i₁, j₁) = Function.uncurry x (perms j₂ i₂, j₂) at h
  rcases Prod.ext_iff.mp (hinj h) with ⟨hi, rfl⟩
  exact Prod.ext ((perms j₁).injective hi) rfl

private lemma uniformOn_toReal_le_univ_add_compl {Ω : Type*} [Finite Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (E A : Set Ω) :
    (uniformOn E A).toReal ≤
      (uniformOn (Set.univ : Set Ω) A).toReal + (uniformOn (Set.univ : Set Ω) Eᶜ).toReal := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  have hcard_eq : ∀ S : Set Ω, Nat.card {x // x ∈ S} = S.toFinset.card := fun S ↦ by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [uniformOn_toReal, uniformOn_toReal, uniformOn_toReal,
    hcard_eq (E ∩ A), hcard_eq E, hcard_eq (Set.univ ∩ A), hcard_eq Set.univ,
    hcard_eq (Set.univ ∩ Eᶜ)]
  simp only [Set.univ_inter, Set.toFinset_inter, Set.toFinset_univ, Set.toFinset_compl]
  have hN : (0 : ℝ) < ((Finset.univ : Finset Ω).card : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hae : ((E.toFinset ∩ A.toFinset).card : ℝ) ≤ (E.toFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have haA : ((E.toFinset ∩ A.toFinset).card : ℝ) ≤ (A.toFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have heN : (E.toFinset.card : ℝ) ≤ ((Finset.univ : Finset Ω).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have hEc : ((E.toFinsetᶜ).card : ℝ) =
      ((Finset.univ : Finset Ω).card : ℝ) - (E.toFinset.card : ℝ) := by
    have hsum : E.toFinset.card + (E.toFinsetᶜ).card = (Finset.univ : Finset Ω).card := by
      rw [Finset.card_univ]; exact Finset.card_add_card_compl _
    have hcast : (E.toFinset.card : ℝ) + ((E.toFinsetᶜ).card : ℝ) =
        ((Finset.univ : Finset Ω).card : ℝ) := by exact_mod_cast hsum
    linarith
  rw [hEc]
  by_cases he0 : (E.toFinset.card : ℝ) = 0
  · rw [he0, div_zero]; positivity
  · have he_pos : 0 < (E.toFinset.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm he0)
    rw [← add_div, div_le_div_iff₀ he_pos hN]; nlinarith

private lemma distinct_shuffled_prob_le (n L k : ℕ) [NeZero n] (hk : 1 ≤ k)
    (perms : Fin k → Equiv.Perm (Fin L)) :
    ((erFixedCountDistinctMeasure n L k)
      {y | 0 < degenerateEdgeCount (columnShuffleAction perms (embedDistinctToEdge y))}).toReal ≤
      ((k * L).choose 2 : ℝ) / n + L * ((k.choose 2 : ℝ) / n) := by
  let S : Set (erFixedCountDistinctSpace n L k) :=
    {y | 0 < degenerateEdgeCount (columnShuffleAction perms (embedDistinctToEdge y))}
  let E : Set (erFixedCountEdgeSpace n L k) := {x | ∀ i : Fin L, Function.Injective (x i)}
  let A : Set (erFixedCountEdgeSpace n L k) := embedDistinctToEdge '' S
  have : IsFiniteMeasure (erFixedCountEdgeMeasure n L k) := isFiniteMeasure_uniformOn_univ
  have : IsFiniteMeasure (erFixedCountDistinctMeasure n L k) := isFiniteMeasure_uniformOn_univ
  have hrel : ((erFixedCountDistinctMeasure n L k) S).toReal = (uniformOn E A).toReal := by
    rw [erFixedCountDistinctMeasure, uniformOn_toReal, uniformOn_toReal]
    have hcard : ∀ T : Set (erFixedCountDistinctSpace n L k),
        Nat.card {y : erFixedCountDistinctSpace n L k //
          y ∈ (Set.univ : Set (erFixedCountDistinctSpace n L k)) ∩ T} =
          Nat.card {x : erFixedCountEdgeSpace n L k // x ∈ E ∩ (embedDistinctToEdge '' T)} :=
      fun T ↦ Nat.card_congr
        { toFun := fun y ↦ ⟨embedDistinctToEdge y.1,
            ⟨fun i ↦ EmbeddingLike.injective (y.1 i), ⟨y.1, y.2.2, rfl⟩⟩⟩
          invFun := fun x ↦ ⟨fun i ↦ (DistinctKTuple.equivEmbedding n k).symm ⟨x.1 i, x.2.1 i⟩,
            ⟨trivial, by
              rcases x.2.2 with ⟨y, hyT, hyx⟩
              have hy_eq : (fun i ↦ (DistinctKTuple.equivEmbedding n k).symm ⟨x.1 i, x.2.1 i⟩) =
                  y := funext fun i ↦ DFunLike.ext _ _ fun j ↦ congrFun (congrFun hyx.symm i) j
              simpa [hy_eq] using hyT⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
    have huniv : {y : erFixedCountDistinctSpace n L k //
        y ∈ (Set.univ : Set (erFixedCountDistinctSpace n L k))} ≃
        {y : erFixedCountDistinctSpace n L k //
          y ∈ (Set.univ : Set (erFixedCountDistinctSpace n L k)) ∩ Set.univ} :=
      ⟨fun y ↦ ⟨y.1, ⟨trivial, trivial⟩⟩, fun y ↦ ⟨y.1, trivial⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    have hE_equiv : {x : erFixedCountEdgeSpace n L k //
        x ∈ E ∩ (embedDistinctToEdge '' (Set.univ : Set (erFixedCountDistinctSpace n L k)))} ≃
        {x : erFixedCountEdgeSpace n L k // x ∈ E} :=
      ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun x ↦ ⟨x.1,
        ⟨x.2, ⟨fun i ↦ (DistinctKTuple.equivEmbedding n k).symm ⟨x.1 i, x.2 i⟩, trivial, rfl⟩⟩⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    rw [hcard S, Nat.card_congr huniv, hcard Set.univ, Nat.card_congr hE_equiv]
  rw [hrel]
  have hreal := uniformOn_toReal_le_univ_add_compl E A
  have hA_sub :
      A ⊆ {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (Function.uncurry x)} := by
    rintro x ⟨y, hyS, rfl⟩ hinj
    exact absurd (degenerateEdgeCount_eq_zero_of_entrywise_inj hk
      (columnShuffleAction_preserves_entrywise_inj perms hinj)) (Nat.ne_of_gt hyS)
  have hA_le : (uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k)) A).toReal ≤
      ((k * L).choose 2 : ℝ) / n :=
    (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (μ := uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k))) hA_sub)).trans
      (entrywiseNotInjectiveProb_le n L k)
  have hEc_le : (uniformOn (Set.univ : Set (erFixedCountEdgeSpace n L k)) Eᶜ).toReal ≤
      L * ((k.choose 2 : ℝ) / n) := by
    rw [show Eᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin L)),
      {x : erFixedCountEdgeSpace n L k | ¬ Function.Injective (x i)} by ext x; simp [E]]
    exact measure_union_row_not_inj_le n L k
  linarith

/-- For fixed `k ≥ 1`, bounded `L(n) = O(1)`, and any column permutations `perms n`, both the
expected number and probability of degenerate edges in shuffled $H(n, L(n))$ tend to `0`. -/
theorem cmErDegenerateEdges_tendsto_zero (k : ℕ) (hk : 1 ≤ k)
    (L : ℕ → ℕ) (hL : ∃ C : ℕ, ∀ n, L n ≤ C)
    (perms : (n : ℕ) → Fin k → Equiv.Perm (Fin (L n))) :
    Tendsto (fun n ↦ ∫ x, (degenerateEdgeCount (columnShuffleAction (perms n) x) : ℝ)
        ∂(erFixedCountEdgeMeasure n (L n) k)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ((erFixedCountEdgeMeasure n (L n) k)
          {x | 0 < degenerateEdgeCount (columnShuffleAction (perms n) x)}).toReal)
        atTop (nhds 0) := by
  obtain ⟨hExp, hProb⟩ := erDegenerateEdges_tendsto_zero k hk L hL
  refine ⟨?_, ?_⟩
  · have heq : (fun n ↦ ∫ x, (degenerateEdgeCount (columnShuffleAction (perms n) x) : ℝ)
        ∂(erFixedCountEdgeMeasure n (L n) k)) =
        fun n ↦ ∫ x, (degenerateEdgeCount x : ℝ) ∂(erFixedCountEdgeMeasure n (L n) k) := by
      ext n; exact integral_comp_equiv_uniformOn (columnShuffleAction (perms n))
        (fun x ↦ (degenerateEdgeCount x : ℝ))
    rw [heq]; exact hExp
  · have heq : (fun n ↦ ((erFixedCountEdgeMeasure n (L n) k)
        {x | 0 < degenerateEdgeCount (columnShuffleAction (perms n) x)}).toReal) =
        fun n ↦ ((erFixedCountEdgeMeasure n (L n) k) {x | 0 < degenerateEdgeCount x}).toReal := by
      ext n; congr 1
      exact (measurePreserving_columnShuffleAction n (L n) k (perms n)).measure_preimage
        (Set.toFinite {x | 0 < degenerateEdgeCount x}).measurableSet.nullMeasurableSet
    rw [heq]; exact hProb

/-- Without-replacement version of configuration model degenerate-edge vanishing for $H(n, L(n))$.
-/
theorem cmErDistinctDegenerateEdges_tendsto_zero (k : ℕ) (hk : 1 ≤ k)
    (L : ℕ → ℕ) (hL : ∃ C : ℕ, ∀ n, L n ≤ C)
    (perms : (n : ℕ) → Fin k → Equiv.Perm (Fin (L n))) :
    Tendsto (fun n ↦ ((erFixedCountDistinctMeasure n (L n) k)
        {y | 0 < degenerateEdgeCount (columnShuffleAction (perms n)
          (embedDistinctToEdge y))}).toReal) atTop (nhds 0) := by
  rcases hL with ⟨C, hLC⟩
  have hbound :
      Tendsto (fun n : ℕ ↦ ((k * C).choose 2 : ℝ) / n + (C : ℝ) * ((k.choose 2 : ℝ) / n))
        atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((k * C).choose 2 : ℝ) / n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ (C : ℝ) * ((k.choose 2 : ℝ) / n)) atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C : ℝ)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have : NeZero n := ⟨by omega⟩
  have h1 := distinct_shuffled_prob_le n (L n) k hk (perms n)
  have ht1 : ((k * L n).choose 2 : ℝ) / n ≤ ((k * C).choose 2 : ℝ) / n :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.mul_le_mul_left k (hLC n)))) (by positivity)
  have ht2 : (L n : ℝ) * ((k.choose 2 : ℝ) / n) ≤ (C : ℝ) * ((k.choose 2 : ℝ) / n) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hLC n)) (by positivity)
  linarith

end Degenerates

end Papers.arxiv_2609_01624

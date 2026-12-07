module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Eisenbrand, Samuel Fiorini, Lars
   Rohwedder, and Jiaye Wei, "Polyhedral extended formulations that approximate the Gomory
   closure for packing problems", arXiv:2607.09222 (v1), https://arxiv.org/abs/2607.09222.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RandomHypergraph.Basic
public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory

/-!
# Hypergraph Matching LP, Integer Hull, and Clique-Strengthened LP Bound

Foundational definitions and integrality-gap analysis for the unweighted maximum matching problem
on `k`-uniform hypergraphs (`TauCeti.UniformHypergraph k V`), proving the Chan–Lau `(k + 1) / 2`
integrality-gap bound for the clique-strengthened linear programming relaxation directly from first
principles:

- **Hypergraph matchings, intersecting families, and hitting sets**:
  `TauCeti.UniformHypergraph.IsMatching`, `isMatching_singleton_iff`, `matchingNumber`,
  `IsIntersectingFamily`, and `IsHittingSet`, together with the `k`-element hitting set property for
  nonempty intersecting families in `k`-uniform hypergraphs
  (`IsIntersectingFamily.exists_isHittingSet_card_le`).
- **Standard matching LP relaxation and integer hull correspondence**:
  `matchingLPRelaxation` and `matchingVec`, establishing the exact bijection between
  `matchingLPRelaxation G ∩ intPoints G.edges` and hypergraph matchings for `1 ≤ k`, and proving
  `sSup ((fun x : G.edges → ℝ ↦ ∑ e, x e) '' integerHull (matchingLPRelaxation G)) =`
  `matchingNumber G`.
- **Clique-strengthened LP relaxation and Chan–Lau bound**:
  `cliqueLP` and `sum_le_matchingNumber_of_mem_cliqueLP`, proving that every `x ∈ cliqueLP G`
  satisfies `∑ e, x e ≤ ((k : ℝ) + 1) / 2 * matchingNumber G` for `1 ≤ k`.

## Main declarations

- `Papers.«arxiv-2607.09222».matchingNumber`,
  `Papers.«arxiv-2607.09222».exists_isMatching_card_eq_matchingNumber`,
  `Papers.«arxiv-2607.09222».card_le_matchingNumber_of_isMatching`
- `Papers.«arxiv-2607.09222».IsIntersectingFamily`, `Papers.«arxiv-2607.09222».IsHittingSet`,
  `Papers.«arxiv-2607.09222».IsIntersectingFamily.exists_isHittingSet_card_le`
- `Papers.«arxiv-2607.09222».matchingLPRelaxation`, `Papers.«arxiv-2607.09222».matchingVec`,
  `Papers.«arxiv-2607.09222».sSup_sum_integerHull_eq_matchingNumber`
- `Papers.«arxiv-2607.09222».cliqueLP`,
  `Papers.«arxiv-2607.09222».sum_le_matchingNumber_of_mem_cliqueLP`

## Source correspondence

Formalizes the first half of Section 4 (`main/hypergraph_matching.tex`, lines 1–28,
`arXiv:2607.09222v1`):

- Standard hypergraph matching LP (`hypergraph_matching.tex`, lines 3–10):
  `TauCeti.UniformHypergraph.IsMatching`, `matchingNumber`, `matchingLPRelaxation`,
  `sSup_sum_integerHull_eq_matchingNumber`.
- Clique-strengthened LP and Chan–Lau `(k + 1) / 2` integrality gap (`hypergraph_matching.tex`,
  lines 21–28): `cliqueLP`, `sum_le_matchingNumber_of_mem_cliqueLP`.
-/

public section

namespace Papers.arxiv_2607_09222

open TauCeti

/-! ### Hypergraph matchings, intersecting families, and hitting sets -/

section MatchingsAndIntersecting

variable {k : ℕ} {V : Type*}

/-- A singleton `{e}` is a matching of `G` if and only if `e ∈ G.edges`. -/
theorem isMatching_singleton_iff {G : UniformHypergraph k V} {e : Finset V} :
    G.IsMatching {e} ↔ e ∈ G.edges := by
  simp [UniformHypergraph.isMatching_iff]

/-- The **matching number** of a uniform hypergraph `G`: the maximum cardinality of a matching
`M ⊆ G.edges`. -/
@[expose]
noncomputable def matchingNumber (G : UniformHypergraph k V) : ℕ := by
  classical
  exact (G.edges.powerset.filter G.IsMatching).sup Finset.card

/-- Definitional unfolding of `matchingNumber`. -/
lemma matchingNumber_def (G : UniformHypergraph k V) :
    matchingNumber G =
      @Finset.sup ℕ (Finset (Finset V)) _ _
        (@Finset.filter (Finset (Finset V)) G.IsMatching
          (fun _ ↦ Classical.propDecidable _) G.edges.powerset)
        Finset.card :=
  rfl

/-- Every matching of `G` has cardinality at most `matchingNumber G`. -/
theorem card_le_matchingNumber_of_isMatching {G : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : G.IsMatching M) : M.card ≤ matchingNumber G := by
  classical
  change M.card ≤ (G.edges.powerset.filter G.IsMatching).sup Finset.card
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (UniformHypergraph.isMatching_iff.mp hM).1, hM⟩)

/-- `matchingNumber G ≤ n` holds if and only if every matching of `G` has cardinality at most
`n`. -/
theorem matchingNumber_le_iff {G : UniformHypergraph k V} {n : ℕ} :
    matchingNumber G ≤ n ↔ ∀ M : Finset (Finset V), G.IsMatching M → M.card ≤ n := by
  classical
  refine ⟨fun h M hM ↦ (card_le_matchingNumber_of_isMatching hM).trans h, fun h ↦ ?_⟩
  change (G.edges.powerset.filter G.IsMatching).sup Finset.card ≤ n
  refine Finset.sup_le fun M hM ↦ h M ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact hM.2

/-- Every uniform hypergraph admits a matching attaining `matchingNumber G`. -/
theorem exists_isMatching_card_eq_matchingNumber (G : UniformHypergraph k V) :
    ∃ M : Finset (Finset V), G.IsMatching M ∧ M.card = matchingNumber G := by
  classical
  have hne : (G.edges.powerset.filter G.IsMatching).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      UniformHypergraph.isMatching_empty G⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact ⟨M, hM.2, hmax.symm⟩

/-- The empty hypergraph has matching number `0`. -/
@[simp]
theorem matchingNumber_empty : matchingNumber (UniformHypergraph.empty k V) = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  rw [matchingNumber_le_iff]
  intro M hM
  rw [UniformHypergraph.isMatching_iff, UniformHypergraph.edges_empty] at hM
  have hsub : M = ∅ := Finset.subset_empty.mp hM.1
  rw [hsub, Finset.card_empty]

/-- The matching number of `G` is `0` if and only if `G.edges = ∅`. -/
@[simp]
theorem matchingNumber_eq_zero_iff {G : UniformHypergraph k V} :
    matchingNumber G = 0 ↔ G.edges = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_, fun h ↦ ?_⟩
  · have h1 := card_le_matchingNumber_of_isMatching (isMatching_singleton_iff.mpr he)
    rw [Finset.card_singleton, h] at h1
    omega
  · refine le_antisymm ?_ (Nat.zero_le _)
    rw [matchingNumber_le_iff]
    intro M hM
    have hsub : M = ∅ := Finset.subset_empty.mp (h ▸ (UniformHypergraph.isMatching_iff.mp hM).1)
    rw [hsub, Finset.card_empty]

/-- A subcollection `K ⊆ G.edges` is an **intersecting family** if every pair of hyperedges in `K`
has nonempty intersection. -/
@[expose]
def IsIntersectingFamily (G : UniformHypergraph k V) (K : Finset (Finset V)) : Prop :=
  K ⊆ G.edges ∧ ∀ e ∈ K, ∀ f ∈ K, ((e : Set V) ∩ (f : Set V)).Nonempty

/-- Definitional equality for `IsIntersectingFamily`. -/
lemma isIntersectingFamily_def (G : UniformHypergraph k V) (K : Finset (Finset V)) :
    IsIntersectingFamily G K ↔
      K ⊆ G.edges ∧ ∀ e ∈ K, ∀ f ∈ K, ((e : Set V) ∩ (f : Set V)).Nonempty :=
  Iff.rfl

/-- Characterization of `IsIntersectingFamily`. -/
@[simp, grind =]
theorem isIntersectingFamily_iff {G : UniformHypergraph k V} {K : Finset (Finset V)} :
    IsIntersectingFamily G K ↔
      K ⊆ G.edges ∧ ∀ e ∈ K, ∀ f ∈ K, ((e : Set V) ∩ (f : Set V)).Nonempty :=
  Iff.rfl

/-- The empty family is an intersecting family of `G`. -/
theorem isIntersectingFamily_empty (G : UniformHypergraph k V) : IsIntersectingFamily G ∅ :=
  ⟨Finset.empty_subset _, by simp⟩

/-- Every subset of an intersecting family of `G` is an intersecting family of `G`. -/
theorem IsIntersectingFamily.subset {G : UniformHypergraph k V} {K K' : Finset (Finset V)}
    (hK : IsIntersectingFamily G K) (hK' : K' ⊆ K) : IsIntersectingFamily G K' :=
  ⟨hK'.trans hK.1, fun e he f hf ↦ hK.2 e (hK' he) f (hK' hf)⟩

/-- Any two edges in an intersecting family share at least one vertex. -/
theorem IsIntersectingFamily.exists_mem_inter {G : UniformHypergraph k V}
    {K : Finset (Finset V)} (hK : IsIntersectingFamily G K) {e f : Finset V}
    (he : e ∈ K) (hf : f ∈ K) : ∃ v : V, v ∈ e ∧ v ∈ f :=
  hK.2 e he f hf

/-- A finite vertex set `S : Finset V` is a **hitting set** for a hyperedge family `K` if `S`
intersects every hyperedge `e ∈ K`. -/
@[expose]
def IsHittingSet (K : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ K, ((e : Set V) ∩ (S : Set V)).Nonempty

/-- Definitional equality for `IsHittingSet`. -/
lemma isHittingSet_def (K : Finset (Finset V)) (S : Finset V) :
    IsHittingSet K S ↔ ∀ e ∈ K, ((e : Set V) ∩ (S : Set V)).Nonempty :=
  Iff.rfl

/-- Characterization of `IsHittingSet`. -/
@[simp, grind =]
theorem isHittingSet_iff {K : Finset (Finset V)} {S : Finset V} :
    IsHittingSet K S ↔ ∀ e ∈ K, ((e : Set V) ∩ (S : Set V)).Nonempty :=
  Iff.rfl

/-- Every vertex set is a hitting set for the empty edge family. -/
theorem isHittingSet_empty (S : Finset V) : IsHittingSet (∅ : Finset (Finset V)) S := by
  simp

/-- Enlarging a hitting set preserves the hitting-set property. -/
theorem IsHittingSet.mono {K : Finset (Finset V)} {S T : Finset V}
    (hS : IsHittingSet K S) (hST : S ⊆ T) : IsHittingSet K T :=
  fun e he ↦ (hS e he).mono (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hST))

/-- Restricting an edge family preserves any hitting set. -/
theorem IsHittingSet.subset {K K' : Finset (Finset V)} {S : Finset V}
    (hK : IsHittingSet K S) (hK' : K' ⊆ K) : IsHittingSet K' S :=
  fun e he ↦ hK e (hK' he)

/-- Any edge `e₀ ∈ K` of an intersecting family `K` is a hitting set for `K`. -/
theorem IsIntersectingFamily.isHittingSet_of_mem {G : UniformHypergraph k V}
    {K : Finset (Finset V)} (hK : IsIntersectingFamily G K) {e₀ : Finset V} (he₀ : e₀ ∈ K) :
    IsHittingSet K e₀ :=
  fun e he ↦ hK.2 e he e₀ he₀

/-- In a `k`-uniform hypergraph, every intersecting family admits a hitting set of cardinality at
most `k`. -/
theorem IsIntersectingFamily.exists_isHittingSet_card_le {G : UniformHypergraph k V}
    {K : Finset (Finset V)} (hK : IsIntersectingFamily G K) :
    ∃ S : Finset V, IsHittingSet K S ∧ S.card ≤ k := by
  by_cases hne : K.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    exact ⟨e₀, hK.isHittingSet_of_mem he₀, le_of_eq (G.edge_card e₀ (hK.1 he₀))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, isHittingSet_empty _, Nat.zero_le _⟩

end MatchingsAndIntersecting

/-! ### Standard matching LP relaxation, integer hull, and clique-strengthened LP -/

section MatchingLP

variable {k : ℕ} {V : Type*}

/-- The standard linear programming relaxation for maximum hypergraph matching on `G`, in the
edge-variable space `G.edges → ℝ`. -/
@[expose]
def matchingLPRelaxation (G : UniformHypergraph k V) : Set (G.edges → ℝ) :=
  {x | (∀ e : G.edges, 0 ≤ x e) ∧
    ∀ v : V, (∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e) ≤ 1}

/-- Definitional equality for `matchingLPRelaxation`. -/
lemma matchingLPRelaxation_def (G : UniformHypergraph k V) :
    matchingLPRelaxation G =
      {x | (∀ e : G.edges, 0 ≤ x e) ∧
        ∀ v : V, (∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e) ≤ 1} :=
  rfl

/-- Membership characterization for `matchingLPRelaxation`. -/
@[simp, grind =]
theorem mem_matchingLPRelaxation_iff {G : UniformHypergraph k V} {x : G.edges → ℝ} :
    x ∈ matchingLPRelaxation G ↔
      (∀ e : G.edges, 0 ≤ x e) ∧
        ∀ v : V, (∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e) ≤ 1 :=
  Iff.rfl

/-- The zero vector belongs to `matchingLPRelaxation G`. -/
theorem zero_mem_matchingLPRelaxation (G : UniformHypergraph k V) :
    (0 : G.edges → ℝ) ∈ matchingLPRelaxation G := by
  simp

/-- `matchingLPRelaxation G` is nonempty. -/
theorem matchingLPRelaxation_nonempty (G : UniformHypergraph k V) :
    (matchingLPRelaxation G).Nonempty :=
  ⟨0, zero_mem_matchingLPRelaxation G⟩

/-- `matchingLPRelaxation G` is convex. -/
theorem convex_matchingLPRelaxation (G : UniformHypergraph k V) :
    Convex ℝ (matchingLPRelaxation G) := by
  intro x hx y hy a b ha hb hab
  rw [mem_matchingLPRelaxation_iff] at hx hy ⊢
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), fun v ↦ ?_⟩
  have hind (e : G.edges) :
      Set.indicator {e : G.edges | v ∈ e.1} (a • x + b • y) e =
        a * Set.indicator {e : G.edges | v ∈ e.1} x e +
          b * Set.indicator {e : G.edges | v ∈ e.1} y e := by
    by_cases hv : v ∈ e.1 <;> simp [hv]
  simp_rw [hind, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2 v, hy.2 v]

/-- `matchingLPRelaxation G` is closed in `G.edges → ℝ`. -/
theorem isClosed_matchingLPRelaxation (G : UniformHypergraph k V) :
    IsClosed (matchingLPRelaxation G) := by
  have heq : matchingLPRelaxation G =
      (⋂ e : G.edges, {x : G.edges → ℝ | 0 ≤ x e}) ∩
        ⋂ v : V, {x : G.edges → ℝ |
          (∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e) ≤ 1} := by
    ext x
    simp [mem_matchingLPRelaxation_iff]
  rw [heq]
  refine (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_iInter fun v ↦ isClosed_le ?_ continuous_const)
  classical
  have hcont : ∀ s : Finset G.edges, Continuous fun x : G.edges → ℝ ↦
      ∑ e ∈ s, Set.indicator {e : G.edges | v ∈ e.1} x e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert e s hes ih =>
      simp_rw [Finset.sum_insert hes]
      refine Continuous.add ?_ ih
      by_cases hv : v ∈ e.1
      · simpa [hv] using continuous_apply e
      · simpa [hv] using (continuous_const : Continuous fun _ : G.edges → ℝ ↦ (0 : ℝ))
  exact hcont Finset.univ

/-- When `1 ≤ k`, every point of `matchingLPRelaxation G` lies in the `[0, 1]` cube. -/
theorem matchingLPRelaxation_subset_Icc (hk : 1 ≤ k) (G : UniformHypergraph k V) :
    matchingLPRelaxation G ⊆ Set.Icc (0 : G.edges → ℝ) 1 := by
  intro x hx
  rw [mem_matchingLPRelaxation_iff] at hx
  refine ⟨fun e ↦ hx.1 e, fun e ↦ ?_⟩
  have hne : e.1.Nonempty := Finset.card_pos.mp (by rw [G.edge_card e.1 e.2]; omega)
  obtain ⟨v, hv⟩ := hne
  have hsingle : x e = Set.indicator {e' : G.edges | v ∈ e'.1} x e := by simp [hv]
  have hle : Set.indicator {e' : G.edges | v ∈ e'.1} x e ≤
      ∑ e' : G.edges, Set.indicator {e' : G.edges | v ∈ e'.1} x e' :=
    Finset.single_le_sum (f := fun e' : G.edges ↦ Set.indicator {e' : G.edges | v ∈ e'.1} x e')
      (fun e' _ ↦ Set.indicator_nonneg (fun _ _ ↦ hx.1 e') _) (Finset.mem_univ e)
  exact (hsingle ▸ hle).trans (hx.2 v)

/-- When `1 ≤ k`, the edge-weight objective `x ↦ ∑ e, x e` is bounded above on
`matchingLPRelaxation G`. -/
theorem bddAbove_sum_matchingLPRelaxation (hk : 1 ≤ k) (G : UniformHypergraph k V) :
    BddAbove ((fun x : G.edges → ℝ ↦ ∑ e, x e) '' matchingLPRelaxation G) := by
  refine ⟨(Fintype.card G.edges : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hIcc := matchingLPRelaxation_subset_Icc hk G hx
  calc
    ∑ e : G.edges, x e ≤ ∑ _e : G.edges, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hIcc.2 e
    _ = (Fintype.card G.edges : ℝ) := by simp

/-- The `{0, 1}` incidence vector of an edge collection `M : Finset (Finset V)` on `G.edges`. -/
@[expose]
noncomputable def matchingVec (G : UniformHypergraph k V) (M : Finset (Finset V)) :
    G.edges → ℝ :=
  Set.indicator {e : G.edges | e.1 ∈ M} 1

/-- Definitional equality for `matchingVec`. -/
lemma matchingVec_def (G : UniformHypergraph k V) (M : Finset (Finset V)) :
    matchingVec G M = Set.indicator {e : G.edges | e.1 ∈ M} 1 :=
  rfl

/-- Evaluation of `matchingVec G M` at a hyperedge `e : G.edges`. -/
@[simp, grind =]
lemma matchingVec_apply (G : UniformHypergraph k V) (M : Finset (Finset V)) (e : G.edges) :
    matchingVec G M e = Set.indicator {e : G.edges | e.1 ∈ M} 1 e :=
  rfl

/-- Every incidence vector `matchingVec G M` is an integer point in `G.edges → ℝ`. -/
theorem matchingVec_mem_intPoints (G : UniformHypergraph k V) (M : Finset (Finset V)) :
    matchingVec G M ∈ intPoints G.edges := by
  classical
  rw [mem_intPoints_iff]
  intro e
  by_cases he : e.1 ∈ M
  · exact ⟨1, by simp [he]⟩
  · exact ⟨0, by simp [he]⟩

/-- The incidence vector of a matching `M` belongs to `matchingLPRelaxation G`. -/
theorem matchingVec_mem_matchingLPRelaxation_of_isMatching {G : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : G.IsMatching M) :
    matchingVec G M ∈ matchingLPRelaxation G := by
  classical
  rw [UniformHypergraph.isMatching_iff] at hM
  rw [mem_matchingLPRelaxation_iff]
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · by_cases he : e.1 ∈ M <;> simp [he]
  · let S : Finset G.edges := Finset.univ.filter fun e : G.edges ↦ v ∈ e.1 ∧ e.1 ∈ M
    have hsum : (∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} (matchingVec G M) e) =
        (S.card : ℝ) := by
      have hterm (e : G.edges) :
          Set.indicator {e : G.edges | v ∈ e.1} (matchingVec G M) e =
            if e ∈ S then (1 : ℝ) else 0 := by
        by_cases hv : v ∈ e.1 <;> by_cases hm : e.1 ∈ M <;> simp [S, hv, hm]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum]
    have hcard : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      by_contra hne
      have hval : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hM.2 he₁.2 he₂.2 hval) he₁.1 he₂.1
    exact_mod_cast hcard

/-- For any matching `M` of `G`, the total weight of `matchingVec G M` equals `M.card`. -/
theorem sum_matchingVec_of_isMatching {G : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : G.IsMatching M) :
    ∑ e : G.edges, matchingVec G M e = (M.card : ℝ) := by
  classical
  rw [UniformHypergraph.isMatching_iff] at hM
  have hsum : (∑ e : G.edges, matchingVec G M e) =
      ((Finset.univ.filter fun e : G.edges ↦ e.1 ∈ M).card : ℝ) := by
    have hterm (e : G.edges) : matchingVec G M e = if e.1 ∈ M then (1 : ℝ) else 0 := by
      by_cases he : e.1 ∈ M <;> simp [he]
    simp_rw [hterm, Finset.sum_boole]
  rw [hsum]
  congr 1
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
    (fun e₁ _ e₂ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
  exact ⟨⟨e, hM.1 he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- When `1 ≤ k`, every integer point in `matchingLPRelaxation G` is the incidence vector of a
matching of `G`. -/
theorem exists_isMatching_eq_matchingVec_of_mem_inter_intPoints (hk : 1 ≤ k)
    {G : UniformHypergraph k V} {x : G.edges → ℝ}
    (hx : x ∈ matchingLPRelaxation G ∩ intPoints G.edges) :
    ∃ M : Finset (Finset V), G.IsMatching M ∧ x = matchingVec G M := by
  classical
  have hIcc := matchingLPRelaxation_subset_Icc hk G hx.1
  have hx01 (e : G.edges) : x e = 0 ∨ x e = 1 := by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx.2 e
    have hz0_r : (0 : ℝ) ≤ (z : ℝ) := by rw [hz]; exact hIcc.1 e
    have hz1_r : (z : ℝ) ≤ (1 : ℝ) := by rw [hz]; exact hIcc.2 e
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz0_r
    have hz1 : z ≤ 1 := by exact_mod_cast hz1_r
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · exact Or.inl (by simpa using hz.symm)
    · exact Or.inr (by simpa using hz.symm)
  let M : Finset (Finset V) := (Finset.univ.filter fun e : G.edges ↦ x e = 1).image Subtype.val
  have hM_mem {e : G.edges} : e.1 ∈ M ↔ x e = 1 := by
    simp only [M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e', he', hval⟩ ↦ (Subtype.ext hval) ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩
  refine ⟨M, UniformHypergraph.isMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact e'.2
  · dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
    have hx₁ : x e₁' = 1 := (Finset.mem_filter.mp he₁').2
    have hx₂ : x e₂' = 1 := (Finset.mem_filter.mp he₂').2
    have hne' : e₁' ≠ e₂' := fun h ↦ hne (congrArg Subtype.val h)
    have hpair : Set.indicator {e : G.edges | v ∈ e.1} x e₁' +
        Set.indicator {e : G.edges | v ∈ e.1} x e₂' ≤
        ∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e :=
      Finset.add_le_sum (fun e _ ↦ Set.indicator_nonneg (fun _ _ ↦ hIcc.1 e) _)
        (Finset.mem_univ e₁') (Finset.mem_univ e₂') hne'
    have hsum1 : Set.indicator {e : G.edges | v ∈ e.1} x e₁' = 1 := by simp [hv₁, hx₁]
    have hsum2 : Set.indicator {e : G.edges | v ∈ e.1} x e₂' = 1 := by simp [hv₂, hx₂]
    linarith [(mem_matchingLPRelaxation_iff.mp hx.1).2 v]
  · ext e
    rcases hx01 e with h0 | h1
    · have hnot : e.1 ∉ M := fun hm ↦ by linarith [hM_mem.mp hm]
      simp [h0, hnot]
    · have hmem : e.1 ∈ M := hM_mem.mpr h1
      simp [h1, hmem]

/-- When `1 ≤ k`, every integer point in `matchingLPRelaxation G` has total weight at most
`matchingNumber G`. -/
theorem sum_le_matchingNumber_of_mem_inter_intPoints (hk : 1 ≤ k)
    {G : UniformHypergraph k V} {x : G.edges → ℝ}
    (hx : x ∈ matchingLPRelaxation G ∩ intPoints G.edges) :
    ∑ e : G.edges, x e ≤ (matchingNumber G : ℝ) := by
  obtain ⟨M, hM, rfl⟩ := exists_isMatching_eq_matchingVec_of_mem_inter_intPoints hk hx
  rw [sum_matchingVec_of_isMatching hM]
  exact_mod_cast card_le_matchingNumber_of_isMatching hM

/-- When `1 ≤ k`, every point in the integer hull of `matchingLPRelaxation G` has total weight at
most `matchingNumber G`. -/
theorem sum_le_matchingNumber_of_mem_integerHull (hk : 1 ≤ k)
    {G : UniformHypergraph k V} {x : G.edges → ℝ}
    (hx : x ∈ integerHull (matchingLPRelaxation G)) :
    ∑ e : G.edges, x e ≤ (matchingNumber G : ℝ) := by
  rw [integerHull_def] at hx
  have hconv : Convex ℝ {y : G.edges → ℝ | ∑ e : G.edges, y e ≤ (matchingNumber G : ℝ)} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hy₁ hy₂ ⊢
    nlinarith
  exact convexHull_min (fun _ hy ↦ sum_le_matchingNumber_of_mem_inter_intPoints hk hy) hconv hx

/-- There exists a point in `integerHull (matchingLPRelaxation G)` whose total edge weight equals
`matchingNumber G`. -/
theorem exists_mem_integerHull_sum_eq_matchingNumber (G : UniformHypergraph k V) :
    ∃ x ∈ integerHull (matchingLPRelaxation G), ∑ e : G.edges, x e = (matchingNumber G : ℝ) := by
  obtain ⟨M, hM, hcard⟩ := exists_isMatching_card_eq_matchingNumber G
  refine ⟨matchingVec G M, inter_intPoints_subset_integerHull _
    ⟨matchingVec_mem_matchingLPRelaxation_of_isMatching hM, matchingVec_mem_intPoints G M⟩, ?_⟩
  rw [sum_matchingVec_of_isMatching hM, hcard]

/-- When `1 ≤ k`, the supremum of `∑ e, x e` over the integer hull of `matchingLPRelaxation G`
equals `matchingNumber G`. -/
theorem sSup_sum_integerHull_eq_matchingNumber (hk : 1 ≤ k) (G : UniformHypergraph k V) :
    sSup ((fun x : G.edges → ℝ ↦ ∑ e, x e) '' integerHull (matchingLPRelaxation G)) =
      (matchingNumber G : ℝ) := by
  obtain ⟨x₀, hx₀_mem, hx₀_sum⟩ := exists_mem_integerHull_sum_eq_matchingNumber G
  have hbdd :
      BddAbove ((fun x : G.edges → ℝ ↦ ∑ e, x e) '' integerHull (matchingLPRelaxation G)) :=
    ⟨(matchingNumber G : ℝ), by
      rintro _ ⟨x, hx, rfl⟩
      exact sum_le_matchingNumber_of_mem_integerHull hk hx⟩
  refine le_antisymm (csSup_le ⟨_, ⟨x₀, hx₀_mem, rfl⟩⟩ ?_)
    (hx₀_sum ▸ le_csSup hbdd ⟨x₀, hx₀_mem, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact sum_le_matchingNumber_of_mem_integerHull hk hx

/-- The clique-strengthened matching LP relaxation of `G`, obtained by adding all
intersecting-family inequalities `∑ e ∈ K, x e ≤ 1` to `matchingLPRelaxation G`. -/
@[expose]
def cliqueLP (G : UniformHypergraph k V) : Set (G.edges → ℝ) :=
  matchingLPRelaxation G ∩
    {x | ∀ K : Finset (Finset V), IsIntersectingFamily G K →
      (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K} x e) ≤ 1}

/-- Definitional equality for `cliqueLP`. -/
lemma cliqueLP_def (G : UniformHypergraph k V) :
    cliqueLP G =
      matchingLPRelaxation G ∩
        {x | ∀ K : Finset (Finset V), IsIntersectingFamily G K →
          (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K} x e) ≤ 1} :=
  rfl

/-- Membership characterization for `cliqueLP`. -/
@[simp, grind =]
theorem mem_cliqueLP_iff {G : UniformHypergraph k V} {x : G.edges → ℝ} :
    x ∈ cliqueLP G ↔
      x ∈ matchingLPRelaxation G ∧
        ∀ K : Finset (Finset V), IsIntersectingFamily G K →
          (∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ K} x e) ≤ 1 :=
  Iff.rfl

/-- `cliqueLP G` is contained in `matchingLPRelaxation G`. -/
theorem cliqueLP_subset_matchingLPRelaxation (G : UniformHypergraph k V) :
    cliqueLP G ⊆ matchingLPRelaxation G :=
  Set.inter_subset_left

/-- The zero vector belongs to `cliqueLP G`. -/
theorem zero_mem_cliqueLP (G : UniformHypergraph k V) :
    (0 : G.edges → ℝ) ∈ cliqueLP G := by
  simp

end MatchingLP

/-! ### Chan–Lau clique-LP integrality gap bound -/

section ChanLau

variable {k : ℕ} {V : Type*}

private lemma hitCount_pos_of_isMatching_max [DecidableEq V] (hk : 1 ≤ k)
    {G : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : G.IsMatching M) (hM_card : M.card = matchingNumber G) (e : G.edges) :
    1 ≤ (M.filter fun m : Finset V ↦ ¬ Disjoint e.1 m).card := by
  rw [UniformHypergraph.isMatching_iff] at hM
  by_contra h0
  have hzero : (M.filter fun m : Finset V ↦ ¬ Disjoint e.1 m).card = 0 := by omega
  have hdisj : ∀ m ∈ M, Disjoint e.1 m := by
    intro m hm
    by_contra hnot
    have hmem : m ∈ M.filter fun m' : Finset V ↦ ¬ Disjoint e.1 m' :=
      Finset.mem_filter.mpr ⟨hm, hnot⟩
    have hpos : 0 < (M.filter fun m' : Finset V ↦ ¬ Disjoint e.1 m').card :=
      Finset.card_pos.mpr ⟨m, hmem⟩
    omega
  have he_notMem : e.1 ∉ M := fun hm ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.edge_card e.1 e.2]; omega)
    exact Finset.disjoint_left.mp (hdisj e.1 hm) hv hv
  have hM' : G.IsMatching (insert e.1 M) := by
    rw [UniformHypergraph.isMatching_iff]
    refine ⟨Finset.insert_subset_iff.mpr ⟨e.2, hM.1⟩, fun a ha b hb hab ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haM <;>
      rcases Finset.mem_insert.mp hb with rfl | hbM
    · exact absurd rfl hab
    · exact hdisj b hbM
    · exact (hdisj a haM).symm
    · exact hM.2 haM hbM hab
  have hcard_le := card_le_matchingNumber_of_isMatching hM'
  rw [Finset.card_insert_of_notMem he_notMem, hM_card] at hcard_le
  omega

private lemma isIntersectingFamily_uniqueHit [DecidableEq V] (hk : 1 ≤ k)
    {G : UniformHypergraph k V} {M : Finset (Finset V)}
    (hM : G.IsMatching M) (hM_card : M.card = matchingNumber G) {m : Finset V} (hm : m ∈ M) :
    IsIntersectingFamily G (G.edges.filter fun e ↦ ¬ Disjoint e m ∧
      ∀ m' ∈ M, ¬ Disjoint e m' → m' = m) := by
  rw [UniformHypergraph.isMatching_iff] at hM
  rw [isIntersectingFamily_iff]
  refine ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  by_contra hnot
  have hdisj12 : Disjoint e₁ e₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hnot ⟨v, hv₁, hv₂⟩
  have he₁_filt := Finset.mem_filter.mp he₁
  have he₂_filt := Finset.mem_filter.mp he₂
  have hdisj_er (e : Finset V) (huniq : ∀ m' ∈ M, ¬ Disjoint e m' → m' = m) :
      ∀ m' ∈ M.erase m, Disjoint e m' := by
    intro m' hm'
    by_contra hnd
    exact (Finset.mem_erase.mp hm').1 (huniq m' (Finset.mem_of_mem_erase hm') hnd)
  have he₁_disj := hdisj_er e₁ he₁_filt.2.2
  have he₂_disj := hdisj_er e₂ he₂_filt.2.2
  have hne12 : e₁ ≠ e₂ := by
    rintro rfl
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.edge_card e₁ he₁_filt.1]; omega)
    exact Finset.disjoint_left.mp hdisj12 hv hv
  have he₁_notMem : e₁ ∉ M.erase m := fun hmem ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.edge_card e₁ he₁_filt.1]; omega)
    exact Finset.disjoint_left.mp (he₁_disj e₁ hmem) hv hv
  have he₂_notMem : e₂ ∉ insert e₁ (M.erase m) := by
    rw [Finset.mem_insert]
    rintro (rfl | hmem)
    · exact hne12 rfl
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.edge_card e₂ he₂_filt.1]; omega)
      exact Finset.disjoint_left.mp (he₂_disj e₂ hmem) hv hv
  have hM' : G.IsMatching (insert e₂ (insert e₁ (M.erase m))) := by
    rw [UniformHypergraph.isMatching_iff]
    refine ⟨Finset.insert_subset_iff.mpr ⟨he₂_filt.1,
      Finset.insert_subset_iff.mpr ⟨he₁_filt.1, (Finset.erase_subset _ _).trans hM.1⟩⟩, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
      rcases Finset.mem_insert.mp hb with rfl | hb1
    · exact absurd rfl hab
    · rcases Finset.mem_insert.mp hb1 with rfl | hbM
      · exact hdisj12.symm
      · exact he₂_disj b hbM
    · rcases Finset.mem_insert.mp ha1 with rfl | haM
      · exact hdisj12
      · exact (he₂_disj a haM).symm
    · rcases Finset.mem_insert.mp ha1 with rfl | haM <;>
        rcases Finset.mem_insert.mp hb1 with rfl | hbM
      · exact absurd rfl hab
      · exact he₁_disj b hbM
      · exact (he₁_disj a haM).symm
      · exact hM.2 (Finset.mem_of_mem_erase haM) (Finset.mem_of_mem_erase hbM) hab
  have hcard_le := card_le_matchingNumber_of_isMatching hM'
  rw [Finset.card_insert_of_notMem he₂_notMem, Finset.card_insert_of_notMem he₁_notMem,
    Finset.card_erase_of_mem hm, hM_card] at hcard_le
  have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨m, hm⟩
  omega

private lemma hitCount_le_card_inter_biUnion [DecidableEq V] {G : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : G.IsMatching M) (e : Finset V) :
    (M.filter fun m : Finset V ↦ ¬ Disjoint e m).card ≤ (e ∩ M.biUnion id).card := by
  classical
  rw [UniformHypergraph.isMatching_iff] at hM
  let F := M.filter fun m : Finset V ↦ ¬ Disjoint e m
  by_cases hF : F.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hF
    have hnd₀ : ∃ v, v ∈ e ∧ v ∈ m₀ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm₀).2
    obtain ⟨v₀, _, _⟩ := hnd₀
    let f (m : Finset V) : V :=
      if hm : m ∈ F then
        (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm).2).choose
      else v₀
    refine Finset.card_le_card_of_injOn f (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    · have hm' : m ∈ F := hm
      dsimp only [f]
      simp only [hm', ↓reduceDIte]
      have hspec := (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm').2).choose_spec
      exact Finset.mem_inter.mpr ⟨hspec.1,
        Finset.mem_biUnion.mpr ⟨m, (Finset.mem_filter.mp hm').1, hspec.2⟩⟩
    · have hm₁' : m₁ ∈ F := hm₁
      have hm₂' : m₂ ∈ F := hm₂
      dsimp only [f] at heq
      simp only [hm₁', hm₂', ↓reduceDIte] at heq
      by_contra hne
      have hs1 := (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm₁').2).choose_spec.2
      have hs2 := (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm₂').2).choose_spec.2
      rw [heq] at hs1
      exact Finset.disjoint_left.mp
        (hM.2 (Finset.mem_filter.mp hm₁').1 (Finset.mem_filter.mp hm₂').1 hne) hs1 hs2
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    change F.card ≤ _
    rw [hF, Finset.card_empty]
    exact Nat.zero_le _

/-- **Chan–Lau (2012) clique-LP bound.** For every `k`-uniform hypergraph `G` with `1 ≤ k` and
every `x ∈ cliqueLP G`, the total fractional weight satisfies
`∑ e, x e ≤ ((k : ℝ) + 1) / 2 * matchingNumber G`. -/
theorem sum_le_matchingNumber_of_mem_cliqueLP (hk : 1 ≤ k) {G : UniformHypergraph k V}
    {x : G.edges → ℝ} (hx : x ∈ cliqueLP G) :
    ∑ e : G.edges, x e ≤ ((k : ℝ) + 1) / 2 * (matchingNumber G : ℝ) := by
  classical
  rw [mem_cliqueLP_iff] at hx
  rcases hx with ⟨hx_lp, hx_clique⟩
  have hx_nonneg := (mem_matchingLPRelaxation_iff.mp hx_lp).1
  have hx_deg := (mem_matchingLPRelaxation_iff.mp hx_lp).2
  obtain ⟨M, hM, hM_card⟩ := exists_isMatching_card_eq_matchingNumber G
  let hitCount (e : Finset V) : ℕ := (M.filter fun m : Finset V ↦ ¬ Disjoint e m).card
  have hhit_pos (e : G.edges) : 1 ≤ hitCount e.1 :=
    hitCount_pos_of_isMatching_max hk hM hM_card e
  let E₁ : Finset G.edges := Finset.univ.filter fun e : G.edges ↦ hitCount e.1 = 1
  let E₂ : Finset G.edges := Finset.univ.filter fun e : G.edges ↦ 2 ≤ hitCount e.1
  let S₁ : ℝ := ∑ e ∈ E₁, x e
  let S₂ : ℝ := ∑ e ∈ E₂, x e
  have hsplit : ∑ e : G.edges, x e = S₁ + S₂ := by
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      omega
    have hunion : E₁ ∪ E₂ = Finset.univ := by
      ext e
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hp := hhit_pos e
      omega
    rw [← Finset.sum_union hdisj, hunion]
  let Km (m : Finset V) : Finset (Finset V) :=
    G.edges.filter fun e ↦ ¬ Disjoint e m ∧ ∀ m' ∈ M, ¬ Disjoint e m' → m' = m
  have hS₁_le : S₁ ≤ (M.card : ℝ) := by
    have hsum_km : ∑ m ∈ M, ∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ Km m} x e ≤
        (M.card : ℝ) := by
      calc
        ∑ m ∈ M, ∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ Km m} x e
          ≤ ∑ _m ∈ M, (1 : ℝ) := Finset.sum_le_sum fun m hm ↦
              hx_clique (Km m) (isIntersectingFamily_uniqueHit hk hM hM_card hm)
        _ = (M.card : ℝ) := by simp
    have hS₁_eq : S₁ = ∑ m ∈ M, ∑ e : G.edges, Set.indicator {e : G.edges | e.1 ∈ Km m} x e := by
      rw [Finset.sum_comm]
      have hterm (e : G.edges) :
          (∑ m ∈ M, Set.indicator {e : G.edges | e.1 ∈ Km m} x e) =
            if e ∈ E₁ then x e else 0 := by
        by_cases he : e ∈ E₁
        · have he1 : hitCount e.1 = 1 := (Finset.mem_filter.mp he).2
          obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp he1
          have hm₀_mem : m₀ ∈ M ∧ ¬ Disjoint e.1 m₀ := by
            have : m₀ ∈ M.filter fun m : Finset V ↦ ¬ Disjoint e.1 m := by
              rw [hm₀]
              exact Finset.mem_singleton_self m₀
            exact Finset.mem_filter.mp this
          have heKm (m : Finset V) (hm : m ∈ M) : e.1 ∈ Km m ↔ m = m₀ := by
            simp only [Km, Finset.mem_filter, e.2, true_and]
            refine ⟨fun ⟨hnd, _⟩ ↦ ?_, fun hmeq ↦ ?_⟩
            · exact Finset.mem_singleton.mp (hm₀ ▸ Finset.mem_filter.mpr ⟨hm, hnd⟩)
            · refine ⟨hmeq ▸ hm₀_mem.2, fun m' hm' hnd' ↦ ?_⟩
              exact hmeq ▸ Finset.mem_singleton.mp (hm₀ ▸ Finset.mem_filter.mpr ⟨hm', hnd'⟩)
          have hite : (if e ∈ E₁ then x e else 0) = x e := by simp [he]
          rw [hite, Finset.sum_eq_single m₀]
          · simp [(heKm m₀ hm₀_mem.1).mpr rfl]
          · intro m hm hmm₀
            simp [(heKm m hm).not.mpr hmm₀]
          · intro hm₀_not
            exact False.elim (hm₀_not hm₀_mem.1)
        · have hite : (if e ∈ E₁ then x e else 0) = 0 := by simp [he]
          rw [hite]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hnot : e.1 ∉ Km m := fun hmem ↦ by
            have hmem' := (Finset.mem_filter.mp hmem).2
            have hfilt : M.filter (fun m' : Finset V ↦ ¬ Disjoint e.1 m') = {m} := by
              ext m'
              simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun ⟨hm', hnd'⟩ ↦ hmem'.2 m' hm' hnd', fun h ↦ h ▸ ⟨hm, hmem'.1⟩⟩
            exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [hitCount, hfilt]⟩)
          simp [hnot]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hS₁_eq ▸ hsum_km
  let U : Finset V := M.biUnion id
  have hU_card : U.card = k * M.card := by
    have hM' := UniformHypergraph.isMatching_iff.mp hM
    change (M.biUnion id).card = k * M.card
    rw [Finset.card_biUnion (s := M) (t := id) hM'.2]
    calc
      ∑ m ∈ M, m.card = ∑ _m ∈ M, k := Finset.sum_congr rfl fun m hm ↦ G.edge_card m (hM'.1 hm)
      _ = M.card * k := Finset.sum_const_nat fun _ _ ↦ rfl
      _ = k * M.card := mul_comm _ _
  have hdeg_U : ∑ v ∈ U, ∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e ≤
      (k : ℝ) * (M.card : ℝ) := by
    calc
      ∑ v ∈ U, ∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e
        ≤ ∑ _v ∈ U, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hx_deg v
      _ = (U.card : ℝ) := by simp
      _ = (k : ℝ) * (M.card : ℝ) := by exact_mod_cast hU_card
  have hU_swap : ∑ v ∈ U, ∑ e : G.edges, Set.indicator {e : G.edges | v ∈ e.1} x e =
      ∑ e : G.edges, ((e.1 ∩ U).card : ℝ) * x e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hterm (v : V) :
        Set.indicator {e' : G.edges | v ∈ e'.1} x e = if v ∈ e.1 then x e else 0 := by
      by_cases hv : v ∈ e.1 <;> simp [hv]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.inter_comm, Finset.sum_const, nsmul_eq_mul]
  have hS₂_bound : S₁ + 2 * S₂ ≤ (k : ℝ) * (M.card : ℝ) := by
    have hterm_le (e : G.edges) :
        (if e ∈ E₁ then x e else 0) + 2 * (if e ∈ E₂ then x e else 0) ≤
          ((e.1 ∩ U).card : ℝ) * x e := by
      have hle_c : (hitCount e.1 : ℝ) ≤ ((e.1 ∩ U).card : ℝ) := by
        exact_mod_cast hitCount_le_card_inter_biUnion hM e.1
      by_cases he₁ : e ∈ E₁
      · have he₂ : e ∉ E₂ := fun h2 ↦ by
          have := (Finset.mem_filter.mp he₁).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hc1 : hitCount e.1 = 1 := (Finset.mem_filter.mp he₁).2
        simp only [he₁, he₂, ↓reduceIte, mul_zero, add_zero]
        have h1 : (1 : ℝ) ≤ ((e.1 ∩ U).card : ℝ) := by simpa [hc1] using hle_c
        nlinarith [hx_nonneg e]
      · have he₂ : e ∈ E₂ := by
          have hp := hhit_pos e
          have hc : hitCount e.1 ≠ 1 := fun h1 ↦ he₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, by omega⟩
        have hc2 : (2 : ℝ) ≤ (hitCount e.1 : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp he₂).2
        simp only [he₁, he₂, ↓reduceIte, zero_add]
        nlinarith [hx_nonneg e]
    have hsum_le : S₁ + 2 * S₂ ≤ ∑ e : G.edges, ((e.1 ∩ U).card : ℝ) * x e := by
      have hS₁' : S₁ = ∑ e : G.edges, (if e ∈ E₁ then x e else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hS₂' : S₂ = ∑ e : G.edges, (if e ∈ E₂ then x e else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hS₁', hS₂', Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e _ ↦ hterm_le e
    exact hsum_le.trans (hU_swap ▸ hdeg_U)
  rw [hsplit, ← hM_card]
  linarith

end ChanLau

end Papers.arxiv_2607_09222
